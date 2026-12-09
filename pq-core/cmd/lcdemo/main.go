// Command lcdemo walks through every LatticeCore package end to end, using a
// payments scenario: a merchant, a payment gateway and a card vault.
//
//	go run ./cmd/lcdemo            # writes results/demo-audit.jsonl
//	go run ./cmd/lcdemo -out ""    # no files written
package main

import (
	"bytes"
	"crypto/aes"
	"crypto/cipher"
	"errors"
	"flag"
	"fmt"
	"io"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"

	"github.com/NitaiB1/latticecore-research/pq-core/anchor"
	"github.com/NitaiB1/latticecore-research/pq-core/auditlog"
	"github.com/NitaiB1/latticecore-research/pq-core/batchsig"
	"github.com/NitaiB1/latticecore-research/pq-core/compositesig"
	"github.com/NitaiB1/latticecore-research/pq-core/envelope"
	"github.com/NitaiB1/latticecore-research/pq-core/hybridkem"
	"github.com/NitaiB1/latticecore-research/pq-core/suite"
	"github.com/NitaiB1/latticecore-research/pq-core/webhook"
)

func main() {
	out := flag.String("out", "results", "directory (relative) for demo output; empty to skip writing")
	flag.Parse()
	if err := run(*out); err != nil {
		fmt.Fprintln(os.Stderr, "FAIL:", err)
		os.Exit(1)
	}
	fmt.Println("\nAll steps passed.")
}

func step(n int, title string) { fmt.Printf("\n[%d] %s\n%s\n", n, title, strings.Repeat("-", 60)) }

func check(ok bool, msg string) error {
	if !ok {
		return errors.New(msg)
	}
	fmt.Println("  ok  ", msg)
	return nil
}

func run(outDir string) error {
	// Platform signing key, used for the audit log.
	_, platformSK, err := compositesig.KeyGen(suite.H1)
	if err != nil {
		return err
	}
	audit := auditlog.New(platformSK)
	logEvent := func(action, data string) error {
		_, err := audit.Append("lcdemo", action, []byte(data))
		return err
	}

	// 1. Suites and policy -------------------------------------------------
	step(1, "Suite registry and policy")
	for _, s := range suite.All() {
		extra := ""
		if s.Anchor != "" {
			extra = " anchor=" + s.Anchor
		}
		if s.CNSA2 {
			extra += " CNSA2.0"
		}
		fmt.Printf("  %-6s KEM=%-30s SIG=%-18s NIST-L%d legacy=%v%s\n", s.ID, s.KEMName(), s.SigName(), s.NISTLevel, s.Legacy, extra)
	}
	pol := suite.DefaultPolicy()
	if err := check(pol.Check(suite.H1) == nil, "default policy allows LC-H1"); err != nil {
		return err
	}
	if err := check(errors.Is(pol.Check(suite.C0), suite.ErrSuiteNotAllowed), "default policy rejects classical LC-C0"); err != nil {
		return err
	}
	if err := logEvent("policy.loaded", `{"allowed":["LC-H1","LC-P1","LC-D1"]}`); err != nil {
		return err
	}

	// 2. Hybrid KEM: merchant <-> gateway session key -----------------------
	step(2, "Hybrid KEM, LC-H1 = X-Wing (X25519 + ML-KEM-768): establish a session key")
	gwPK, gwSK, err := hybridkem.KeyGen(suite.H1)
	if err != nil {
		return err
	}
	published := gwPK.Bytes() // gateway publishes its key
	merchantView, err := hybridkem.ParsePublicKey(published, pol)
	if err != nil {
		return err
	}
	ssMerchant, ct, err := hybridkem.Encaps(merchantView)
	if err != nil {
		return err
	}
	ssGateway, err := hybridkem.Decaps(gwSK, ct)
	if err != nil {
		return err
	}
	z, _ := hybridkem.SizesFor(suite.H1)
	fmt.Printf("  public key %d B, ciphertext %d B, shared secret %d B\n", z.PublicKey, z.Ciphertext, z.SharedSecret)
	if err := check(bytes.Equal(ssMerchant, ssGateway), "both sides derived the same shared secret"); err != nil {
		return err
	}
	kM, _ := hybridkem.DeriveKey(ssMerchant, ct, "LatticeCore session v1 merchant->gateway", 32)
	kG, _ := hybridkem.DeriveKey(ssGateway, ct, "LatticeCore session v1 merchant->gateway", 32)
	payment := []byte(`{"amount":125000,"currency":"ZAR","merchant":"4471"}`)
	sealed, nonce := aesSeal(kM, payment)
	opened, err := aesOpen(kG, nonce, sealed)
	if err != nil {
		return err
	}
	if err := check(bytes.Equal(opened, payment), "payment message encrypted under the HKDF session key and decrypted"); err != nil {
		return err
	}
	if err := logEvent("session.established", `{"suite":"LC-H1"}`); err != nil {
		return err
	}

	// 3. Composite signatures: payment instruction ---------------------------
	step(3, "Composite signature (Ed25519 + ML-DSA-65): sign a payment instruction")
	merchPK, merchSK, err := compositesig.KeyGen(suite.H1)
	if err != nil {
		return err
	}
	sig, err := compositesig.Sign(merchSK, "payment-instruction", payment)
	if err != nil {
		return err
	}
	fmt.Printf("  composite signature %d B (encoded)\n", len(sig))
	if err := check(compositesig.VerifyWithPolicy(merchPK, pol, "payment-instruction", payment, sig) == nil, "gateway verified the merchant's composite signature"); err != nil {
		return err
	}
	tampered := bytes.Replace(payment, []byte("125000"), []byte("925000"), 1)
	if err := check(compositesig.Verify(merchPK, "payment-instruction", tampered, sig) != nil, "altered amount is rejected"); err != nil {
		return err
	}
	if err := logEvent("payment.signed", `{"merchant":"4471"}`); err != nil {
		return err
	}

	// 4. Envelope encryption + KEK rotation ----------------------------------
	step(4, "Envelope encryption (AES-256-GCM DEK, wrapped KEK) with rotation")
	kek, err := envelope.NewSoftwareKEK("card-vault-kek")
	if err != nil {
		return err
	}
	record := []byte(`{"token":"tok_8812","last4":"4242","exp":"12/29"}`)
	aad := []byte("vault:card:tok_8812")
	blob, err := envelope.Seal(kek, suite.H1, record, aad)
	if err != nil {
		return err
	}
	fmt.Printf("  sealed %d B record into %d B blob (overhead %d B)\n", len(record), len(blob), len(blob)-len(record))
	if _, err := kek.Rotate(); err != nil {
		return err
	}
	blob2, err := envelope.Rewrap(kek, blob, aad)
	if err != nil {
		return err
	}
	if err := kek.Retire(1); err != nil {
		return err
	}
	h, _ := envelope.ParseHeader(blob2)
	got, err := envelope.Open(kek, blob2, aad)
	if err != nil {
		return err
	}
	if err := check(bytes.Equal(got, record) && h.KEKVersion == 2, "rotated KEK to v2, rewrapped DEK, retired v1, record still opens"); err != nil {
		return err
	}
	_, err = envelope.Open(kek, blob, aad)
	if err := check(errors.Is(err, envelope.ErrUnknownVersion), "blob still wrapped under retired v1 is unreadable"); err != nil {
		return err
	}
	if err := logEvent("kek.rotated", `{"kek":"card-vault-kek","from":1,"to":2}`); err != nil {
		return err
	}

	// 5. Webhooks over HTTP ---------------------------------------------------
	step(5, "Signed webhooks over HTTP (LC-Signature header)")
	hookPK, hookSK, err := compositesig.KeyGen(suite.H1)
	if err != nil {
		return err
	}
	signer := &webhook.Signer{Key: hookSK}
	verifier := &webhook.Verifier{Key: hookPK, Replay: webhook.NewMemoryReplayGuard()}
	srv := httptest.NewServer(verifier.Middleware(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.WriteHeader(http.StatusNoContent)
	})))
	defer srv.Close()
	event := []byte(`{"event":"payment.succeeded","id":"pay_123","amount":125000}`)
	send := func(header string) (int, error) {
		req, _ := http.NewRequest(http.MethodPost, srv.URL, bytes.NewReader(event))
		if header != "" {
			req.Header.Set(webhook.HeaderName, header)
		}
		resp, err := http.DefaultClient.Do(req)
		if err != nil {
			return 0, err
		}
		io.Copy(io.Discard, resp.Body)
		resp.Body.Close()
		return resp.StatusCode, nil
	}
	hdr, err := signer.Sign(event)
	if err != nil {
		return err
	}
	fmt.Printf("  header length %d characters\n", len(webhook.HeaderName)+2+len(hdr))
	code, err := send(hdr)
	if err != nil {
		return err
	}
	if err := check(code == http.StatusNoContent, "signed webhook accepted (204)"); err != nil {
		return err
	}
	code, _ = send(hdr)
	if err := check(code == http.StatusUnauthorized, "replayed webhook rejected (401)"); err != nil {
		return err
	}
	code, _ = send("")
	if err := check(code == http.StatusUnauthorized, "unsigned webhook rejected (401)"); err != nil {
		return err
	}
	if err := logEvent("webhook.delivered", `{"id":"pay_123"}`); err != nil {
		return err
	}

	// 6. Audit log -------------------------------------------------------------
	step(6, "Hash-chained, composite-signed audit log")
	entries := audit.Entries()
	if err := check(auditlog.VerifyHead(platformSK.Public(), entries, audit.Head()) == nil,
		fmt.Sprintf("audit chain of %d entries verifies", len(entries))); err != nil {
		return err
	}
	forged := audit.Entries()
	forged[2].Data = []byte(`{"merchant":"9999"}`)
	var ce *auditlog.ChainError
	err = auditlog.Verify(platformSK.Public(), forged)
	if err := check(errors.As(err, &ce) && ce.Index == 2, "editing entry 2 is detected at index 2"); err != nil {
		return err
	}

	// 7. Dual-anchored batch signing -------------------------------------------
	step(7, "Dual-anchored batch: Merkle root signed by Ed25519+ML-DSA-65 AND SLH-DSA (LC-D1)")
	anchorPK, anchorSK, err := anchor.KeyGen(anchor.DefaultAlg)
	if err != nil {
		return err
	}
	batchSigner, err := batchsig.NewSigner(suite.D1, platformSK, anchorSK)
	if err != nil {
		return err
	}
	cp, err := audit.Checkpoint(batchSigner)
	if err != nil {
		return err
	}
	rs, _ := batchsig.ParseRootSig(cp.RootSig)
	fmt.Printf("  checkpoint covers entries %d..%d, root sig %d bytes (composite %d + SLH-DSA %d)\n",
		cp.FromSeq, cp.ToSeq, len(cp.RootSig), len(rs.PrimarySig), len(rs.AnchorSig))
	bv := &batchsig.Verifier{Primary: platformSK.Public(), Anchor: anchorPK, Policy: suite.DefaultPolicy()}
	unc, err := auditlog.VerifyCheckpoints(bv, entries, audit.Checkpoints())
	if err := check(err == nil && unc == 0, "checkpoint (lattice + hash-based) verifies over the whole log"); err != nil {
		return err
	}
	// Per-record evidence regenerated from the retained batch.
	hashes := make([][]byte, len(entries))
	for i := range entries {
		hashes[i] = entries[i].Hash
	}
	proof, _, err := batchsig.BuildProof(suite.D1, hashes, 3)
	if err != nil {
		return err
	}
	if err := check(bv.VerifyRecord(entries[3].Hash, proof, rs) == nil,
		fmt.Sprintf("entry 3 verifies alone with a %d-hash proof", len(proof.Siblings))); err != nil {
		return err
	}
	strippedRS, _ := batchsig.ParseRootSig(cp.RootSig)
	strippedRS.Suite, strippedRS.AnchorAlg, strippedRS.AnchorSig = suite.H1, "", nil
	h1v := &batchsig.Verifier{Primary: platformSK.Public(), Policy: suite.DefaultPolicy()}
	if err := check(h1v.VerifyRoot(strippedRS) != nil, "stripping the SLH-DSA anchor (relabel to LC-H1) is rejected"); err != nil {
		return err
	}

	if outDir != "" {
		if err := os.MkdirAll(outDir, 0o755); err != nil {
			return err
		}
		p := filepath.Join(outDir, "demo-audit.jsonl")
		f, err := os.Create(p)
		if err != nil {
			return err
		}
		defer f.Close()
		if err := auditlog.WriteJSONL(f, entries); err != nil {
			return err
		}
		fmt.Println("  wrote", p)
	}
	return nil
}

func aesSeal(key, pt []byte) (ct, nonce []byte) {
	block, _ := aes.NewCipher(key)
	g, _ := cipher.NewGCM(block)
	nonce = make([]byte, g.NonceSize()) // fresh key per session, so a zero nonce is safe for one message
	return g.Seal(nil, nonce, pt, nil), nonce
}

func aesOpen(key, nonce, ct []byte) ([]byte, error) {
	block, err := aes.NewCipher(key)
	if err != nil {
		return nil, err
	}
	g, err := cipher.NewGCM(block)
	if err != nil {
		return nil, err
	}
	return g.Open(nil, nonce, ct, nil)
}
