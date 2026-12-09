package hybridkem

import (
	"bytes"
	"crypto/ecdh"
	"encoding/hex"
	"encoding/json"
	"os"
	"path/filepath"
	"testing"

	"crypto/sha3"
	"github.com/cloudflare/circl/kem/mlkem/mlkem768"
)

// Test vectors from draft-connolly-cfrg-xwing-kem-11 (spec/test-vectors.json
// at tag draft-connolly-cfrg-xwing-kem-11 of
// github.com/dconnolly/draft-connolly-cfrg-xwing-kem; the same values are
// included in the draft text via spec/test-vectors.txt).
type xwingVector struct {
	Seed, SK, PK, ESeed, CT, SS string
}

func (v *xwingVector) UnmarshalJSON(b []byte) error {
	var m map[string]string
	if err := json.Unmarshal(b, &m); err != nil {
		return err
	}
	v.Seed, v.SK, v.PK, v.ESeed, v.CT, v.SS = m["seed"], m["sk"], m["pk"], m["eseed"], m["ct"], m["ss"]
	return nil
}

func mustHex(t *testing.T, s string) []byte {
	t.Helper()
	b, err := hex.DecodeString(s)
	if err != nil {
		t.Fatalf("bad hex: %v", err)
	}
	return b
}

func loadXWingVectors(t *testing.T) []xwingVector {
	t.Helper()
	raw, err := os.ReadFile(filepath.Join("testdata", "xwing-draft-11-test-vectors.json"))
	if err != nil {
		t.Fatal(err)
	}
	var vs []xwingVector
	if err := json.Unmarshal(raw, &vs); err != nil {
		t.Fatal(err)
	}
	if len(vs) == 0 {
		t.Fatal("no vectors")
	}
	return vs
}

// TestXWingDraft11Vectors checks key derivation, decapsulation and the
// encapsulation-side combiner against the draft's published test vectors.
// crypto/mlkem (Go 1.25) does not expose derandomized encapsulation, so the
// encapsulation side is reproduced component-wise: ML-KEM-768 via CIRCL's
// deterministic EncapsulateTo, X25519 from the draft's eseed, then this
// package's combiner.
func TestXWingDraft11Vectors(t *testing.T) {
	for i, v := range loadXWingVectors(t) {
		seed, pk, eseed, ct, ss := mustHex(t, v.Seed), mustHex(t, v.PK), mustHex(t, v.ESeed), mustHex(t, v.CT), mustHex(t, v.SS)

		sk, err := NewXWingKeyFromSeed(seed)
		if err != nil {
			t.Fatalf("vector %d: keygen: %v", i, err)
		}
		if !bytes.Equal(sk.RawBytes(), mustHex(t, v.SK)) {
			t.Errorf("vector %d: private key mismatch", i)
		}
		if !bytes.Equal(sk.Public().RawBytes(), pk) {
			t.Errorf("vector %d: public key mismatch", i)
		}
		got, err := Decaps(sk, ct)
		if err != nil {
			t.Fatalf("vector %d: decaps: %v", i, err)
		}
		if !bytes.Equal(got, ss) {
			t.Errorf("vector %d: decapsulated shared secret mismatch", i)
		}

		// Encapsulation side, derandomized with the vector's eseed.
		var ppk mlkem768.PublicKey
		if err := ppk.Unpack(pk[:mlkem768.PublicKeySize]); err != nil {
			t.Fatalf("vector %d: unpack ML-KEM key: %v", i, err)
		}
		ctM := make([]byte, mlkem768.CiphertextSize)
		ssM := make([]byte, mlkem768.SharedKeySize)
		ppk.EncapsulateTo(ctM, ssM, eseed[:32])
		eph, err := ecdh.X25519().NewPrivateKey(eseed[32:64])
		if err != nil {
			t.Fatal(err)
		}
		ctX := eph.PublicKey().Bytes()
		peer, err := ecdh.X25519().NewPublicKey(pk[mlkem768.PublicKeySize:])
		if err != nil {
			t.Fatal(err)
		}
		ssX, err := eph.ECDH(peer)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(append(append([]byte{}, ctM...), ctX...), ct) {
			t.Errorf("vector %d: ciphertext mismatch", i)
		}
		if !bytes.Equal(combine(sk.Suite, ssM, ssX, ctX, pk[mlkem768.PublicKeySize:]), ss) {
			t.Errorf("vector %d: encapsulation-side combiner mismatch", i)
		}
		// Independent recomputation of the combiner from the draft's formula.
		h := sha3.New256()
		h.Write(ssM)
		h.Write(ssX)
		h.Write(ctX)
		h.Write(pk[mlkem768.PublicKeySize:])
		h.Write([]byte{0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c})
		if !bytes.Equal(h.Sum(nil), ss) {
			t.Errorf("vector %d: draft formula recomputation mismatch", i)
		}
	}
}
