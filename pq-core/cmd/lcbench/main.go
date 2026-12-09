// Command lcbench benchmarks LatticeCore primitives and suites and writes
// machine-readable results.
//
//	go run ./cmd/lcbench                  # 10 runs x 500ms per benchmark, writes ./results
//	go run ./cmd/lcbench -count 20 -benchtime 1s   # more runs, longer each
//	go run ./cmd/lcbench -quick           # 3 runs x 100ms (smoke test)
//
// Each benchmark is repeated -count times (default 10). bench.json reports
// the median time per operation (ns_per_op, us_per_op, ops_per_sec) together
// with the first and third quartiles and the interquartile range (IQR) of the
// per-run means, so run-to-run noise on shared machines is visible.
//
// Outputs (relative to -out, default "results"):
//
//	bench.json  timing per operation
//	sizes.json  key, ciphertext, signature and batch (batchsig) sizes, measured
//	            from real objects
//	env.json    Go version, OS/arch, CPU, library versions
//
// Only relative paths are used, so the same command works on Linux, macOS
// and Windows.
package main

import (
	"crypto/ecdh"
	"crypto/ed25519"
	"crypto/mlkem"
	"crypto/rand"
	"crypto/sha256"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"runtime/debug"
	"sort"
	"strings"
	"testing"
	"time"

	"github.com/cloudflare/circl/kem/xwing"
	"github.com/cloudflare/circl/sign/mldsa/mldsa65"
	"github.com/cloudflare/circl/sign/mldsa/mldsa87"

	"github.com/cloudflare/circl/sign/slhdsa"

	"github.com/NitaiB1/latticecore-research/pq-core/anchor"
	"github.com/NitaiB1/latticecore-research/pq-core/auditlog"
	"github.com/NitaiB1/latticecore-research/pq-core/batchsig"
	"github.com/NitaiB1/latticecore-research/pq-core/compositesig"
	"github.com/NitaiB1/latticecore-research/pq-core/envelope"
	"github.com/NitaiB1/latticecore-research/pq-core/hybridkem"
	"github.com/NitaiB1/latticecore-research/pq-core/internal/simdfix"
	"github.com/NitaiB1/latticecore-research/pq-core/suite"
	"github.com/NitaiB1/latticecore-research/pq-core/webhook"
)

type result struct {
	Group       string    `json:"group"` // primitive | suite | component
	Scheme      string    `json:"scheme"`
	Op          string    `json:"op"`
	MsgBytes    int       `json:"msg_bytes,omitempty"`
	NsPerOp     int64     `json:"ns_per_op"`   // median over runs
	UsPerOp     float64   `json:"us_per_op"`   // median over runs
	OpsPerSec   float64   `json:"ops_per_sec"` // 1e6 / median us
	UsQ1        float64   `json:"us_per_op_q1"`
	UsQ3        float64   `json:"us_per_op_q3"`
	UsIQR       float64   `json:"us_per_op_iqr"`
	UsMin       float64   `json:"us_per_op_min"`
	UsMax       float64   `json:"us_per_op_max"`
	Runs        int       `json:"runs"`
	UsSamples   []float64 `json:"us_per_op_runs"`
	AllocsPerOp int64     `json:"allocs_per_op"`
	BytesPerOp  int64     `json:"bytes_per_op"`
	Iterations  int       `json:"iterations"`
}

type benchFile struct {
	GeneratedAt string   `json:"generated_at"`
	BenchTime   string   `json:"benchtime"` // per run
	Count       int      `json:"count"`     // runs per benchmark
	Statistic   string   `json:"statistic"`
	Results     []result `json:"results"`
}

var results []result

var benchCount = 10

// quantile returns the q-quantile of sorted xs (linear interpolation, R type 7).
func quantile(xs []float64, q float64) float64 {
	if len(xs) == 1 {
		return xs[0]
	}
	pos := q * float64(len(xs)-1)
	lo := int(pos)
	if lo >= len(xs)-1 {
		return xs[len(xs)-1]
	}
	frac := pos - float64(lo)
	return xs[lo] + frac*(xs[lo+1]-xs[lo])
}

func bench(group, scheme, op string, msgBytes int, f func(b *testing.B)) {
	samples := make([]float64, 0, benchCount)
	var allocs, bytesOp int64
	iters := 0
	for run := 0; run < benchCount; run++ {
		r := testing.Benchmark(func(b *testing.B) {
			b.ReportAllocs()
			f(b)
		})
		if r.N == 0 {
			fmt.Fprintf(os.Stderr, "benchmark %s/%s/%s failed\n", group, scheme, op)
			os.Exit(1)
		}
		samples = append(samples, float64(r.T.Nanoseconds())/float64(r.N)/1e3)
		allocs, bytesOp = r.AllocsPerOp(), r.AllocedBytesPerOp()
		iters += r.N
	}
	sorted := append([]float64(nil), samples...)
	sort.Float64s(sorted)
	med := quantile(sorted, 0.5)
	q1, q3 := quantile(sorted, 0.25), quantile(sorted, 0.75)
	res := result{
		Group: group, Scheme: scheme, Op: op, MsgBytes: msgBytes,
		NsPerOp: int64(med*1e3 + 0.5), UsPerOp: med, OpsPerSec: 1e6 / med,
		UsQ1: q1, UsQ3: q3, UsIQR: q3 - q1, UsMin: sorted[0], UsMax: sorted[len(sorted)-1],
		Runs: benchCount, UsSamples: samples,
		AllocsPerOp: allocs, BytesPerOp: bytesOp, Iterations: iters,
	}
	results = append(results, res)
	fmt.Printf("  %-9s %-22s %-14s %10.1f us/op (IQR %6.1f) %12.0f ops/s %6d allocs\n",
		group, scheme, op, res.UsPerOp, res.UsIQR, res.OpsPerSec, res.AllocsPerOp)
}

func must(err error) {
	if err != nil {
		fmt.Fprintln(os.Stderr, "error:", err)
		os.Exit(1)
	}
}

func main() {
	testing.Init()
	out := flag.String("out", "results", "output directory (relative paths recommended)")
	benchtime := flag.String("benchtime", "500ms", "time per run of each benchmark, e.g. 500ms, 3s, or 1000x")
	count := flag.Int("count", 10, "runs per benchmark (median and IQR are reported)")
	quick := flag.Bool("quick", false, "shorthand for -benchtime 100ms -count 3")
	flag.Parse()
	if *quick {
		*benchtime, *count = "100ms", 3
	}
	if *count < 1 {
		must(fmt.Errorf("-count must be >= 1"))
	}
	benchCount = *count
	must(flag.Set("test.benchtime", *benchtime))
	must(os.MkdirAll(*out, 0o755))

	fmt.Printf("LatticeCore benchmarks (benchtime=%s x %d runs, %s/%s, %s)\n\n", *benchtime, benchCount, runtime.GOOS, runtime.GOARCH, runtime.Version())

	benchPrimitives()
	benchSuites()
	benchComponents()
	benchBatches()

	writeJSON(filepath.Join(*out, "bench.json"), benchFile{
		GeneratedAt: time.Now().UTC().Format(time.RFC3339), BenchTime: *benchtime, Count: benchCount,
		Statistic: "median of per-run means; q1/q3/iqr over runs", Results: results,
	})
	writeJSON(filepath.Join(*out, "sizes.json"), measureSizes())
	writeJSON(filepath.Join(*out, "env.json"), environment())
	fmt.Printf("\nwrote %s, %s, %s\n",
		filepath.Join(*out, "bench.json"), filepath.Join(*out, "sizes.json"), filepath.Join(*out, "env.json"))
}

// ---- primitives (raw library calls, no LatticeCore framing) -------------------

func benchPrimitives() {
	msg := make([]byte, 256)

	x := ecdh.X25519()
	xa, _ := x.GenerateKey(rand.Reader)
	xb, _ := x.GenerateKey(rand.Reader)
	bench("primitive", "X25519", "KeyGen", 0, func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			_, _ = x.GenerateKey(rand.Reader)
		}
	})
	bench("primitive", "X25519", "ECDH", 0, func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			_, _ = xa.ECDH(xb.PublicKey())
		}
	})

	d768, _ := mlkem.GenerateKey768()
	e768 := d768.EncapsulationKey()
	_, ct768 := e768.Encapsulate()
	bench("primitive", "ML-KEM-768", "KeyGen", 0, func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			_, _ = mlkem.GenerateKey768()
		}
	})
	bench("primitive", "ML-KEM-768", "Encaps", 0, func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			e768.Encapsulate()
		}
	})
	bench("primitive", "ML-KEM-768", "Decaps", 0, func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			_, _ = d768.Decapsulate(ct768)
		}
	})

	d1k, _ := mlkem.GenerateKey1024()
	e1k := d1k.EncapsulationKey()
	_, ct1k := e1k.Encapsulate()
	bench("primitive", "ML-KEM-1024", "KeyGen", 0, func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			_, _ = mlkem.GenerateKey1024()
		}
	})
	bench("primitive", "ML-KEM-1024", "Encaps", 0, func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			e1k.Encapsulate()
		}
	})
	bench("primitive", "ML-KEM-1024", "Decaps", 0, func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			_, _ = d1k.Decapsulate(ct1k)
		}
	})

	// CIRCL's X-Wing, for comparison with LatticeCore's stdlib-based LC-H1.
	xwSK, xwPK, _ := xwing.GenerateKeyPairPacked(rand.Reader)
	_, xwCT, _ := xwing.Encapsulate(xwPK, nil)
	bench("primitive", "X-Wing (CIRCL)", "KeyGen", 0, func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			_, _, _ = xwing.GenerateKeyPairPacked(rand.Reader)
		}
	})
	bench("primitive", "X-Wing (CIRCL)", "Encaps", 0, func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			_, _, _ = xwing.Encapsulate(xwPK, nil)
		}
	})
	bench("primitive", "X-Wing (CIRCL)", "Decaps", 0, func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			xwing.Decapsulate(xwCT, xwSK)
		}
	})

	edPub, edPriv, _ := ed25519.GenerateKey(rand.Reader)
	edSig := ed25519.Sign(edPriv, msg)
	bench("primitive", "Ed25519", "KeyGen", 0, func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			_, _, _ = ed25519.GenerateKey(rand.Reader)
		}
	})
	bench("primitive", "Ed25519", "Sign", len(msg), func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			ed25519.Sign(edPriv, msg)
		}
	})
	bench("primitive", "Ed25519", "Verify", len(msg), func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			ed25519.Verify(edPub, msg, edSig)
		}
	})

	m65pk, m65sk, _ := mldsa65.GenerateKey(rand.Reader)
	m65sig := make([]byte, mldsa65.SignatureSize)
	must(mldsa65.SignTo(m65sk, msg, nil, true, m65sig))
	bench("primitive", "ML-DSA-65", "KeyGen", 0, func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			_, _, _ = mldsa65.GenerateKey(rand.Reader)
		}
	})
	bench("primitive", "ML-DSA-65", "Sign", len(msg), func(b *testing.B) {
		sig := make([]byte, mldsa65.SignatureSize)
		for i := 0; i < b.N; i++ {
			_ = mldsa65.SignTo(m65sk, msg, nil, true, sig)
		}
	})
	bench("primitive", "ML-DSA-65", "Verify", len(msg), func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			mldsa65.Verify(m65pk, msg, nil, m65sig)
		}
	})
	simdfix.Clear() // see internal/simdfix: CIRCL's AVX2 ML-DSA code leaves YMM state dirty

	// The VZEROUPPER effect itself: ML-DSA-65 verify followed by 2,047
	// SHA-256 hashes (a 1,024-leaf Merkle tree's worth), with and without
	// clearing the upper YMM state in between.
	shaWork := func() {
		var buf [64]byte
		for j := 0; j < 2047; j++ {
			h := sha256.Sum256(buf[:])
			buf[0] = h[0]
		}
	}
	bench("primitive", "ML-DSA-65 Verify + 2047xSHA-256", "no VZEROUPPER", len(msg), func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			mldsa65.Verify(m65pk, msg, nil, m65sig)
			shaWork()
		}
	})
	bench("primitive", "ML-DSA-65 Verify + 2047xSHA-256", "with VZEROUPPER", len(msg), func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			mldsa65.Verify(m65pk, msg, nil, m65sig)
			simdfix.Clear()
			shaWork()
		}
	})
	simdfix.Clear()

	m87pk, m87sk, _ := mldsa87.GenerateKey(rand.Reader)
	m87sig := make([]byte, mldsa87.SignatureSize)
	must(mldsa87.SignTo(m87sk, msg, nil, true, m87sig))
	bench("primitive", "ML-DSA-87", "KeyGen", 0, func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			_, _, _ = mldsa87.GenerateKey(rand.Reader)
		}
	})
	bench("primitive", "ML-DSA-87", "Sign", len(msg), func(b *testing.B) {
		sig := make([]byte, mldsa87.SignatureSize)
		for i := 0; i < b.N; i++ {
			_ = mldsa87.SignTo(m87sk, msg, nil, true, sig)
		}
	})
	bench("primitive", "ML-DSA-87", "Verify", len(msg), func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			mldsa87.Verify(m87pk, msg, nil, m87sig)
		}
	})
	simdfix.Clear()

	// SLH-DSA (FIPS 205), the non-lattice anchor. Pure mode, empty context,
	// hedged signing. "s" (small) parameter sets: slow signing, small sigs.
	for _, id := range []slhdsa.ID{slhdsa.SHAKE_128s, slhdsa.SHAKE_192s, slhdsa.SHAKE_256s} {
		pk, sk, err := slhdsa.GenerateKey(rand.Reader, id)
		must(err)
		m := slhdsa.NewMessage(msg)
		sig, err := slhdsa.SignRandomized(&sk, rand.Reader, m, nil)
		must(err)
		name := id.String()
		bench("primitive", name, "KeyGen", 0, func(b *testing.B) {
			for i := 0; i < b.N; i++ {
				_, _, _ = slhdsa.GenerateKey(rand.Reader, id)
			}
		})
		bench("primitive", name, "Sign", len(msg), func(b *testing.B) {
			for i := 0; i < b.N; i++ {
				_, _ = slhdsa.SignRandomized(&sk, rand.Reader, m, nil)
			}
		})
		bench("primitive", name, "Verify", len(msg), func(b *testing.B) {
			for i := 0; i < b.N; i++ {
				slhdsa.Verify(&pk, m, sig, nil)
			}
		})
	}
}

// ---- suites (LatticeCore hybridkem + compositesig) ---------------------------

var suiteIDs = []suite.ID{suite.H1, suite.P1, suite.C0}

func benchSuites() {
	msg := make([]byte, 256)
	for _, id := range suiteIDs {
		s := string(id)
		pk, sk, err := hybridkem.KeyGen(id)
		must(err)
		_, ct, err := hybridkem.Encaps(pk)
		must(err)
		bench("suite", s+" KEM", "KeyGen", 0, func(b *testing.B) {
			for i := 0; i < b.N; i++ {
				_, _, _ = hybridkem.KeyGen(id)
			}
		})
		bench("suite", s+" KEM", "Encaps", 0, func(b *testing.B) {
			for i := 0; i < b.N; i++ {
				_, _, _ = hybridkem.Encaps(pk)
			}
		})
		bench("suite", s+" KEM", "Decaps", 0, func(b *testing.B) {
			for i := 0; i < b.N; i++ {
				_, _ = hybridkem.Decaps(sk, ct)
			}
		})

		spk, ssk, err := compositesig.KeyGen(id)
		must(err)
		sig, err := compositesig.Sign(ssk, "bench", msg)
		must(err)
		bench("suite", s+" SIG", "KeyGen", 0, func(b *testing.B) {
			for i := 0; i < b.N; i++ {
				_, _, _ = compositesig.KeyGen(id)
			}
		})
		bench("suite", s+" SIG", "Sign", len(msg), func(b *testing.B) {
			for i := 0; i < b.N; i++ {
				_, _ = compositesig.Sign(ssk, "bench", msg)
			}
		})
		bench("suite", s+" SIG", "Verify", len(msg), func(b *testing.B) {
			for i := 0; i < b.N; i++ {
				_ = compositesig.Verify(spk, "bench", msg, sig)
			}
		})
	}
}

// ---- higher-level components -------------------------------------------------

func benchComponents() {
	kek, err := envelope.NewSoftwareKEK("bench-kek")
	must(err)
	for _, size := range []int{256, 4096} {
		pt := make([]byte, size)
		blob, err := envelope.Seal(kek, suite.H1, pt, nil)
		must(err)
		bench("component", "envelope LC-H1", "Seal", size, func(b *testing.B) {
			for i := 0; i < b.N; i++ {
				_, _ = envelope.Seal(kek, suite.H1, pt, nil)
			}
		})
		bench("component", "envelope LC-H1", "Open", size, func(b *testing.B) {
			for i := 0; i < b.N; i++ {
				_, _ = envelope.Open(kek, blob, nil)
			}
		})
	}

	pk, sk, err := compositesig.KeyGen(suite.H1)
	must(err)
	signer := &webhook.Signer{Key: sk}
	verifier := &webhook.Verifier{Key: pk} // replay guard off: measure crypto + parsing only
	body := make([]byte, 512)
	for i := range body {
		body[i] = 'a'
	}
	hdr, err := signer.Sign(body)
	must(err)
	bench("component", "webhook LC-H1", "Sign", len(body), func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			_, _ = signer.Sign(body)
		}
	})
	bench("component", "webhook LC-H1", "Verify", len(body), func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			_ = verifier.Verify(hdr, body)
		}
	})

	data := []byte(`{"txn":"pay_123","amount":125000}`)
	bench("component", "auditlog LC-H1", "Append", len(data), func(b *testing.B) {
		l := auditlog.New(sk)
		for i := 0; i < b.N; i++ {
			_, _ = l.Append("svc", "payment.capture", data)
		}
	})
	l := auditlog.New(sk)
	for i := 0; i < 100; i++ {
		_, err := l.Append("svc", "payment.capture", data)
		must(err)
	}
	entries := l.Entries()
	bench("component", "auditlog LC-H1", "Verify100", 0, func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			_ = auditlog.Verify(pk, entries)
		}
	})
}

// ---- batch signing (batchsig) ----------------------------------------------------

var batchSizes = []int{128, 256, 1024}

type batchCase struct {
	id  suite.ID
	pk  *compositesig.PublicKey
	sk  *compositesig.PrivateKey
	apk *anchor.PublicKey
	ask *anchor.PrivateKey
}

var batchCases []batchCase

func setupBatchCases() {
	if batchCases != nil {
		return
	}
	h1pk, h1sk, err := compositesig.KeyGen(suite.H1)
	must(err)
	p1pk, p1sk, err := compositesig.KeyGen(suite.P1)
	must(err)
	apk, ask, err := anchor.KeyGen(anchor.DefaultAlg)
	must(err)
	batchCases = []batchCase{
		{suite.H1, h1pk, h1sk, nil, nil},
		{suite.D1, h1pk, h1sk, apk, ask},
		{suite.P1, p1pk, p1sk, nil, nil},
	}
}

// batchRecords returns n 32-byte records (e.g. audit-entry or transaction hashes).
func batchRecords(n int) [][]byte {
	out := make([][]byte, n)
	for i := range out {
		r := make([]byte, 32)
		_, _ = rand.Read(r)
		out[i] = r
	}
	return out
}

func benchBatches() {
	setupBatchCases()
	for _, c := range batchCases {
		signer, err := batchsig.NewSigner(c.id, c.sk, c.ask)
		must(err)
		v := &batchsig.Verifier{Primary: c.pk, Anchor: c.apk, Policy: suite.DefaultPolicy()}
		for _, n := range batchSizes {
			recs := batchRecords(n)
			rs, proofs, err := signer.SignBatch(1, recs)
			must(err)
			name := fmt.Sprintf("batchsig %s n=%d", c.id, n)
			bench("batch", name, "SignBatch", 32*n, func(b *testing.B) {
				for i := 0; i < b.N; i++ {
					_, _, _ = signer.SignBatch(uint64(i), recs)
				}
			})
			bench("batch", name, "VerifyRoot", 0, func(b *testing.B) {
				for i := 0; i < b.N; i++ {
					_ = v.VerifyRoot(rs)
				}
			})
			bench("batch", name, "VerifyProof", 32, func(b *testing.B) {
				// Inclusion proof only (root signature already checked and cached).
				for i := 0; i < b.N; i++ {
					_, _ = batchsig.ComputeRoot(rs.Suite, rs.N, recs[i%n], proofs[i%n])
				}
			})
			bench("batch", name, "VerifyBatch", 32*n, func(b *testing.B) {
				for i := 0; i < b.N; i++ {
					_ = v.VerifyBatch(recs, rs)
				}
			})
		}
	}
}

// ---- sizes ---------------------------------------------------------------------

type primitiveSize struct {
	Scheme       string `json:"scheme"`
	Kind         string `json:"kind"` // kem | sig
	PublicKey    int    `json:"public_key"`
	SecretKey    int    `json:"secret_key"`
	SecretSeed   int    `json:"secret_key_seed,omitempty"`
	Ciphertext   int    `json:"ciphertext,omitempty"`
	SharedSecret int    `json:"shared_secret,omitempty"`
	Signature    int    `json:"signature,omitempty"`
}

type suiteSize struct {
	Suite                 string             `json:"suite"`
	KEM                   string             `json:"kem"`
	Sig                   string             `json:"sig"`
	KEMSizes              hybridkem.Sizes    `json:"kem_sizes"`
	SigSizes              compositesig.Sizes `json:"sig_sizes"`
	MeasuredKEMPubEncoded int                `json:"measured_kem_public_key_encoded"`
	MeasuredCiphertext    int                `json:"measured_kem_ciphertext"`
	MeasuredSigPubEncoded int                `json:"measured_sig_public_key_encoded"`
	MeasuredSignature     int                `json:"measured_signature_encoded"`
	WebhookHeaderBytes    int                `json:"webhook_header_bytes"`
	EnvelopeOverheadBytes int                `json:"envelope_overhead_bytes"`
}

type batchSize struct {
	Suite             string  `json:"suite"`
	Anchor            string  `json:"anchor,omitempty"`
	N                 int     `json:"n"`
	Depth             int     `json:"depth"`
	HashBytes         int     `json:"hash_bytes"`
	RootSigEncoded    int     `json:"root_sig_encoded"`
	ProofEncoded      int     `json:"proof_encoded"`
	PerRecordEncoded  float64 `json:"per_record_encoded"`   // proof + root_sig/n
	RawS              int     `json:"raw_S"`                // signature(s) + public key(s), raw
	PerRecordRawModel float64 `json:"per_record_raw_model"` // S/n + h*depth (paper's padded-tree cost)
	UnbatchedRawS     int     `json:"unbatched_raw_S"`
}

type sizesFile struct {
	Note       string          `json:"note"`
	Primitives []primitiveSize `json:"primitives"`
	Suites     []suiteSize     `json:"suites"`
	Batches    []batchSize     `json:"batches"`
}

func measureSizes() sizesFile {
	f := sizesFile{
		Note: "Sizes in bytes. secret_key is the expanded key held in memory (X-Wing: the 32-byte seed); secret_key_seed is what LatticeCore stores. LC-H1 KEM = X-Wing (draft-connolly-cfrg-xwing-kem-11, test vectors pass). " +
			"*_encoded values include LatticeCore's self-describing header (version + suite ID + length prefixes).",
		Primitives: []primitiveSize{
			{Scheme: "X25519", Kind: "kem", PublicKey: 32, SecretKey: 32, Ciphertext: 32, SharedSecret: 32},
			{Scheme: "ML-KEM-768", Kind: "kem", PublicKey: mlkem.EncapsulationKeySize768, SecretKey: 2400, SecretSeed: mlkem.SeedSize, Ciphertext: mlkem.CiphertextSize768, SharedSecret: mlkem.SharedKeySize},
			{Scheme: "X-Wing", Kind: "kem", PublicKey: xwing.PublicKeySize, SecretKey: xwing.PrivateKeySize, SecretSeed: xwing.SeedSize, Ciphertext: xwing.CiphertextSize, SharedSecret: xwing.SharedKeySize},
			{Scheme: "ML-KEM-1024", Kind: "kem", PublicKey: mlkem.EncapsulationKeySize1024, SecretKey: 3168, SecretSeed: mlkem.SeedSize, Ciphertext: mlkem.CiphertextSize1024, SharedSecret: mlkem.SharedKeySize},
			{Scheme: "Ed25519", Kind: "sig", PublicKey: ed25519.PublicKeySize, SecretKey: ed25519.PrivateKeySize, SecretSeed: ed25519.SeedSize, Signature: ed25519.SignatureSize},
			{Scheme: "ML-DSA-65", Kind: "sig", PublicKey: mldsa65.PublicKeySize, SecretKey: mldsa65.PrivateKeySize, SecretSeed: mldsa65.SeedSize, Signature: mldsa65.SignatureSize},
			{Scheme: "ML-DSA-87", Kind: "sig", PublicKey: mldsa87.PublicKeySize, SecretKey: mldsa87.PrivateKeySize, SecretSeed: mldsa87.SeedSize, Signature: mldsa87.SignatureSize},
		},
	}
	for _, alg := range anchor.Algs() {
		z, err := anchor.SizesFor(alg)
		must(err)
		f.Primitives = append(f.Primitives, primitiveSize{Scheme: alg, Kind: "sig", PublicKey: z.PublicKey, SecretKey: z.PrivateKey, Signature: z.Signature})
	}
	body := make([]byte, 512)
	for _, id := range suiteIDs {
		s := suite.MustLookup(id)
		kz, err := hybridkem.SizesFor(id)
		must(err)
		sz, err := compositesig.SizesFor(id)
		must(err)
		kpk, _, err := hybridkem.KeyGen(id)
		must(err)
		_, ct, err := hybridkem.Encaps(kpk)
		must(err)
		spk, ssk, err := compositesig.KeyGen(id)
		must(err)
		sig, err := compositesig.Sign(ssk, "webhook", body)
		must(err)
		hdr, err := (&webhook.Signer{Key: ssk}).Sign(body)
		must(err)
		f.Suites = append(f.Suites, suiteSize{
			Suite: string(id), KEM: s.KEMName(), Sig: s.SigName(),
			KEMSizes: kz, SigSizes: sz,
			MeasuredKEMPubEncoded: len(kpk.Bytes()), MeasuredCiphertext: len(ct),
			MeasuredSigPubEncoded: len(spk.Bytes()), MeasuredSignature: len(sig),
			WebhookHeaderBytes:    len(webhook.HeaderName) + 2 + len(hdr),
			EnvelopeOverheadBytes: envelope.Overhead(id, "kek"),
		})
	}

	setupBatchCases()
	for _, c := range batchCases {
		signer, err := batchsig.NewSigner(c.id, c.sk, c.ask)
		must(err)
		sz, err := compositesig.SizesFor(suite.KeySuite(c.id))
		must(err)
		rawS := sz.Signature + sz.PublicKey
		anchorName := ""
		if c.ask != nil {
			az, err := anchor.SizesFor(c.ask.Alg)
			must(err)
			rawS += az.Signature + az.PublicKey
			anchorName = c.ask.Alg
		}
		_, hl, err := batchsig.HashFor(c.id)
		must(err)
		for _, n := range batchSizes {
			rs, proofs, err := signer.SignBatch(1, batchRecords(n))
			must(err)
			d := batchsig.Depth(uint64(n))
			rsLen, prLen := len(rs.Bytes()), len(proofs[0].Bytes())
			f.Batches = append(f.Batches, batchSize{
				Suite: string(c.id), Anchor: anchorName, N: n, Depth: d, HashBytes: hl,
				RootSigEncoded: rsLen, ProofEncoded: prLen,
				PerRecordEncoded:  float64(prLen) + float64(rsLen)/float64(n),
				RawS:              rawS,
				PerRecordRawModel: float64(rawS)/float64(n) + float64(hl*d),
				UnbatchedRawS:     rawS,
			})
		}
	}
	return f
}

// ---- environment ---------------------------------------------------------------

func cpuModel() string {
	switch runtime.GOOS {
	case "linux":
		if b, err := os.ReadFile("/proc/cpuinfo"); err == nil {
			for _, line := range strings.Split(string(b), "\n") {
				if strings.HasPrefix(line, "model name") {
					if _, v, ok := strings.Cut(line, ":"); ok {
						return strings.TrimSpace(v)
					}
				}
			}
		}
	case "darwin":
		if out, err := exec.Command("sysctl", "-n", "machdep.cpu.brand_string").Output(); err == nil {
			return strings.TrimSpace(string(out))
		}
	case "windows":
		if v := os.Getenv("PROCESSOR_IDENTIFIER"); v != "" {
			return v
		}
	}
	return "unknown"
}

func environment() map[string]any {
	deps := map[string]string{}
	if bi, ok := debug.ReadBuildInfo(); ok {
		for _, d := range bi.Deps {
			deps[d.Path] = d.Version
		}
	}
	keys := make([]string, 0, len(deps))
	for k := range deps {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	ordered := make([]map[string]string, 0, len(keys))
	for _, k := range keys {
		ordered = append(ordered, map[string]string{"module": k, "version": deps[k]})
	}
	return map[string]any{
		"generated_at": time.Now().UTC().Format(time.RFC3339),
		"go_version":   runtime.Version(),
		"goos":         runtime.GOOS,
		"goarch":       runtime.GOARCH,
		"num_cpu":      runtime.NumCPU(),
		"gomaxprocs":   runtime.GOMAXPROCS(0),
		"cpu_model":    cpuModel(),
		"dependencies": ordered,
	}
}

func writeJSON(path string, v any) {
	b, err := json.MarshalIndent(v, "", "  ")
	must(err)
	must(os.WriteFile(path, append(b, '\n'), 0o644))
}
