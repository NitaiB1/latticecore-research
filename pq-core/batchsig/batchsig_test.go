package batchsig

import (
	"bytes"
	"errors"
	"fmt"
	"sync"
	"testing"

	"github.com/NitaiB1/latticecore-research/pq-core/anchor"
	"github.com/NitaiB1/latticecore-research/pq-core/compositesig"
	"github.com/NitaiB1/latticecore-research/pq-core/suite"
)

type keys struct {
	h1pk *compositesig.PublicKey
	h1sk *compositesig.PrivateKey
	p1pk *compositesig.PublicKey
	p1sk *compositesig.PrivateKey
	apk  *anchor.PublicKey
	ask  *anchor.PrivateKey
}

var (
	kOnce sync.Once
	k     keys
)

func testKeys(t testing.TB) keys {
	kOnce.Do(func() {
		var err error
		if k.h1pk, k.h1sk, err = compositesig.KeyGen(suite.H1); err != nil {
			panic(err)
		}
		if k.p1pk, k.p1sk, err = compositesig.KeyGen(suite.P1); err != nil {
			panic(err)
		}
		if k.apk, k.ask, err = anchor.KeyGen(anchor.DefaultAlg); err != nil {
			panic(err)
		}
	})
	return k
}

func records(n int) [][]byte {
	out := make([][]byte, n)
	for i := range out {
		out[i] = []byte(fmt.Sprintf(`{"tx":%d,"amount":"R%d.00"}`, i, 10+i))
	}
	return out
}

func TestDepth(t *testing.T) {
	cases := map[uint64]int{1: 0, 2: 1, 3: 2, 4: 2, 5: 3, 128: 7, 129: 8, 1024: 10}
	for n, d := range cases {
		if Depth(n) != d {
			t.Fatalf("Depth(%d)=%d want %d", n, Depth(n), d)
		}
	}
}

func TestSignVerifyAllSuites(t *testing.T) {
	k := testKeys(t)
	type tc struct {
		id     suite.ID
		pk     *compositesig.PublicKey
		sk     *compositesig.PrivateKey
		anchor bool
		hashL  int
	}
	for _, c := range []tc{
		{suite.H1, k.h1pk, k.h1sk, false, 32},
		{suite.D1, k.h1pk, k.h1sk, true, 32},
		{suite.P1, k.p1pk, k.p1sk, false, 48},
	} {
		for _, n := range []int{1, 2, 3, 7, 8, 9, 33} {
			var ask *anchor.PrivateKey
			var apk *anchor.PublicKey
			if c.anchor {
				ask, apk = k.ask, k.apk
			}
			s, err := NewSigner(c.id, c.sk, ask)
			if err != nil {
				t.Fatal(err)
			}
			recs := records(n)
			rs, proofs, err := s.SignBatch(42, recs)
			if err != nil {
				t.Fatal(err)
			}
			if len(rs.Root) != c.hashL {
				t.Fatalf("%s: root len %d", c.id, len(rs.Root))
			}
			v := &Verifier{Primary: c.pk, Anchor: apk, Policy: suite.DefaultPolicy()}
			if err := v.VerifyBatch(recs, rs); err != nil {
				t.Fatalf("%s n=%d VerifyBatch: %v", c.id, n, err)
			}
			for i := range recs {
				if len(proofs[i].Siblings) != Depth(uint64(n)) {
					t.Fatal("proof length must equal the padded depth")
				}
				// Round trip encodings too.
				rs2, err := ParseRootSig(rs.Bytes())
				if err != nil {
					t.Fatal(err)
				}
				p2, err := ParseProof(proofs[i].Bytes())
				if err != nil {
					t.Fatal(err)
				}
				if err := v.VerifyRecord(recs[i], p2, rs2); err != nil {
					t.Fatalf("%s n=%d i=%d: %v", c.id, n, i, err)
				}
			}
		}
	}
}

func TestTamperAndCrossUse(t *testing.T) {
	k := testKeys(t)
	s, _ := NewSigner(suite.D1, k.h1sk, k.ask)
	recs := records(9)
	rs, proofs, err := s.SignBatch(7, recs)
	if err != nil {
		t.Fatal(err)
	}
	v := &Verifier{Primary: k.h1pk, Anchor: k.apk, Policy: suite.DefaultPolicy()}

	// Modified record.
	if err := v.VerifyRecord([]byte("forged"), proofs[3], rs); !errors.Is(err, ErrBadProof) {
		t.Fatalf("modified record: %v", err)
	}
	// Proof for another position.
	if err := v.VerifyRecord(recs[3], proofs[4], rs); err == nil {
		t.Fatal("wrong-position proof accepted")
	}
	// Index relabel (leaf index is hashed in).
	p := proofs[3]
	p.Index = 2
	if err := v.VerifyRecord(recs[3], p, rs); err == nil {
		t.Fatal("index relabel accepted")
	}
	// Flipped sibling.
	p = proofs[3]
	p.Siblings = append([][]byte(nil), p.Siblings...)
	p.Siblings[1] = bytes.Clone(p.Siblings[1])
	p.Siblings[1][0] ^= 1
	if err := v.VerifyRecord(recs[3], p, rs); err == nil {
		t.Fatal("flipped sibling accepted")
	}
	// Short / long proofs.
	p = proofs[3]
	p.Siblings = p.Siblings[:len(p.Siblings)-1]
	if err := v.VerifyRecord(recs[3], p, rs); !errors.Is(err, ErrBadProof) {
		t.Fatal("short proof accepted")
	}
	// Out-of-range index (a padding leaf).
	p = proofs[0]
	p.Index = 12
	if err := v.VerifyRecord(recs[0], p, rs); !errors.Is(err, ErrBadProof) {
		t.Fatal("padding index accepted")
	}

	mutate := func(f func(r *RootSig)) *RootSig {
		r, _ := ParseRootSig(rs.Bytes())
		f(r)
		return r
	}
	// Anchor stripping and relabel to LC-H1.
	if err := v.VerifyRecord(recs[0], proofs[0], mutate(func(r *RootSig) { r.AnchorSig = nil })); !errors.Is(err, ErrAnchorRequired) {
		t.Fatalf("stripped anchor: %v", err)
	}
	stripped := mutate(func(r *RootSig) { r.Suite = suite.H1; r.AnchorAlg = ""; r.AnchorSig = nil })
	if err := (&Verifier{Primary: k.h1pk, Policy: suite.DefaultPolicy()}).VerifyRecord(recs[0], proofs[0], stripped); err == nil {
		t.Fatal("LC-D1 root relabelled as LC-H1 was accepted (stripping attack)")
	}
	// Batch ID / size / root changes.
	for name, f := range map[string]func(r *RootSig){
		"batchID": func(r *RootSig) { r.BatchID++ },
		"n":       func(r *RootSig) { r.N++ },
		"root":    func(r *RootSig) { r.Root[0] ^= 1 },
		"anchor":  func(r *RootSig) { r.AnchorSig[10] ^= 1 },
		"primary": func(r *RootSig) { r.PrimarySig[len(r.PrimarySig)-1] ^= 1 },
		"alg":     func(r *RootSig) { r.AnchorAlg = suite.SLHDSASHAKE192s },
	} {
		if err := v.VerifyRoot(mutate(f)); err == nil {
			t.Fatalf("tampered %s accepted", name)
		}
	}
	// Missing anchor key at verifier.
	if err := (&Verifier{Primary: k.h1pk, Policy: suite.DefaultPolicy()}).VerifyRoot(rs); !errors.Is(err, ErrAnchorRequired) {
		t.Fatal("verifier without anchor key must fail closed")
	}
	// Policy: CNSA-only verifier rejects LC-D1.
	if err := (&Verifier{Primary: k.h1pk, Anchor: k.apk, Policy: suite.CNSA2Policy()}).VerifyRoot(rs); err == nil {
		t.Fatal("CNSA policy accepted LC-D1")
	}
	// Whole-batch check catches a swapped record.
	bad := append([][]byte(nil), recs...)
	bad[0], bad[1] = bad[1], bad[0]
	if err := v.VerifyBatch(bad, rs); !errors.Is(err, ErrBadRoot) {
		t.Fatal("reordered batch accepted")
	}
	// Truncated encodings.
	b := rs.Bytes()
	if _, err := ParseRootSig(b[:len(b)-1]); err == nil {
		t.Fatal("truncated root sig accepted")
	}
}

func TestSignerValidation(t *testing.T) {
	k := testKeys(t)
	if _, err := NewSigner(suite.D1, k.h1sk, nil); !errors.Is(err, ErrAnchorRequired) {
		t.Fatal("D1 without anchor")
	}
	if _, err := NewSigner(suite.H1, k.h1sk, k.ask); !errors.Is(err, ErrAnchorForbidden) {
		t.Fatal("H1 with anchor")
	}
	if _, err := NewSigner(suite.P1, k.h1sk, nil); !errors.Is(err, ErrKeySuite) {
		t.Fatal("P1 with H1 key")
	}
	s, _ := NewSigner(suite.H1, k.h1sk, nil)
	if _, _, err := s.SignBatch(1, nil); !errors.Is(err, ErrEmptyBatch) {
		t.Fatal("empty batch")
	}
	if _, _, err := compositesig.KeyGen(suite.D1); err == nil {
		t.Fatal("compositesig must refuse LC-D1 keys (they are LC-H1 keys)")
	}
}

func BenchmarkSignBatch(b *testing.B) {
	k := testKeys(b)
	for _, n := range []int{128, 256, 1024} {
		recs := records(n)
		for _, c := range []struct {
			id  suite.ID
			sk  *compositesig.PrivateKey
			ask *anchor.PrivateKey
		}{{suite.H1, k.h1sk, nil}, {suite.D1, k.h1sk, k.ask}} {
			s, _ := NewSigner(c.id, c.sk, c.ask)
			b.Run(fmt.Sprintf("%s/n=%d", c.id, n), func(b *testing.B) {
				for i := 0; i < b.N; i++ {
					if _, _, err := s.SignBatch(uint64(i), recs); err != nil {
						b.Fatal(err)
					}
				}
			})
		}
	}
}
