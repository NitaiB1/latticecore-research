package auditlog

import (
	"bytes"
	"errors"
	"fmt"
	"testing"

	"github.com/NitaiB1/latticecore-research/pq-core/anchor"
	"github.com/NitaiB1/latticecore-research/pq-core/batchsig"
	"github.com/NitaiB1/latticecore-research/pq-core/compositesig"
	"github.com/NitaiB1/latticecore-research/pq-core/suite"
)

func build(t testing.TB, n int) (*compositesig.PublicKey, *Log) {
	pk, sk, err := compositesig.KeyGen(suite.H1)
	if err != nil {
		t.Fatal(err)
	}
	l := New(sk)
	for i := 0; i < n; i++ {
		if _, err := l.Append("ops@latticecore", "kek.rotate", []byte(fmt.Sprintf(`{"version":%d}`, i+1))); err != nil {
			t.Fatal(err)
		}
	}
	return pk, l
}

func expectBreak(t *testing.T, err error, index int) {
	t.Helper()
	var ce *ChainError
	if !errors.As(err, &ce) {
		t.Fatalf("expected ChainError, got %v", err)
	}
	if ce.Index != index {
		t.Fatalf("expected break at %d, got %d (%s)", index, ce.Index, ce.Reason)
	}
}

func TestVerifyValidChain(t *testing.T) {
	pk, l := build(t, 5)
	if err := Verify(pk, l.Entries()); err != nil {
		t.Fatal(err)
	}
	if err := VerifyHead(pk, l.Entries(), l.Head()); err != nil {
		t.Fatal(err)
	}
	if err := Verify(pk, nil); err != nil {
		t.Fatalf("empty chain: %v", err)
	}
}

func TestTamperDetection(t *testing.T) {
	pk, l := build(t, 5)

	e := l.Entries()
	e[2].Data = []byte(`{"version":999}`)
	expectBreak(t, Verify(pk, e), 2)

	e = l.Entries()
	e[1].Actor = "attacker"
	expectBreak(t, Verify(pk, e), 1)

	// Delete an entry from the middle.
	e = l.Entries()
	e = append(e[:2], e[3:]...)
	expectBreak(t, Verify(pk, e), 2)

	// Swap two entries.
	e = l.Entries()
	e[1], e[2] = e[2], e[1]
	expectBreak(t, Verify(pk, e), 1)

	// Recompute the hash after editing: signature no longer matches.
	e = l.Entries()
	e[3].Action = "kek.export"
	e[3].Hash = entryHash(suite.H1, &e[3])
	expectBreak(t, Verify(pk, e), 3)

	// Truncating the tail passes Verify but fails VerifyHead.
	e = l.Entries()[:4]
	if err := Verify(pk, e); err != nil {
		t.Fatalf("prefix should verify: %v", err)
	}
	expectBreak(t, VerifyHead(pk, e, l.Head()), 4)

	// Wrong key.
	other, _, _ := compositesig.KeyGen(suite.H1)
	expectBreak(t, Verify(other, l.Entries()), 0)
}

func TestInvalidData(t *testing.T) {
	_, l := build(t, 0)
	if _, err := l.Append("a", "b", []byte("{not json")); !errors.Is(err, ErrInvalidData) {
		t.Fatalf("expected ErrInvalidData, got %v", err)
	}
}

func TestJSONLRoundTrip(t *testing.T) {
	pk, l := build(t, 4)
	var buf bytes.Buffer
	if err := WriteJSONL(&buf, l.Entries()); err != nil {
		t.Fatal(err)
	}
	got, err := ReadJSONL(&buf)
	if err != nil {
		t.Fatal(err)
	}
	if len(got) != 4 {
		t.Fatalf("read %d entries", len(got))
	}
	if err := VerifyHead(pk, got, l.Head()); err != nil {
		t.Fatalf("persisted log does not verify: %v", err)
	}
}

func BenchmarkAuditLog(b *testing.B) {
	_, sk, _ := compositesig.KeyGen(suite.H1)
	l := New(sk)
	data := []byte(`{"txn":"pay_123","amount":125000}`)
	b.Run("LC-H1/Append", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			if _, err := l.Append("svc", "payment.capture", data); err != nil {
				b.Fatal(err)
			}
		}
	})
}

func TestP1LogUsesSHA384(t *testing.T) {
	pk, sk, err := compositesig.KeyGen(suite.P1)
	if err != nil {
		t.Fatal(err)
	}
	l := New(sk)
	for i := 0; i < 3; i++ {
		if _, err := l.Append("ops", "x", nil); err != nil {
			t.Fatal(err)
		}
	}
	e := l.Entries()
	if len(e[0].Hash) != 48 || len(e[0].PrevHash) != 48 {
		t.Fatalf("LC-P1 log must use SHA-384 entry hashes, got %d", len(e[0].Hash))
	}
	if err := Verify(pk, e); err != nil {
		t.Fatal(err)
	}
}

func TestCheckpointsDualAnchored(t *testing.T) {
	pk, sk, err := compositesig.KeyGen(suite.H1)
	if err != nil {
		t.Fatal(err)
	}
	apk, ask, err := anchor.KeyGen(anchor.DefaultAlg)
	if err != nil {
		t.Fatal(err)
	}
	signer, err := batchsig.NewSigner(suite.D1, sk, ask)
	if err != nil {
		t.Fatal(err)
	}
	v := &batchsig.Verifier{Primary: pk, Anchor: apk, Policy: suite.DefaultPolicy()}
	l := New(sk)
	add := func(n int) {
		for i := 0; i < n; i++ {
			if _, err := l.Append("ops", "payment.settle", []byte(fmt.Sprintf(`{"i":%d}`, i))); err != nil {
				t.Fatal(err)
			}
		}
	}
	if _, err := l.Checkpoint(signer); !errors.Is(err, ErrNothingToCheckpoint) {
		t.Fatal("empty checkpoint should fail")
	}
	add(5)
	if _, err := l.Checkpoint(signer); err != nil {
		t.Fatal(err)
	}
	add(3)
	if _, err := l.Checkpoint(signer); err != nil {
		t.Fatal(err)
	}
	add(2)
	cps := l.Checkpoints()
	unc, err := VerifyCheckpoints(v, l.Entries(), cps)
	if err != nil || unc != 2 || cps[1].FromSeq != 5 || cps[1].ToSeq != 7 {
		t.Fatalf("unc=%d err=%v cps=%+v", unc, err, cps)
	}
	if err := Verify(pk, l.Entries()); err != nil {
		t.Fatal(err)
	}
	// Edit an entry covered by checkpoint 1 (recomputing its hash).
	e := l.Entries()
	e[6].Action = "payment.reverse"
	e[6].Hash = entryHash(suite.H1, &e[6])
	if _, err := VerifyCheckpoints(v, e, cps); err == nil {
		t.Fatal("edited entry passed checkpoint verification")
	}
	// Gap in coverage.
	if _, err := VerifyCheckpoints(v, l.Entries(), cps[1:]); err == nil {
		t.Fatal("checkpoint gap accepted")
	}
	// Range relabel.
	bad := append([]Checkpoint(nil), cps...)
	bad[1].ToSeq = 8
	if _, err := VerifyCheckpoints(v, l.Entries(), bad); err == nil {
		t.Fatal("relabelled range accepted")
	}
	// Verifier without the anchor key fails closed.
	if _, err := VerifyCheckpoints(&batchsig.Verifier{Primary: pk, Policy: suite.DefaultPolicy()}, l.Entries(), cps); err == nil {
		t.Fatal("missing anchor key accepted")
	}
}
