package auditlog

import (
	"bytes"
	"encoding/hex"
	"errors"
	"fmt"
	"testing"
	"time"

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

// dataEncodingCases are JSON documents passed to Append and the data bytes
// Append must store for them.
var dataEncodingCases = []struct{ name, data, stored string }{
	{"compact", `{"version":1}`, `{"version":1}`},
	{"non-compact", `{"a": 1}`, `{"a":1}`},
	{"multi-line", "{\n  \"a\": [1, 2],\n  \"b\": {\"c\": null}\n}\n", `{"a":[1,2],"b":{"c":null}}`},
	{"html", `{"note":"<b>&</b>"}`, `{"note":"<b>&</b>"}`},
	{"line-separators", "{\"s\":\"a\u2028b\u2029c\"}", `{"s":"a\u2028b\u2029c"}`},
	{"escapes-kept", `{"s":"\u0041\/","n":1.0e2}`, `{"s":"\u0041\/","n":1.0e2}`},
}

// TestJSONLRoundTripDataEncodings checks that a log persisted with
// WriteJSONL and read back with ReadJSONL still verifies for any valid JSON
// passed to Append, not only compact JSON without HTML characters.
func TestJSONLRoundTripDataEncodings(t *testing.T) {
	pk, sk, err := compositesig.KeyGen(suite.H1)
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range dataEncodingCases {
		t.Run(tc.name, func(t *testing.T) {
			l := New(sk)
			if _, err := l.Append("ops", "x", []byte(tc.data)); err != nil {
				t.Fatal(err)
			}
			var buf bytes.Buffer
			if err := WriteJSONL(&buf, l.Entries()); err != nil {
				t.Fatal(err)
			}
			got, err := ReadJSONL(&buf)
			if err != nil {
				t.Fatal(err)
			}
			if len(got) != 1 {
				t.Fatalf("read %d entries", len(got))
			}
			if string(got[0].Data) != tc.stored {
				t.Errorf("stored data %q, want %q", got[0].Data, tc.stored)
			}
			if err := VerifyHead(pk, got, l.Head()); err != nil {
				t.Fatalf("persisted log does not verify: %v", err)
			}
		})
	}
}

// TestEntryHashCompat pins entry hashes computed by the code before the
// JSONL round-trip fix. Compact data (with or without HTML characters) and
// nil data must keep the same hashes so existing logs still verify.
func TestEntryHashCompat(t *testing.T) {
	for _, tc := range []struct {
		id   suite.ID
		want []string
	}{
		{suite.H1, []string{
			"7b1dfc7485b4c69c9e6ab8f1428d889a6fa0615f5a3ae48283e4b86d14cdf0b2",
			"d9584e717a72dd19dc740e82c3a9d58962c4fbaaa34d76d63477dfa7ef3b50d1",
			"3a8edcf5c97383cfe3b2132774500970def7d8b1c941ea72ed831357436517c2",
		}},
		{suite.P1, []string{
			"cab8c4d6929ba8bb3abaedc9c1da2de6a188da04c627e5dd54b478e35343901f3ae13bb67a784c05feb49eae7a3fd432",
			"6c4b03a947e1a7c44c7dabf6e678683b3839680e10b9d7a8d4c2a019a0197c1486d82d916824b6835c5c4432d6db1fa4",
			"b8a9c36b490e056415d8939a593feb33f6c5c5850de0621a72ccda13be26e08e476ba755d6986a3d27c45dd709291313",
		}},
	} {
		_, sk, err := compositesig.KeyGen(tc.id)
		if err != nil {
			t.Fatal(err)
		}
		l := New(sk)
		l.Now = func() time.Time { return time.Unix(1765300000, 123) }
		for i, data := range [][]byte{[]byte(`{"version":1}`), []byte(`{"note":"<b>&</b>"}`), nil} {
			e, err := l.Append("ops@latticecore", "kek.rotate", data)
			if err != nil {
				t.Fatal(err)
			}
			if got := hex.EncodeToString(e.Hash); got != tc.want[i] {
				t.Errorf("%s entry %d hash %s, want %s", tc.id, i, got, tc.want[i])
			}
		}
	}
}

// TestAppendCanonicalisesData checks that whitespace in the JSON passed to
// Append does not change the entry hash.
func TestAppendCanonicalisesData(t *testing.T) {
	_, sk, err := compositesig.KeyGen(suite.H1)
	if err != nil {
		t.Fatal(err)
	}
	hashOf := func(data string) []byte {
		l := New(sk)
		l.Now = func() time.Time { return time.Unix(1765300000, 123) }
		e, err := l.Append("ops", "x", []byte(data))
		if err != nil {
			t.Fatal(err)
		}
		return e.Hash
	}
	if !bytes.Equal(hashOf(`{"a": 1}`), hashOf(`{"a":1}`)) {
		t.Fatal(`{"a": 1} and {"a":1} hash differently`)
	}
}

// FuzzJSONLRoundTrip checks that any data Append accepts is written as one
// JSONL line and still verifies after WriteJSONL/ReadJSONL. The seed corpus
// runs on every go test; run go test -fuzz=FuzzJSONLRoundTrip to explore.
func FuzzJSONLRoundTrip(f *testing.F) {
	for _, tc := range dataEncodingCases {
		f.Add([]byte(tc.data))
	}
	for _, s := range []string{"{\"s\":\"\xff\"}", `[1e400,-0,{"a":1,"a":2}]`, ` null `, `""`} {
		f.Add([]byte(s))
	}
	pk, sk, err := compositesig.KeyGen(suite.H1)
	if err != nil {
		f.Fatal(err)
	}
	f.Fuzz(func(t *testing.T, data []byte) {
		l := New(sk)
		if _, err := l.Append("ops", "x", data); err != nil {
			if !errors.Is(err, ErrInvalidData) {
				t.Fatal(err)
			}
			return // not JSON: rejected before signing, nothing to persist
		}
		var buf bytes.Buffer
		if err := WriteJSONL(&buf, l.Entries()); err != nil {
			t.Fatal(err)
		}
		if n := bytes.Count(buf.Bytes(), []byte("\n")); n != 1 {
			t.Fatalf("%d newlines for one entry", n)
		}
		got, err := ReadJSONL(&buf)
		if err != nil {
			t.Fatal(err)
		}
		if err := VerifyHead(pk, got, l.Head()); err != nil {
			t.Fatalf("data %q: persisted log does not verify: %v", data, err)
		}
	})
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
