package suite

import (
	"errors"
	"testing"
)

func TestRegistry(t *testing.T) {
	h1 := MustLookup(H1)
	if !h1.IsHybrid() || h1.PQKEM != MLKEM768 || h1.PQSig != MLDSA65 || h1.Legacy {
		t.Fatalf("unexpected LC-H1 definition: %+v", h1)
	}
	if h1.KEMConstruction != XWing || h1.KEMName() != "X-Wing (X25519+ML-KEM-768)" || h1.SigName() != "Ed25519+ML-DSA-65" {
		t.Fatalf("names: %s / %s", h1.KEMName(), h1.SigName())
	}
	p1 := MustLookup(P1)
	if p1.KEMName() != "ML-KEM-1024" || p1.IsHybrid() || p1.ClassicalKEM != "" || p1.PQKEM != MLKEM1024 || p1.NISTLevel != 5 {
		t.Fatalf("unexpected LC-P1 definition: %+v", p1)
	}
	c0 := MustLookup(C0)
	if !c0.Legacy || c0.PQKEM != "" || c0.PQSig != "" {
		t.Fatalf("unexpected LC-C0 definition: %+v", c0)
	}
	if !p1.CNSA2 || p1.Hash != SHA512 || p1.KDF != HKDFSHA384 || p1.AEAD != AES256GCM {
		t.Fatalf("LC-P1 must be the CNSA 2.0 profile: %+v", p1)
	}
	d1 := MustLookup(D1)
	if d1.Base != H1 || d1.Anchor != SLHDSASHAKE128s || d1.SigName() != h1.SigName() || d1.CNSA2 {
		t.Fatalf("unexpected LC-D1 definition: %+v", d1)
	}
	if len(All()) != 4 {
		t.Fatalf("expected 4 suites, got %d", len(All()))
	}
}

func TestLookupUnknown(t *testing.T) {
	if _, err := Lookup("LC-X9"); !errors.Is(err, ErrUnknownSuite) {
		t.Fatalf("expected ErrUnknownSuite, got %v", err)
	}
}

func TestDefaultPolicy(t *testing.T) {
	p := DefaultPolicy()
	if err := p.Check(H1); err != nil {
		t.Fatal(err)
	}
	if err := p.Check(P1); err != nil {
		t.Fatal(err)
	}
	if err := p.Check(C0); !errors.Is(err, ErrSuiteNotAllowed) {
		t.Fatalf("C0 should be denied, got %v", err)
	}
	if err := p.Check("nope"); !errors.Is(err, ErrUnknownSuite) {
		t.Fatalf("unknown should be rejected, got %v", err)
	}
}

func TestLegacyNeedsBothFlags(t *testing.T) {
	// Listed but AllowLegacy not set: still rejected.
	p := Policy{Allowed: map[ID]bool{C0: true}}
	if err := p.Check(C0); !errors.Is(err, ErrLegacySuite) {
		t.Fatalf("expected ErrLegacySuite, got %v", err)
	}
	if err := LegacyInteropPolicy().Check(C0); err != nil {
		t.Fatalf("legacy interop policy should allow C0: %v", err)
	}
}

func TestPolicyCanRestrictToP1(t *testing.T) {
	p := Policy{Allowed: map[ID]bool{P1: true}}
	if err := p.Check(H1); !errors.Is(err, ErrSuiteNotAllowed) {
		t.Fatalf("H1 should be denied under P1-only policy, got %v", err)
	}
}

func TestKeySuiteAndCNSA2Policy(t *testing.T) {
	if KeySuite(D1) != H1 || KeySuite(H1) != H1 || KeySuite(P1) != P1 {
		t.Fatal("KeySuite mapping wrong")
	}
	p := CNSA2Policy()
	if err := p.Check(P1); err != nil {
		t.Fatal(err)
	}
	for _, id := range []ID{H1, D1, C0} {
		if err := p.Check(id); err == nil {
			t.Fatalf("%s must be rejected by the CNSA 2.0 policy", id)
		}
	}
	if err := DefaultPolicy().Check(D1); err != nil {
		t.Fatal(err)
	}
}
