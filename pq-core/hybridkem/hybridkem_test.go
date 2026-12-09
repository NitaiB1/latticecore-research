package hybridkem

import (
	"bytes"
	"crypto/rand"
	"crypto/sha3"
	"errors"
	"testing"

	"github.com/cloudflare/circl/kem/xwing"

	"github.com/NitaiB1/latticecore-research/pq-core/suite"
)

var allSuites = []suite.ID{suite.H1, suite.P1, suite.C0}

func TestRoundTrip(t *testing.T) {
	for _, id := range allSuites {
		t.Run(string(id), func(t *testing.T) {
			pk, sk, err := KeyGen(id)
			if err != nil {
				t.Fatal(err)
			}
			ss1, ct, err := Encaps(pk)
			if err != nil {
				t.Fatal(err)
			}
			z, _ := SizesFor(id)
			if len(ct) != z.Ciphertext || len(ss1) != SharedSecretSize {
				t.Fatalf("sizes: ct=%d want %d, ss=%d", len(ct), z.Ciphertext, len(ss1))
			}
			ss2, err := Decaps(sk, ct)
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Equal(ss1, ss2) {
				t.Fatal("shared secrets differ")
			}
		})
	}
}

func TestCombinerMatchesXWingSpec(t *testing.T) {
	// Recompute LC-H1's combiner by hand from the components to pin the
	// exact X-Wing construction (label last, no ML-KEM ciphertext).
	pk, sk, err := KeyGen(suite.H1)
	if err != nil {
		t.Fatal(err)
	}
	ss, ct, err := Encaps(pk)
	if err != nil {
		t.Fatal(err)
	}
	ctM, ctX := ct[:1088], ct[1088:]
	ssM, err := sk.d768.Decapsulate(ctM)
	if err != nil {
		t.Fatal(err)
	}
	peer, _ := sk.x.Curve().NewPublicKey(ctX)
	ssX, _ := sk.x.ECDH(peer)
	h := sha3.New256()
	h.Write(ssM)
	h.Write(ssX)
	h.Write(ctX)
	h.Write(pk.X25519)
	h.Write([]byte(`\.//^\`))
	if !bytes.Equal(h.Sum(nil), ss) {
		t.Fatal("combiner output does not match X-Wing")
	}
	if !bytes.Equal(XWingLabel, []byte{0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c}) {
		t.Fatal("X-Wing label constant wrong")
	}
	if len(pk.RawBytes()) != xwing.PublicKeySize || len(ct) != xwing.CiphertextSize || len(sk.RawBytes()) != xwing.PrivateKeySize {
		t.Fatal("encoding sizes differ from X-Wing")
	}
}

// TestXWingInteropWithCIRCL checks byte-level interoperability with
// CIRCL's kem/xwing, which is tested against the draft's test vectors.
func TestXWingInteropWithCIRCL(t *testing.T) {
	for i := 0; i < 20; i++ {
		seed := make([]byte, 32)
		rand.Read(seed)

		// Same seed -> identical public key encoding.
		ours, err := NewXWingKeyFromSeed(seed)
		if err != nil {
			t.Fatal(err)
		}
		cSK, cPK := xwing.DeriveKeyPairPacked(seed)
		if !bytes.Equal(ours.Public().RawBytes(), cPK) {
			t.Fatal("public key derived from seed differs from CIRCL X-Wing")
		}
		if !bytes.Equal(ours.RawBytes(), cSK) {
			t.Fatal("private key encoding differs from CIRCL X-Wing")
		}

		// Our Encaps -> CIRCL Decapsulate.
		parsed, err := ParseRawPublicKey(suite.H1, cPK)
		if err != nil {
			t.Fatal(err)
		}
		ss, ct, err := Encaps(parsed)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(xwing.Decapsulate(ct, cSK), ss) {
			t.Fatal("CIRCL could not decapsulate our ciphertext")
		}

		// CIRCL Encapsulate -> our Decaps.
		css, cct, err := xwing.Encapsulate(cPK, nil)
		if err != nil {
			t.Fatal(err)
		}
		got, err := Decaps(ours, cct)
		if err != nil || !bytes.Equal(got, css) {
			t.Fatalf("we could not decapsulate CIRCL's ciphertext: %v", err)
		}
	}
}

// TestXWingLowOrderPoint: a ciphertext whose X25519 part is a low-order
// point must decapsulate exactly as CIRCL/X-Wing does (all-zero X25519
// output), not error out.
func TestXWingLowOrderPoint(t *testing.T) {
	seed := make([]byte, 32)
	rand.Read(seed)
	ours, _ := NewXWingKeyFromSeed(seed)
	cSK, _ := xwing.DeriveKeyPairPacked(seed)
	_, ct, _ := Encaps(ours.Public())
	bad := append([]byte(nil), ct...)
	copy(bad[1088:], make([]byte, 32)) // u = 0 is a low-order point
	got, err := Decaps(ours, bad)
	if err != nil {
		t.Fatalf("low-order X25519 component should not error for X-Wing: %v", err)
	}
	if !bytes.Equal(got, xwing.Decapsulate(bad, cSK)) {
		t.Fatal("low-order handling differs from CIRCL X-Wing")
	}
	// LC-C0 (not X-Wing) rejects low-order points.
	_, c0, _ := KeyGen(suite.C0)
	if _, err := Decaps(c0, make([]byte, 32)); !errors.Is(err, ErrMalformed) {
		t.Fatalf("LC-C0 should reject a low-order point, got %v", err)
	}
}

func TestTamperedCiphertext(t *testing.T) {
	pk, sk, _ := KeyGen(suite.H1)
	ss, ct, _ := Encaps(pk)

	// Flip a bit in the ML-KEM part: implicit rejection gives a different secret.
	bad := append([]byte(nil), ct...)
	bad[10] ^= 1
	got, err := Decaps(sk, bad)
	if err != nil {
		t.Fatalf("ML-KEM implicit rejection should not error: %v", err)
	}
	if bytes.Equal(got, ss) {
		t.Fatal("tampered ML-KEM ciphertext produced the same secret")
	}

	// Flip a bit in the X25519 part: secret changes (or point is rejected).
	bad = append([]byte(nil), ct...)
	bad[len(bad)-1] ^= 0x40
	got, err = Decaps(sk, bad)
	if err == nil && bytes.Equal(got, ss) {
		t.Fatal("tampered X25519 ciphertext produced the same secret")
	}

	// Wrong length is an error.
	if _, err := Decaps(sk, ct[:len(ct)-1]); !errors.Is(err, ErrMalformed) {
		t.Fatalf("expected ErrMalformed, got %v", err)
	}
}

func TestWrongKey(t *testing.T) {
	pk, _, _ := KeyGen(suite.H1)
	_, other, _ := KeyGen(suite.H1)
	ss, ct, _ := Encaps(pk)
	got, err := Decaps(other, ct)
	if err == nil && bytes.Equal(got, ss) {
		t.Fatal("different key recovered the same secret")
	}
}

func TestPublicKeyEncoding(t *testing.T) {
	for _, id := range allSuites {
		pk, sk, _ := KeyGen(id)
		parsed, err := ParsePublicKey(pk.Bytes(), suite.LegacyInteropPolicy())
		if err != nil {
			t.Fatalf("%s: %v", id, err)
		}
		ss, ct, err := Encaps(parsed)
		if err != nil {
			t.Fatal(err)
		}
		got, _ := Decaps(sk, ct)
		if !bytes.Equal(got, ss) {
			t.Fatalf("%s: parsed key does not interoperate", id)
		}
	}
}

func TestPublicKeyPolicyAndMalformed(t *testing.T) {
	pk, _, _ := KeyGen(suite.C0)
	if _, err := ParsePublicKey(pk.Bytes(), suite.DefaultPolicy()); !errors.Is(err, suite.ErrSuiteNotAllowed) {
		t.Fatalf("default policy must reject C0 keys, got %v", err)
	}
	h1, _, _ := KeyGen(suite.H1)
	enc := h1.Bytes()
	if _, err := ParsePublicKey(enc[:len(enc)-3], suite.DefaultPolicy()); !errors.Is(err, ErrMalformed) {
		t.Fatalf("truncated key should be malformed, got %v", err)
	}
	if _, err := ParsePublicKey(append(enc, 0), suite.DefaultPolicy()); !errors.Is(err, ErrMalformed) {
		t.Fatalf("trailing bytes should be malformed, got %v", err)
	}
}

func TestPrivateKeyEncoding(t *testing.T) {
	for _, id := range allSuites {
		pk, sk, _ := KeyGen(id)
		sk2, err := ParsePrivateKey(sk.Bytes())
		if err != nil {
			t.Fatalf("%s: %v", id, err)
		}
		if !bytes.Equal(sk2.Public().Bytes(), pk.Bytes()) {
			t.Fatalf("%s: restored private key has different public key", id)
		}
		ss, ct, _ := Encaps(pk)
		got, _ := Decaps(sk2, ct)
		if !bytes.Equal(got, ss) {
			t.Fatalf("%s: restored key cannot decapsulate", id)
		}
	}
}

func TestSizes(t *testing.T) {
	want := map[suite.ID]Sizes{
		suite.H1: {PublicKey: 1184 + 32, PrivateKey: 32, Ciphertext: 1088 + 32, SharedSecret: 32},
		suite.P1: {PublicKey: 1568, PrivateKey: 64, Ciphertext: 1568, SharedSecret: 32},
		suite.C0: {PublicKey: 32, PrivateKey: 32, Ciphertext: 32, SharedSecret: 32},
	}
	for id, w := range want {
		got, err := SizesFor(id)
		if err != nil || got != w {
			t.Fatalf("%s: got %+v want %+v (%v)", id, got, w, err)
		}
	}
}

func BenchmarkKEM(b *testing.B) {
	for _, id := range allSuites {
		b.Run(string(id)+"/KeyGen", func(b *testing.B) {
			b.ReportAllocs()
			for i := 0; i < b.N; i++ {
				if _, _, err := KeyGen(id); err != nil {
					b.Fatal(err)
				}
			}
		})
		pk, sk, _ := KeyGen(id)
		_, ct, _ := Encaps(pk)
		b.Run(string(id)+"/Encaps", func(b *testing.B) {
			b.ReportAllocs()
			for i := 0; i < b.N; i++ {
				if _, _, err := Encaps(pk); err != nil {
					b.Fatal(err)
				}
			}
		})
		b.Run(string(id)+"/Decaps", func(b *testing.B) {
			b.ReportAllocs()
			for i := 0; i < b.N; i++ {
				if _, err := Decaps(sk, ct); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}

func TestDeriveKey(t *testing.T) {
	pk, sk, _ := KeyGen(suite.H1)
	ss, ct, _ := Encaps(pk)
	ss2, _ := Decaps(sk, ct)
	k1, err := DeriveKey(ss, ct, "session v1", 32)
	if err != nil {
		t.Fatal(err)
	}
	k2, _ := DeriveKey(ss2, ct, "session v1", 32)
	k3, _ := DeriveKey(ss2, ct, "session v2", 32)
	if !bytes.Equal(k1, k2) || bytes.Equal(k1, k3) || len(k1) != 32 {
		t.Fatal("DeriveKey: keys should match for same info and differ for different info")
	}
}

func TestDeriveKeyForCNSA(t *testing.T) {
	ss := bytes.Repeat([]byte{7}, 32)
	a, err := DeriveKeyFor(suite.P1, ss, nil, "info", 32)
	if err != nil {
		t.Fatal(err)
	}
	b, _ := DeriveKeyFor(suite.H1, ss, nil, "info", 32)
	c, _ := DeriveKey(ss, nil, "info", 32)
	if bytes.Equal(a, b) || !bytes.Equal(b, c) {
		t.Fatal("LC-P1 must use HKDF-SHA-384; other suites HKDF-SHA-256")
	}
	// LC-P1 round trip still agrees after the CNSA combiner change.
	pk, sk, err := KeyGen(suite.P1)
	if err != nil {
		t.Fatal(err)
	}
	ss1, ct, err := Encaps(pk)
	if err != nil {
		t.Fatal(err)
	}
	ss2, err := Decaps(sk, ct)
	if err != nil || !bytes.Equal(ss1, ss2) || len(ss1) != SharedSecretSize {
		t.Fatal("LC-P1 decapsulation mismatch")
	}
	if _, _, err := KeyGen(suite.D1); err == nil {
		t.Fatal("hybridkem must refuse LC-D1 keys (they are LC-H1 keys)")
	}
}
