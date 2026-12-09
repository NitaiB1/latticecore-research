package compositesig

import (
	"bytes"
	"crypto/ed25519"
	"errors"
	"testing"

	"github.com/NitaiB1/latticecore-research/pq-core/internal/wire"
	"github.com/NitaiB1/latticecore-research/pq-core/suite"
)

var allSuites = []suite.ID{suite.H1, suite.P1, suite.C0}

func TestSignVerify(t *testing.T) {
	msg := []byte("pay R1,250.00 to merchant 4471")
	for _, id := range allSuites {
		t.Run(string(id), func(t *testing.T) {
			pk, sk, err := KeyGen(id)
			if err != nil {
				t.Fatal(err)
			}
			sig, err := Sign(sk, "payment", msg)
			if err != nil {
				t.Fatal(err)
			}
			z, _ := SizesFor(id)
			if len(sig) != z.EncodedSignature {
				t.Fatalf("encoded sig %d bytes, SizesFor says %d", len(sig), z.EncodedSignature)
			}
			if err := Verify(pk, "payment", msg, sig); err != nil {
				t.Fatalf("valid signature rejected: %v", err)
			}
		})
	}
}

func TestNegative(t *testing.T) {
	pk, sk, _ := KeyGen(suite.H1)
	msg := []byte("transfer 100")
	sig, _ := Sign(sk, "payment", msg)

	if err := Verify(pk, "payment", []byte("transfer 900"), sig); !errors.Is(err, ErrInvalidSignature) {
		t.Fatalf("modified message: %v", err)
	}
	if err := Verify(pk, "webhook", msg, sig); !errors.Is(err, ErrInvalidSignature) {
		t.Fatalf("wrong context must fail (domain separation): %v", err)
	}
	other, _, _ := KeyGen(suite.H1)
	if err := Verify(other, "payment", msg, sig); !errors.Is(err, ErrInvalidSignature) {
		t.Fatalf("wrong key: %v", err)
	}
	// Flip one byte at every 97th position of the signature.
	for i := 8; i < len(sig); i += 97 {
		bad := append([]byte(nil), sig...)
		bad[i] ^= 0x01
		if err := Verify(pk, "payment", msg, bad); err == nil {
			t.Fatalf("tampered byte %d accepted", i)
		}
	}
	if err := Verify(pk, "payment", msg, sig[:len(sig)-1]); !errors.Is(err, ErrMalformed) {
		t.Fatalf("truncated: %v", err)
	}
}

// decode splits an encoded signature into its components (test helper).
func decode(t *testing.T, sig []byte) (suite.ID, []byte, []byte) {
	r := wire.Reader{B: sig}
	r.U8()
	id := suite.ID(r.Bytes8())
	ed := r.Bytes16()
	pq := r.Bytes16()
	if r.Err() != nil {
		t.Fatal(r.Err())
	}
	return id, ed, pq
}

func encode(id suite.ID, ed, pq []byte) []byte {
	var b wire.Builder
	b.U8(formatVersion)
	b.Bytes8([]byte(id))
	b.Bytes16(ed)
	b.Bytes16(pq)
	return b.B
}

func TestStrippingAttacks(t *testing.T) {
	pk, sk, _ := KeyGen(suite.H1)
	msg := []byte("m")
	sig, _ := Sign(sk, "ctx", msg)
	id, ed, pq := decode(t, sig)

	// Drop the PQ component: must fail even though Ed25519 alone is valid.
	if err := Verify(pk, "ctx", msg, encode(id, ed, nil)); !errors.Is(err, ErrInvalidSignature) {
		t.Fatalf("PQ-stripped signature accepted: %v", err)
	}
	// Drop the classical component.
	if err := Verify(pk, "ctx", msg, encode(id, nil, pq)); !errors.Is(err, ErrInvalidSignature) {
		t.Fatalf("Ed25519-stripped signature accepted: %v", err)
	}
	// Relabel as C0 and present to a C0 key built from the same Ed25519 key:
	// the suite is bound into M', so the Ed25519 signature does not transfer.
	c0 := &PublicKey{Suite: suite.C0, Ed25519: pk.Ed25519}
	if err := Verify(c0, "ctx", msg, encode(suite.C0, ed, nil)); !errors.Is(err, ErrInvalidSignature) {
		t.Fatalf("downgrade to C0 accepted: %v", err)
	}
	// Suite in signature differs from key suite.
	if err := Verify(pk, "ctx", msg, encode(suite.P1, ed, pq)); !errors.Is(err, ErrSuiteMismatch) {
		t.Fatalf("suite mismatch not detected: %v", err)
	}
	// Sanity: the raw Ed25519 component does verify over M' for H1,
	// so the failures above come from the composite rules, not a broken sig.
	if !ed25519.Verify(pk.Ed25519, message(suite.H1, "ctx", msg), ed) {
		t.Fatal("component Ed25519 signature unexpectedly invalid")
	}
}

func TestPolicy(t *testing.T) {
	pk, sk, _ := KeyGen(suite.C0)
	sig, _ := Sign(sk, "x", []byte("y"))
	if err := VerifyWithPolicy(pk, suite.DefaultPolicy(), "x", []byte("y"), sig); !errors.Is(err, suite.ErrSuiteNotAllowed) {
		t.Fatalf("default policy accepted C0 signature: %v", err)
	}
	if err := VerifyWithPolicy(pk, suite.LegacyInteropPolicy(), "x", []byte("y"), sig); err != nil {
		t.Fatalf("legacy policy rejected C0: %v", err)
	}
}

func TestKeyEncoding(t *testing.T) {
	for _, id := range allSuites {
		pk, sk, _ := KeyGen(id)
		pk2, err := ParsePublicKey(pk.Bytes(), suite.LegacyInteropPolicy())
		if err != nil {
			t.Fatalf("%s: %v", id, err)
		}
		sk2, err := ParsePrivateKey(sk.Bytes())
		if err != nil {
			t.Fatalf("%s: %v", id, err)
		}
		if !bytes.Equal(sk2.Public().Bytes(), pk.Bytes()) {
			t.Fatalf("%s: restored key differs", id)
		}
		sig, _ := Sign(sk2, "c", []byte("m"))
		if err := Verify(pk2, "c", []byte("m"), sig); err != nil {
			t.Fatalf("%s: round-tripped keys do not verify: %v", id, err)
		}
		z, _ := SizesFor(id)
		if len(pk.Bytes()) != z.EncodedPublicKey {
			t.Fatalf("%s: encoded pk %d, want %d", id, len(pk.Bytes()), z.EncodedPublicKey)
		}
	}
	h1, _, _ := KeyGen(suite.H1)
	enc := h1.Bytes()
	if _, err := ParsePublicKey(enc[:len(enc)-1], suite.DefaultPolicy()); !errors.Is(err, ErrMalformed) {
		t.Fatalf("truncated pk: %v", err)
	}
}

func TestSizes(t *testing.T) {
	z, _ := SizesFor(suite.H1)
	if z.PublicKey != 32+1952 || z.Signature != 64+3309 {
		t.Fatalf("H1 sizes: %+v", z)
	}
	z, _ = SizesFor(suite.P1)
	if z.PublicKey != 2592 || z.Signature != 4627 {
		t.Fatalf("P1 sizes: %+v", z)
	}
}

func BenchmarkSig(b *testing.B) {
	msg := make([]byte, 256)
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
		sig, _ := Sign(sk, "bench", msg)
		b.Run(string(id)+"/Sign", func(b *testing.B) {
			b.ReportAllocs()
			for i := 0; i < b.N; i++ {
				if _, err := Sign(sk, "bench", msg); err != nil {
					b.Fatal(err)
				}
			}
		})
		b.Run(string(id)+"/Verify", func(b *testing.B) {
			b.ReportAllocs()
			for i := 0; i < b.N; i++ {
				if err := Verify(pk, "bench", msg, sig); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}
