package envelope

import (
	"bytes"
	"errors"
	"fmt"
	"testing"

	"github.com/NitaiB1/latticecore-research/pq-core/suite"
)

func newKEK(t testing.TB) *SoftwareKEK {
	k, err := NewSoftwareKEK("test-kek")
	if err != nil {
		t.Fatal(err)
	}
	return k
}

func TestSealOpen(t *testing.T) {
	k := newKEK(t)
	pt := []byte(`{"pan_token":"tok_8812","amount":125000}`)
	aad := []byte("merchant:4471/txn:99")
	blob, err := Seal(k, suite.H1, pt, aad)
	if err != nil {
		t.Fatal(err)
	}
	if len(blob) != len(pt)+Overhead(suite.H1, k.ID()) {
		t.Fatalf("blob %d bytes, expected %d", len(blob), len(pt)+Overhead(suite.H1, k.ID()))
	}
	got, err := Open(k, blob, aad)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, pt) {
		t.Fatal("plaintext mismatch")
	}
	h, _ := ParseHeader(blob)
	if h.Suite != suite.H1 || h.KEKID != "test-kek" || h.KEKVersion != 1 {
		t.Fatalf("header: %+v", h)
	}
}

func TestTamper(t *testing.T) {
	k := newKEK(t)
	blob, _ := Seal(k, suite.H1, []byte("secret"), []byte("aad"))

	if _, err := Open(k, blob, []byte("other")); err == nil {
		t.Fatal("wrong AAD accepted")
	}
	// Flip each byte after the magic; nothing may decrypt successfully.
	for i := 5; i < len(blob); i++ {
		bad := append([]byte(nil), blob...)
		bad[i] ^= 0x01
		if pt, err := Open(k, bad, []byte("aad")); err == nil {
			t.Fatalf("tampered byte %d decrypted to %q", i, pt)
		}
	}
	if _, err := Open(k, blob[:10], []byte("aad")); !errors.Is(err, ErrMalformed) {
		t.Fatalf("truncated: %v", err)
	}
	other := newKEK(t)
	if _, err := Open(other, blob, []byte("aad")); err == nil {
		t.Fatal("different KEK with same ID decrypted the blob")
	}
	k2, _ := NewSoftwareKEK("another-id")
	if _, err := Open(k2, blob, []byte("aad")); !errors.Is(err, ErrUnknownKEK) {
		t.Fatalf("kek id mismatch: %v", err)
	}
}

func TestRotationAndRewrap(t *testing.T) {
	k := newKEK(t)
	aad := []byte("obj-1")
	blob, _ := Seal(k, suite.H1, []byte("card vault record"), aad)

	v2, err := k.Rotate()
	if err != nil || v2 != 2 {
		t.Fatalf("rotate: %d %v", v2, err)
	}
	// Old blob still opens under the old version.
	if _, err := Open(k, blob, aad); err != nil {
		t.Fatalf("old blob unreadable after rotate: %v", err)
	}
	re, err := Rewrap(k, blob, aad)
	if err != nil {
		t.Fatal(err)
	}
	h, _ := ParseHeader(re)
	if h.KEKVersion != 2 {
		t.Fatalf("rewrapped version %d", h.KEKVersion)
	}
	h0, _ := ParseHeader(blob)
	if !bytes.Equal(h.Ciphertext, h0.Ciphertext) {
		t.Fatal("rewrap must not change the payload ciphertext")
	}
	if err := k.Retire(1); err != nil {
		t.Fatal(err)
	}
	if _, err := Open(k, blob, aad); !errors.Is(err, ErrUnknownVersion) {
		t.Fatalf("blob under retired version should fail: %v", err)
	}
	pt, err := Open(k, re, aad)
	if err != nil || string(pt) != "card vault record" {
		t.Fatalf("rewrapped blob: %q %v", pt, err)
	}
	if err := k.Retire(2); err == nil {
		t.Fatal("retiring the current version must fail")
	}
	// Rewrap at current version is a no-op.
	same, _ := Rewrap(k, re, aad)
	if !bytes.Equal(same, re) {
		t.Fatal("rewrap at current version changed the blob")
	}
}

func TestPKCS11Stub(t *testing.T) {
	h := &PKCS11KEK{Module: "/opt/hsm/lib.so", Label: "payments-kek", Version: 1}
	if _, err := Seal(h, suite.H1, []byte("x"), nil); !errors.Is(err, ErrHSMNotConfigured) {
		t.Fatalf("stub should report not configured: %v", err)
	}
}

func BenchmarkEnvelope(b *testing.B) {
	k := newKEK(b)
	for _, size := range []int{256, 4096} {
		pt := make([]byte, size)
		blob, _ := Seal(k, suite.H1, pt, nil)
		b.Run(fmt.Sprintf("Seal/%dB", size), func(b *testing.B) {
			b.ReportAllocs()
			b.SetBytes(int64(size))
			for i := 0; i < b.N; i++ {
				if _, err := Seal(k, suite.H1, pt, nil); err != nil {
					b.Fatal(err)
				}
			}
		})
		b.Run(fmt.Sprintf("Open/%dB", size), func(b *testing.B) {
			b.ReportAllocs()
			b.SetBytes(int64(size))
			for i := 0; i < b.N; i++ {
				if _, err := Open(k, blob, nil); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}
