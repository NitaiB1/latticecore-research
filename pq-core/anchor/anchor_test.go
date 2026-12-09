package anchor

import (
	"bytes"
	"errors"
	"testing"

	"github.com/NitaiB1/latticecore-research/pq-core/suite"
)

func TestSizesFIPS205(t *testing.T) {
	want := map[string]Sizes{
		suite.SLHDSASHAKE128s: {32, 64, 7856},
		suite.SLHDSASHAKE192s: {48, 96, 16224},
		suite.SLHDSASHAKE256s: {64, 128, 29792},
	}
	for alg, w := range want {
		z, err := SizesFor(alg)
		if err != nil || z != w {
			t.Fatalf("%s: got %+v err %v, want %+v", alg, z, err, w)
		}
	}
	if _, err := SizesFor("SLH-DSA-NOPE"); !errors.Is(err, ErrUnsupportedAlg) {
		t.Fatal("expected ErrUnsupportedAlg")
	}
}

func TestSignVerifyAndTamper(t *testing.T) {
	pk, sk, err := KeyGen(DefaultAlg)
	if err != nil {
		t.Fatal(err)
	}
	msg := []byte("batch root")
	sig, err := Sign(sk, "batchroot", msg)
	if err != nil {
		t.Fatal(err)
	}
	if len(sig) != 7856 {
		t.Fatalf("sig len %d", len(sig))
	}
	if err := Verify(pk, "batchroot", msg, sig); err != nil {
		t.Fatal(err)
	}
	if err := Verify(pk, "batchroot", []byte("other"), sig); err == nil {
		t.Fatal("wrong message accepted")
	}
	if err := Verify(pk, "auditlog", msg, sig); err == nil {
		t.Fatal("wrong context accepted")
	}
	for _, i := range []int{0, 100, len(sig) / 2, len(sig) - 1} {
		bad := bytes.Clone(sig)
		bad[i] ^= 1
		if err := Verify(pk, "batchroot", msg, bad); err == nil {
			t.Fatalf("flipped byte %d accepted", i)
		}
	}
	if err := Verify(pk, "batchroot", msg, sig[:len(sig)-1]); err == nil {
		t.Fatal("truncated sig accepted")
	}
	pk2, _, _ := KeyGen(DefaultAlg)
	if err := Verify(pk2, "batchroot", msg, sig); err == nil {
		t.Fatal("other key accepted")
	}
	// Hedged signing: two signatures differ, both verify.
	sig2, _ := Sign(sk, "batchroot", msg)
	if bytes.Equal(sig, sig2) {
		t.Fatal("signing should be randomized")
	}
	if err := Verify(pk, "batchroot", msg, sig2); err != nil {
		t.Fatal(err)
	}
}

func TestEncodingRoundTrip(t *testing.T) {
	pk, sk, err := KeyGen(DefaultAlg)
	if err != nil {
		t.Fatal(err)
	}
	pk2, err := ParsePublicKey(pk.Bytes())
	if err != nil || !bytes.Equal(pk2.RawBytes(), pk.RawBytes()) || pk2.Alg != pk.Alg {
		t.Fatalf("public round trip: %v", err)
	}
	sk2, err := ParsePrivateKey(sk.Bytes())
	if err != nil {
		t.Fatal(err)
	}
	sig, _ := Sign(sk2, "x", []byte("m"))
	if err := Verify(pk, "x", []byte("m"), sig); err != nil {
		t.Fatalf("restored key signature invalid: %v", err)
	}
	b := pk.Bytes()
	if _, err := ParsePublicKey(b[:len(b)-1]); err == nil {
		t.Fatal("truncated key accepted")
	}
	if _, err := ParsePublicKey(append(bytes.Clone(b), 0)); err == nil {
		t.Fatal("trailing data accepted")
	}
}

func TestContextLimit(t *testing.T) {
	_, sk, _ := KeyGen(DefaultAlg)
	long := string(make([]byte, MaxContextLen+1))
	if _, err := Sign(sk, long, nil); !errors.Is(err, ErrContextTooLong) {
		t.Fatal("expected ErrContextTooLong")
	}
}
