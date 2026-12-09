// Package anchor provides LatticeCore's non-lattice "anchor" signatures:
// SLH-DSA (FIPS 205, stateless hash-based), used to co-sign Merkle batch
// roots alongside the suite's lattice signature (package batchsig).
//
// Why: Anthropic's four lattice papers (30 Nov 2026,
// github.com/anthropics/formal-math/tree/main/lattices) give asymptotic
// quantum algorithms against structured (module / NTRU) lattices over
// power-of-two cyclotomic rings. They are not practical against ML-KEM or
// ML-DSA parameters, but CIRG and NSA guidance both push algorithm
// diversity. SLH-DSA's security rests only on hash-function properties, so
// a record whose batch root carries both an ML-DSA and an SLH-DSA signature
// stays verifiable even if module lattices are later broken.
//
// SLH-DSA signatures are large (7,856 B for SHAKE-128s) and slow to make,
// which is fine here: one anchor signature covers a whole batch.
//
// Signing is hedged (randomized, FIPS 205 Algorithm 22 with fresh
// addrnd). The FIPS 205 context string is "LatticeCore/anchor/<context>".
package anchor

import (
	"crypto/rand"
	"errors"
	"fmt"

	"github.com/cloudflare/circl/sign/slhdsa"

	"github.com/NitaiB1/latticecore-research/pq-core/internal/wire"
	"github.com/NitaiB1/latticecore-research/pq-core/suite"
)

const (
	formatVersion = 1
	ctxPrefix     = "LatticeCore/anchor/"
	// MaxContextLen keeps the FIPS 205 context string within 255 bytes.
	MaxContextLen = 255 - len(ctxPrefix)
)

var (
	ErrUnsupportedAlg   = errors.New("anchor: unsupported anchor algorithm")
	ErrInvalidSignature = errors.New("anchor: invalid signature")
	ErrMalformed        = errors.New("anchor: malformed key or signature")
	ErrContextTooLong   = errors.New("anchor: context too long")
)

// DefaultAlg is the anchor used by suite LC-D1.
const DefaultAlg = suite.SLHDSASHAKE128s

var algs = map[string]slhdsa.ID{
	suite.SLHDSASHAKE128s: slhdsa.SHAKE_128s,
	suite.SLHDSASHAKE192s: slhdsa.SHAKE_192s,
	suite.SLHDSASHAKE256s: slhdsa.SHAKE_256s,
}

// Algs lists the supported anchor algorithms.
func Algs() []string {
	return []string{suite.SLHDSASHAKE128s, suite.SLHDSASHAKE192s, suite.SLHDSASHAKE256s}
}

func lookup(alg string) (slhdsa.ID, error) {
	id, ok := algs[alg]
	if !ok {
		return 0, fmt.Errorf("%w: %q", ErrUnsupportedAlg, alg)
	}
	return id, nil
}

// Sizes are raw FIPS 205 sizes in bytes.
type Sizes struct {
	PublicKey  int `json:"public_key"`
	PrivateKey int `json:"private_key"`
	Signature  int `json:"signature"`
}

// SizesFor returns raw sizes for alg.
func SizesFor(alg string) (Sizes, error) {
	id, err := lookup(alg)
	if err != nil {
		return Sizes{}, err
	}
	sc := id.Scheme()
	return Sizes{PublicKey: sc.PublicKeySize(), PrivateKey: sc.PrivateKeySize(), Signature: sc.SignatureSize()}, nil
}

// PublicKey is an anchor verification key.
type PublicKey struct {
	Alg string
	pk  slhdsa.PublicKey
}

// PrivateKey is an anchor signing key.
type PrivateKey struct {
	Alg string
	sk  slhdsa.PrivateKey
	pub *PublicKey
}

// Public returns the matching public key.
func (sk *PrivateKey) Public() *PublicKey { return sk.pub }

// KeyGen generates a fresh anchor key pair.
func KeyGen(alg string) (*PublicKey, *PrivateKey, error) {
	id, err := lookup(alg)
	if err != nil {
		return nil, nil, err
	}
	pk, sk, err := slhdsa.GenerateKey(rand.Reader, id)
	if err != nil {
		return nil, nil, err
	}
	pub := &PublicKey{Alg: alg, pk: pk}
	return pub, &PrivateKey{Alg: alg, sk: sk, pub: pub}, nil
}

func fipsContext(context string) ([]byte, error) {
	if len(context) > MaxContextLen {
		return nil, ErrContextTooLong
	}
	return []byte(ctxPrefix + context), nil
}

// Sign returns a hedged SLH-DSA signature over msg under context.
func Sign(sk *PrivateKey, context string, msg []byte) ([]byte, error) {
	ctx, err := fipsContext(context)
	if err != nil {
		return nil, err
	}
	return slhdsa.SignRandomized(&sk.sk, rand.Reader, slhdsa.NewMessage(msg), ctx)
}

// Verify checks an anchor signature.
func Verify(pk *PublicKey, context string, msg, sig []byte) error {
	ctx, err := fipsContext(context)
	if err != nil {
		return err
	}
	z, err := SizesFor(pk.Alg)
	if err != nil {
		return err
	}
	if len(sig) != z.Signature {
		return ErrInvalidSignature
	}
	if !slhdsa.Verify(&pk.pk, slhdsa.NewMessage(msg), sig, ctx) {
		return ErrInvalidSignature
	}
	return nil
}

// RawBytes returns the bare FIPS 205 public key (PK.seed || PK.root).
func (pk *PublicKey) RawBytes() []byte {
	b, err := pk.pk.MarshalBinary()
	if err != nil {
		panic(err) // unreachable for a valid key
	}
	return b
}

// Bytes encodes the public key: version || len8 alg || len16 raw.
func (pk *PublicKey) Bytes() []byte {
	var b wire.Builder
	b.U8(formatVersion)
	b.Bytes8([]byte(pk.Alg))
	b.Bytes16(pk.RawBytes())
	return b.B
}

// ParsePublicKey decodes Bytes().
func ParsePublicKey(data []byte) (*PublicKey, error) {
	r := wire.Reader{B: data}
	ver := r.U8()
	alg := string(r.Bytes8())
	raw := r.Bytes16()
	if r.Err() != nil || !r.Empty() || ver != formatVersion {
		return nil, ErrMalformed
	}
	id, err := lookup(alg)
	if err != nil {
		return nil, err
	}
	pk := slhdsa.PublicKey{ID: id}
	if err := pk.UnmarshalBinary(raw); err != nil {
		return nil, ErrMalformed
	}
	return &PublicKey{Alg: alg, pk: pk}, nil
}

// Bytes encodes the private key: version || len8 alg || len16 raw.
// Treat the output as secret key material.
func (sk *PrivateKey) Bytes() []byte {
	raw, err := sk.sk.MarshalBinary()
	if err != nil {
		panic(err)
	}
	var b wire.Builder
	b.U8(formatVersion)
	b.Bytes8([]byte(sk.Alg))
	b.Bytes16(raw)
	return b.B
}

// ParsePrivateKey decodes PrivateKey.Bytes().
func ParsePrivateKey(data []byte) (*PrivateKey, error) {
	r := wire.Reader{B: data}
	ver := r.U8()
	alg := string(r.Bytes8())
	raw := r.Bytes16()
	if r.Err() != nil || !r.Empty() || ver != formatVersion {
		return nil, ErrMalformed
	}
	id, err := lookup(alg)
	if err != nil {
		return nil, err
	}
	sk := slhdsa.PrivateKey{ID: id}
	if err := sk.UnmarshalBinary(raw); err != nil {
		return nil, ErrMalformed
	}
	pub := &PublicKey{Alg: alg, pk: sk.PublicKey()}
	return &PrivateKey{Alg: alg, sk: sk, pub: pub}, nil
}
