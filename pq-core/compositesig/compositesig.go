// Package compositesig implements LatticeCore composite signatures.
//
// For LC-H1 a signature is an Ed25519 signature AND an ML-DSA-65 signature
// over the same domain-separated message. Verification requires both, so a
// forger must break both schemes. LC-P1 uses ML-DSA-87 alone and LC-C0 uses
// Ed25519 alone, through the same API.
//
// The signed message is
//
//	M' = "LatticeCore-Composite-v1" || 0x00 || len8(suite) || suite ||
//	     len16(context) || context || D(msg)
//
// with D = SHA3-512, except for LC-P1 (CNSA 2.0 profile) where D = SHA-512.
//
// Here context is an application label such as "webhook" or "auditlog".
// ML-DSA additionally receives the FIPS 204 context string "LatticeCore/<suite>".
// Including the suite ID in M' stops a hybrid signature from being stripped
// down and accepted as a single-algorithm one (downgrade / stripping attacks).
//
// ML-DSA signing is hedged (randomized), as recommended by FIPS 204.
package compositesig

import (
	"crypto/ed25519"
	"crypto/rand"
	"crypto/sha3"
	"crypto/sha512"
	"errors"
	"fmt"

	"github.com/cloudflare/circl/sign/mldsa/mldsa65"
	"github.com/cloudflare/circl/sign/mldsa/mldsa87"

	"github.com/NitaiB1/latticecore-research/pq-core/internal/simdfix"
	"github.com/NitaiB1/latticecore-research/pq-core/internal/wire"
	"github.com/NitaiB1/latticecore-research/pq-core/suite"
)

const (
	domainPrefix  = "LatticeCore-Composite-v1"
	formatVersion = 1
	seedSize      = 32
	maxContextLen = 1024
)

var (
	ErrInvalidSignature = errors.New("compositesig: invalid signature")
	ErrMalformed        = errors.New("compositesig: malformed key or signature")
	ErrSuiteMismatch    = errors.New("compositesig: signature suite does not match key suite")
	ErrUnsupportedSuite = errors.New("compositesig: suite has no signature support here")
	ErrContextTooLong   = errors.New("compositesig: context too long")
)

// ---- PQ component adapters ------------------------------------------------

type pqPub interface {
	verify(msg, ctx, sig []byte) bool
	bytes() []byte
}

type pqPriv interface {
	sign(msg, ctx []byte) ([]byte, error)
	public() pqPub
}

type pqImpl struct {
	pkSize, skSize, sigSize int
	fromSeed                func(seed []byte) pqPriv
	parsePub                func(b []byte) (pqPub, error)
}

type m65pub struct{ pk *mldsa65.PublicKey }
type m65priv struct {
	sk *mldsa65.PrivateKey
	pk *mldsa65.PublicKey
}

func (p m65pub) verify(msg, ctx, sig []byte) bool {
	defer simdfix.Clear()
	return mldsa65.Verify(p.pk, msg, ctx, sig)
}
func (p m65pub) bytes() []byte  { return p.pk.Bytes() }
func (k m65priv) public() pqPub { return m65pub{k.pk} }
func (k m65priv) sign(msg, ctx []byte) ([]byte, error) {
	defer simdfix.Clear()
	sig := make([]byte, mldsa65.SignatureSize)
	return sig, mldsa65.SignTo(k.sk, msg, ctx, true, sig)
}

type m87pub struct{ pk *mldsa87.PublicKey }
type m87priv struct {
	sk *mldsa87.PrivateKey
	pk *mldsa87.PublicKey
}

func (p m87pub) verify(msg, ctx, sig []byte) bool {
	defer simdfix.Clear()
	return mldsa87.Verify(p.pk, msg, ctx, sig)
}
func (p m87pub) bytes() []byte  { return p.pk.Bytes() }
func (k m87priv) public() pqPub { return m87pub{k.pk} }
func (k m87priv) sign(msg, ctx []byte) ([]byte, error) {
	defer simdfix.Clear()
	sig := make([]byte, mldsa87.SignatureSize)
	return sig, mldsa87.SignTo(k.sk, msg, ctx, true, sig)
}

var pqImpls = map[string]pqImpl{
	suite.MLDSA65: {
		pkSize: mldsa65.PublicKeySize, skSize: mldsa65.PrivateKeySize, sigSize: mldsa65.SignatureSize,
		fromSeed: func(seed []byte) pqPriv {
			var s [mldsa65.SeedSize]byte
			copy(s[:], seed)
			pk, sk := mldsa65.NewKeyFromSeed(&s)
			simdfix.Clear()
			return m65priv{sk, pk}
		},
		parsePub: func(b []byte) (pqPub, error) {
			pk := new(mldsa65.PublicKey)
			if err := pk.UnmarshalBinary(b); err != nil {
				return nil, err
			}
			return m65pub{pk}, nil
		},
	},
	suite.MLDSA87: {
		pkSize: mldsa87.PublicKeySize, skSize: mldsa87.PrivateKeySize, sigSize: mldsa87.SignatureSize,
		fromSeed: func(seed []byte) pqPriv {
			var s [mldsa87.SeedSize]byte
			copy(s[:], seed)
			pk, sk := mldsa87.NewKeyFromSeed(&s)
			simdfix.Clear()
			return m87priv{sk, pk}
		},
		parsePub: func(b []byte) (pqPub, error) {
			pk := new(mldsa87.PublicKey)
			if err := pk.UnmarshalBinary(b); err != nil {
				return nil, err
			}
			return m87pub{pk}, nil
		},
	},
}

// ---- Keys -------------------------------------------------------------------

// PublicKey is a composite verification key.
type PublicKey struct {
	Suite   suite.ID
	Ed25519 ed25519.PublicKey // nil if unused
	pq      pqPub             // nil if unused
}

// PQBytes returns the encoded ML-DSA public key, or nil.
func (pk *PublicKey) PQBytes() []byte {
	if pk.pq == nil {
		return nil
	}
	return pk.pq.bytes()
}

// PrivateKey is a composite signing key. It stores 32-byte seeds and
// expands them on load.
type PrivateKey struct {
	Suite  suite.ID
	edSeed []byte
	pqSeed []byte
	ed     ed25519.PrivateKey
	pq     pqPriv
	pub    *PublicKey
}

// Public returns the matching public key.
func (sk *PrivateKey) Public() *PublicKey { return sk.pub }

// KeyGen creates a fresh composite key pair for suite id.
func KeyGen(id suite.ID) (*PublicKey, *PrivateKey, error) {
	var edSeed, pqSeed []byte
	s, err := suite.Lookup(id)
	if err != nil {
		return nil, nil, err
	}
	if s.ClassicalSig != "" {
		edSeed = make([]byte, seedSize)
		if _, err := rand.Read(edSeed); err != nil {
			return nil, nil, err
		}
	}
	if s.PQSig != "" {
		pqSeed = make([]byte, seedSize)
		if _, err := rand.Read(pqSeed); err != nil {
			return nil, nil, err
		}
	}
	sk, err := fromSeeds(id, edSeed, pqSeed)
	if err != nil {
		return nil, nil, err
	}
	return sk.pub, sk, nil
}

func fromSeeds(id suite.ID, edSeed, pqSeed []byte) (*PrivateKey, error) {
	s, err := suite.Lookup(id)
	if err != nil {
		return nil, err
	}
	if s.Base != "" {
		// e.g. LC-D1: per-message keys belong to the base suite (LC-H1);
		// the anchor lives in package anchor and is used by batchsig.
		return nil, fmt.Errorf("%w: %s uses %s keys", ErrUnsupportedSuite, id, s.Base)
	}
	sk := &PrivateKey{Suite: id}
	pk := &PublicKey{Suite: id}
	switch s.ClassicalSig {
	case suite.Ed25519:
		if len(edSeed) != seedSize {
			return nil, ErrMalformed
		}
		sk.edSeed = append([]byte(nil), edSeed...)
		sk.ed = ed25519.NewKeyFromSeed(edSeed)
		pk.Ed25519 = sk.ed.Public().(ed25519.PublicKey)
	case "":
		if len(edSeed) != 0 {
			return nil, ErrMalformed
		}
	default:
		return nil, ErrUnsupportedSuite
	}
	if s.PQSig != "" {
		impl, ok := pqImpls[s.PQSig]
		if !ok {
			return nil, ErrUnsupportedSuite
		}
		if len(pqSeed) != seedSize {
			return nil, ErrMalformed
		}
		sk.pqSeed = append([]byte(nil), pqSeed...)
		sk.pq = impl.fromSeed(pqSeed)
		pk.pq = sk.pq.public()
	} else if len(pqSeed) != 0 {
		return nil, ErrMalformed
	}
	if sk.ed == nil && sk.pq == nil {
		return nil, ErrUnsupportedSuite
	}
	sk.pub = pk
	return sk, nil
}

// ---- Sign / Verify ------------------------------------------------------------

// digest is SHA3-512 for most suites and SHA-512 for LC-P1, whose CNSA 2.0
// profile allows only SHA-384/SHA-512.
func digest(id suite.ID, msg []byte) [64]byte {
	if id == suite.P1 {
		return sha512.Sum512(msg)
	}
	return sha3.Sum512(msg)
}

func message(id suite.ID, context string, msg []byte) []byte {
	digest := digest(id, msg)
	var b wire.Builder
	b.Raw([]byte(domainPrefix))
	b.U8(0)
	b.Bytes8([]byte(id))
	b.Bytes16([]byte(context))
	b.Raw(digest[:])
	return b.B
}

func pqContext(id suite.ID) []byte { return []byte("LatticeCore/" + string(id)) }

// Sign produces a composite signature over msg under the given application
// context label.
func Sign(sk *PrivateKey, context string, msg []byte) ([]byte, error) {
	if len(context) > maxContextLen {
		return nil, ErrContextTooLong
	}
	m := message(sk.Suite, context, msg)
	var edSig, pqSig []byte
	if sk.ed != nil {
		edSig = ed25519.Sign(sk.ed, m)
	}
	if sk.pq != nil {
		var err error
		if pqSig, err = sk.pq.sign(m, pqContext(sk.Suite)); err != nil {
			return nil, err
		}
	}
	var b wire.Builder
	b.U8(formatVersion)
	b.Bytes8([]byte(sk.Suite))
	b.Bytes16(edSig)
	b.Bytes16(pqSig)
	return b.B, nil
}

// SignatureSuite returns the suite ID embedded in an encoded signature.
func SignatureSuite(sig []byte) (suite.ID, error) {
	r := wire.Reader{B: sig}
	if r.U8() != formatVersion {
		return "", ErrMalformed
	}
	id := suite.ID(r.Bytes8())
	if r.Err() != nil {
		return "", ErrMalformed
	}
	return id, nil
}

// Verify checks sig over msg and context. Every component required by the
// key's suite must be present and valid.
func Verify(pk *PublicKey, context string, msg, sig []byte) error {
	r := wire.Reader{B: sig}
	if r.U8() != formatVersion {
		return ErrMalformed
	}
	id := suite.ID(r.Bytes8())
	edSig := r.Bytes16()
	pqSig := r.Bytes16()
	if r.Err() != nil || !r.Empty() {
		return ErrMalformed
	}
	if id != pk.Suite {
		return fmt.Errorf("%w: sig=%q key=%q", ErrSuiteMismatch, id, pk.Suite)
	}
	if len(context) > maxContextLen {
		return ErrContextTooLong
	}
	m := message(id, context, msg)
	// Each component: required iff the key has it; extra components rejected.
	if (pk.Ed25519 != nil) != (len(edSig) != 0) || (pk.pq != nil) != (len(pqSig) != 0) {
		return ErrInvalidSignature
	}
	edOK, pqOK := true, true
	if pk.Ed25519 != nil {
		edOK = len(edSig) == ed25519.SignatureSize && ed25519.Verify(pk.Ed25519, m, edSig)
	}
	if pk.pq != nil {
		pqOK = pk.pq.verify(m, pqContext(id), pqSig)
	}
	if !edOK || !pqOK {
		return ErrInvalidSignature
	}
	return nil
}

// VerifyWithPolicy is Verify plus a policy check on the signature's suite.
func VerifyWithPolicy(pk *PublicKey, policy suite.Policy, context string, msg, sig []byte) error {
	id, err := SignatureSuite(sig)
	if err != nil {
		return err
	}
	if err := policy.Check(id); err != nil {
		return err
	}
	return Verify(pk, context, msg, sig)
}

// ---- Encoding -------------------------------------------------------------------

// Bytes encodes the public key: version || suite || ed25519 (len16) || ml-dsa (len16).
func (pk *PublicKey) Bytes() []byte {
	var b wire.Builder
	b.U8(formatVersion)
	b.Bytes8([]byte(pk.Suite))
	b.Bytes16(pk.Ed25519)
	b.Bytes16(pk.PQBytes())
	return b.B
}

// ParsePublicKey decodes a public key and checks its suite against policy.
func ParsePublicKey(data []byte, policy suite.Policy) (*PublicKey, error) {
	r := wire.Reader{B: data}
	if r.U8() != formatVersion {
		return nil, ErrMalformed
	}
	id := suite.ID(r.Bytes8())
	ed := r.Bytes16()
	pq := r.Bytes16()
	if r.Err() != nil || !r.Empty() {
		return nil, ErrMalformed
	}
	if err := policy.Check(id); err != nil {
		return nil, err
	}
	s := suite.MustLookup(id)
	pk := &PublicKey{Suite: id}
	if s.ClassicalSig == suite.Ed25519 {
		if len(ed) != ed25519.PublicKeySize {
			return nil, ErrMalformed
		}
		pk.Ed25519 = append(ed25519.PublicKey(nil), ed...)
	} else if len(ed) != 0 {
		return nil, ErrMalformed
	}
	if s.PQSig != "" {
		impl, ok := pqImpls[s.PQSig]
		if !ok {
			return nil, ErrUnsupportedSuite
		}
		if len(pq) != impl.pkSize {
			return nil, ErrMalformed
		}
		p, err := impl.parsePub(pq)
		if err != nil {
			return nil, ErrMalformed
		}
		pk.pq = p
	} else if len(pq) != 0 {
		return nil, ErrMalformed
	}
	return pk, nil
}

// Bytes encodes the private key seeds: version || suite || ed seed || pq seed.
// Treat as secret key material.
func (sk *PrivateKey) Bytes() []byte {
	var b wire.Builder
	b.U8(formatVersion)
	b.Bytes8([]byte(sk.Suite))
	b.Bytes16(sk.edSeed)
	b.Bytes16(sk.pqSeed)
	return b.B
}

// ParsePrivateKey decodes a private key produced by PrivateKey.Bytes.
func ParsePrivateKey(data []byte) (*PrivateKey, error) {
	r := wire.Reader{B: data}
	if r.U8() != formatVersion {
		return nil, ErrMalformed
	}
	id := suite.ID(r.Bytes8())
	ed := r.Bytes16()
	pq := r.Bytes16()
	if r.Err() != nil || !r.Empty() {
		return nil, ErrMalformed
	}
	return fromSeeds(id, ed, pq)
}

// ---- Sizes ---------------------------------------------------------------------

// Sizes reports raw component sizes for a suite. Signature and PublicKey
// also include the encoded (wire) size with headers.
type Sizes struct {
	PublicKey          int `json:"public_key"`
	PrivateKeyExpanded int `json:"private_key_expanded"`
	PrivateKeySeed     int `json:"private_key_seed"`
	Signature          int `json:"signature"`
	EncodedPublicKey   int `json:"encoded_public_key"`
	EncodedSignature   int `json:"encoded_signature"`
}

// SizesFor returns sizes for suite id.
func SizesFor(id suite.ID) (Sizes, error) {
	s, err := suite.Lookup(id)
	if err != nil {
		return Sizes{}, err
	}
	var z Sizes
	header := 1 + 1 + len(id) + 2 + 2
	if s.ClassicalSig == suite.Ed25519 {
		z.PublicKey += ed25519.PublicKeySize
		z.PrivateKeyExpanded += ed25519.PrivateKeySize
		z.PrivateKeySeed += seedSize
		z.Signature += ed25519.SignatureSize
	}
	if s.PQSig != "" {
		impl, ok := pqImpls[s.PQSig]
		if !ok {
			return Sizes{}, ErrUnsupportedSuite
		}
		z.PublicKey += impl.pkSize
		z.PrivateKeyExpanded += impl.skSize
		z.PrivateKeySeed += seedSize
		z.Signature += impl.sigSize
	}
	z.EncodedPublicKey = z.PublicKey + header
	z.EncodedSignature = z.Signature + header
	return z, nil
}
