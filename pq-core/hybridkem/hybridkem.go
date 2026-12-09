// Package hybridkem implements LatticeCore key encapsulation.
//
// LC-H1 is exactly X-Wing (draft-connolly-cfrg-xwing-kem-11; checked against its test vectors):
// ML-KEM-768 + X25519 with
//
//	ss = SHA3-256(ss_mlkem || ss_x25519 || ct_x25519 || pk_x25519 || XWingLabel)
//
// where XWingLabel is the 6-byte constant `\.//^\` (0x5c 0x2e 0x2f 0x2f 0x5e 0x5c).
// The ML-KEM ciphertext is deliberately not hashed (ML-KEM is
// ciphertext-binding on its own). Encodings follow the draft:
//
//	public key  = pk_mlkem (1184) || pk_x25519 (32)   = 1216 bytes
//	private key = 32-byte seed, expanded with SHAKE256 to
//	              ML-KEM seed d||z (64) || X25519 scalar (32)
//	ciphertext  = ct_mlkem (1088) || ct_x25519 (32)   = 1120 bytes
//
// Interoperability with CIRCL's kem/xwing (which passes the draft's test
// vectors) is checked in the tests.
//
// LC-P1 uses ML-KEM-1024 alone and LC-C0 uses X25519 alone; both are
// LatticeCore-specific constructions with their own labels:
//
//	LC-P1: ss = HKDF-SHA-384(ikm = ss_mlkem, salt = "", info = "LatticeCore-P1-KEM-v2", L = 32)  (CNSA 2.0 profile)
//	LC-C0: ss = SHA3-256("LatticeCore-C0-KEM" || ss_x25519 || ct_x25519 || pk_x25519)
package hybridkem

import (
	"crypto/ecdh"
	"crypto/hkdf"
	"crypto/mlkem"
	"crypto/rand"
	"crypto/sha256"
	"crypto/sha3"
	"crypto/sha512"
	"errors"
	"fmt"

	"github.com/NitaiB1/latticecore-research/pq-core/internal/wire"
	"github.com/NitaiB1/latticecore-research/pq-core/suite"
)

const (
	x25519Size   = 32
	mlkemSeedLen = 64
	// XWingSeedSize is the size of an X-Wing private key (seed).
	XWingSeedSize = 32
	// SharedSecretSize is the size of every combined shared secret.
	SharedSecretSize = 32
	keyFormatVersion = 2
)

// XWingLabel is the X-Wing domain-separation constant `\.//^\`.
var XWingLabel = []byte{0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c}

var (
	ErrUnsupportedSuite = errors.New("hybridkem: suite has no KEM support here")
	ErrMalformed        = errors.New("hybridkem: malformed key or ciphertext")
)

// Sizes reports raw (draft / component) encoding sizes for a suite,
// excluding the small self-describing header that Bytes() adds.
type Sizes struct {
	PublicKey    int `json:"public_key"`
	PrivateKey   int `json:"private_key"`
	Ciphertext   int `json:"ciphertext"`
	SharedSecret int `json:"shared_secret"`
}

// SizesFor returns raw sizes for id.
func SizesFor(id suite.ID) (Sizes, error) {
	switch id {
	case suite.H1:
		return Sizes{PublicKey: mlkem.EncapsulationKeySize768 + x25519Size, PrivateKey: XWingSeedSize,
			Ciphertext: mlkem.CiphertextSize768 + x25519Size, SharedSecret: SharedSecretSize}, nil
	case suite.P1:
		return Sizes{PublicKey: mlkem.EncapsulationKeySize1024, PrivateKey: mlkemSeedLen,
			Ciphertext: mlkem.CiphertextSize1024, SharedSecret: SharedSecretSize}, nil
	case suite.C0:
		return Sizes{PublicKey: x25519Size, PrivateKey: x25519Size, Ciphertext: x25519Size,
			SharedSecret: SharedSecretSize}, nil
	}
	if _, err := suite.Lookup(id); err != nil {
		return Sizes{}, err
	}
	return Sizes{}, ErrUnsupportedSuite
}

// PublicKey is an encapsulation key.
type PublicKey struct {
	Suite  suite.ID
	X25519 []byte // nil if the suite has no classical component
	MLKEM  []byte // nil if the suite has no PQ component

	x    *ecdh.PublicKey
	e768 *mlkem.EncapsulationKey768
	e1k  *mlkem.EncapsulationKey1024
}

// PrivateKey is a decapsulation key.
type PrivateKey struct {
	Suite suite.ID
	raw   []byte // H1: 32-byte X-Wing seed; P1: 64-byte ML-KEM seed; C0: X25519 scalar
	x     *ecdh.PrivateKey
	d768  *mlkem.DecapsulationKey768
	d1k   *mlkem.DecapsulationKey1024
	pub   *PublicKey
}

// Public returns the matching public key.
func (sk *PrivateKey) Public() *PublicKey { return sk.pub }

// KeyGen creates a fresh key pair for suite id.
func KeyGen(id suite.ID) (*PublicKey, *PrivateKey, error) {
	z, err := SizesFor(id)
	if err != nil {
		return nil, nil, err
	}
	seed := make([]byte, z.PrivateKey)
	if _, err := rand.Read(seed); err != nil {
		return nil, nil, err
	}
	sk, err := newPrivateKey(id, seed)
	if err != nil {
		return nil, nil, err
	}
	return sk.pub, sk, nil
}

// NewXWingKeyFromSeed derives an LC-H1 (X-Wing) key pair from a 32-byte seed,
// exactly as the draft's DeriveKeyPair.
func NewXWingKeyFromSeed(seed []byte) (*PrivateKey, error) {
	return newPrivateKey(suite.H1, seed)
}

func newPrivateKey(id suite.ID, raw []byte) (*PrivateKey, error) {
	z, err := SizesFor(id)
	if err != nil {
		return nil, err
	}
	if len(raw) != z.PrivateKey {
		return nil, ErrMalformed
	}
	sk := &PrivateKey{Suite: id, raw: append([]byte(nil), raw...)}
	pk := &PublicKey{Suite: id}
	switch id {
	case suite.H1:
		expanded := sha3.SumSHAKE256(raw, mlkemSeedLen+x25519Size)
		if sk.d768, err = mlkem.NewDecapsulationKey768(expanded[:mlkemSeedLen]); err != nil {
			return nil, err
		}
		if sk.x, err = ecdh.X25519().NewPrivateKey(expanded[mlkemSeedLen:]); err != nil {
			return nil, err
		}
		clear(expanded)
	case suite.P1:
		if sk.d1k, err = mlkem.NewDecapsulationKey1024(raw); err != nil {
			return nil, ErrMalformed
		}
	case suite.C0:
		if sk.x, err = ecdh.X25519().NewPrivateKey(raw); err != nil {
			return nil, ErrMalformed
		}
	}
	if sk.x != nil {
		pk.x = sk.x.PublicKey()
		pk.X25519 = pk.x.Bytes()
	}
	if sk.d768 != nil {
		pk.e768 = sk.d768.EncapsulationKey()
		pk.MLKEM = pk.e768.Bytes()
	}
	if sk.d1k != nil {
		pk.e1k = sk.d1k.EncapsulationKey()
		pk.MLKEM = pk.e1k.Bytes()
	}
	sk.pub = pk
	return sk, nil
}

// x25519Shared returns the RFC 7748 X25519 output. Go's crypto/ecdh refuses
// low-order peer points (whose RFC 7748 output is all zeros); for X-Wing we
// return the all-zero value instead, matching the draft and CIRCL, so that
// security in that case rests on ML-KEM as the draft intends.
func x25519Shared(priv *ecdh.PrivateKey, peer []byte, allowLowOrder bool) ([]byte, error) {
	p, err := ecdh.X25519().NewPublicKey(peer)
	if err != nil {
		return nil, ErrMalformed
	}
	ss, err := priv.ECDH(p)
	if err != nil {
		if allowLowOrder {
			return make([]byte, x25519Size), nil
		}
		return nil, ErrMalformed
	}
	return ss, nil
}

// Encaps produces a shared secret and a ciphertext for pk.
func Encaps(pk *PublicKey) (ss, ct []byte, err error) {
	var ssM, ctM, ssX, ctX []byte
	switch {
	case pk.e768 != nil:
		ssM, ctM = pk.e768.Encapsulate()
	case pk.e1k != nil:
		ssM, ctM = pk.e1k.Encapsulate()
	}
	if pk.x != nil {
		eph, err := ecdh.X25519().GenerateKey(rand.Reader)
		if err != nil {
			return nil, nil, err
		}
		if ssX, err = x25519Shared(eph, pk.X25519, pk.Suite == suite.H1); err != nil {
			return nil, nil, err
		}
		ctX = eph.PublicKey().Bytes()
	}
	ct = make([]byte, 0, len(ctM)+len(ctX))
	ct = append(append(ct, ctM...), ctX...)
	return combine(pk.Suite, ssM, ssX, ctX, pk.X25519), ct, nil
}

// Decaps recovers the shared secret from ct. ML-KEM uses implicit
// rejection, so a tampered ciphertext yields a different, random-looking
// secret rather than an error; callers detect this when the derived key
// fails to authenticate data.
func Decaps(sk *PrivateKey, ct []byte) ([]byte, error) {
	z, err := SizesFor(sk.Suite)
	if err != nil {
		return nil, err
	}
	if len(ct) != z.Ciphertext {
		return nil, ErrMalformed
	}
	var ssM, ssX, ctX []byte
	off := 0
	switch {
	case sk.d768 != nil:
		ssM, err = sk.d768.Decapsulate(ct[:mlkem.CiphertextSize768])
		off = mlkem.CiphertextSize768
	case sk.d1k != nil:
		ssM, err = sk.d1k.Decapsulate(ct[:mlkem.CiphertextSize1024])
		off = mlkem.CiphertextSize1024
	}
	if err != nil {
		return nil, ErrMalformed
	}
	if sk.x != nil {
		ctX = ct[off : off+x25519Size]
		if ssX, err = x25519Shared(sk.x, ctX, sk.Suite == suite.H1); err != nil {
			return nil, err
		}
	}
	return combine(sk.Suite, ssM, ssX, ctX, sk.pub.X25519), nil
}

func combine(id suite.ID, ssM, ssX, ctX, pkX []byte) []byte {
	if id == suite.P1 {
		// CNSA 2.0 profile: no SHA-3 inside the suite. The ML-KEM-1024 shared
		// secret is passed through HKDF-SHA-384 with a LatticeCore label.
		ss, err := hkdf.Key(sha512.New384, ssM, nil, "LatticeCore-P1-KEM-v2", SharedSecretSize)
		if err != nil {
			panic(err) // unreachable: fixed, valid lengths
		}
		return ss
	}
	h := sha3.New256()
	switch id {
	case suite.H1: // X-Wing
		h.Write(ssM)
		h.Write(ssX)
		h.Write(ctX)
		h.Write(pkX)
		h.Write(XWingLabel)
	case suite.C0:
		h.Write([]byte("LatticeCore-C0-KEM"))
		h.Write(ssX)
		h.Write(ctX)
		h.Write(pkX)
	}
	return h.Sum(nil)
}

// RawBytes returns the bare key encoding. For LC-H1 this is exactly the
// X-Wing public key (pk_mlkem || pk_x25519, 1216 bytes).
func (pk *PublicKey) RawBytes() []byte {
	out := make([]byte, 0, len(pk.MLKEM)+len(pk.X25519))
	return append(append(out, pk.MLKEM...), pk.X25519...)
}

// Bytes encodes the public key with a self-describing header:
// version || len8 suite || len16 RawBytes().
func (pk *PublicKey) Bytes() []byte {
	var b wire.Builder
	b.U8(keyFormatVersion)
	b.Bytes8([]byte(pk.Suite))
	b.Bytes16(pk.RawBytes())
	return b.B
}

// ParseRawPublicKey decodes a bare key encoding for suite id (for LC-H1, an
// X-Wing public key). No policy check is applied; callers choose the suite.
func ParseRawPublicKey(id suite.ID, raw []byte) (*PublicKey, error) {
	z, err := SizesFor(id)
	if err != nil {
		return nil, err
	}
	if len(raw) != z.PublicKey {
		return nil, ErrMalformed
	}
	pk := &PublicKey{Suite: id}
	var m, x []byte
	switch id {
	case suite.H1:
		m, x = raw[:mlkem.EncapsulationKeySize768], raw[mlkem.EncapsulationKeySize768:]
		pk.e768, err = mlkem.NewEncapsulationKey768(m)
	case suite.P1:
		m = raw
		pk.e1k, err = mlkem.NewEncapsulationKey1024(m)
	case suite.C0:
		x = raw
	}
	if err != nil {
		return nil, ErrMalformed
	}
	if x != nil {
		if pk.x, err = ecdh.X25519().NewPublicKey(x); err != nil {
			return nil, ErrMalformed
		}
		pk.X25519 = append([]byte(nil), x...)
	}
	if m != nil {
		pk.MLKEM = append([]byte(nil), m...)
	}
	return pk, nil
}

// ParsePublicKey decodes a key produced by PublicKey.Bytes and checks its
// suite against policy.
func ParsePublicKey(data []byte, policy suite.Policy) (*PublicKey, error) {
	r := wire.Reader{B: data}
	if r.U8() != keyFormatVersion {
		return nil, ErrMalformed
	}
	id := suite.ID(r.Bytes8())
	raw := r.Bytes16()
	if r.Err() != nil || !r.Empty() {
		return nil, ErrMalformed
	}
	if err := policy.Check(id); err != nil {
		return nil, err
	}
	return ParseRawPublicKey(id, raw)
}

// RawBytes returns the bare private key. For LC-H1 this is the 32-byte
// X-Wing seed. Treat as secret key material.
func (sk *PrivateKey) RawBytes() []byte { return append([]byte(nil), sk.raw...) }

// Bytes encodes the private key: version || len8 suite || len16 RawBytes().
// Treat as secret key material.
func (sk *PrivateKey) Bytes() []byte {
	var b wire.Builder
	b.U8(keyFormatVersion)
	b.Bytes8([]byte(sk.Suite))
	b.Bytes16(sk.raw)
	return b.B
}

// ParsePrivateKey decodes a private key produced by PrivateKey.Bytes.
func ParsePrivateKey(data []byte) (*PrivateKey, error) {
	r := wire.Reader{B: data}
	if r.U8() != keyFormatVersion {
		return nil, ErrMalformed
	}
	id := suite.ID(r.Bytes8())
	raw := r.Bytes16()
	if r.Err() != nil || !r.Empty() {
		return nil, ErrMalformed
	}
	if _, err := suite.Lookup(id); err != nil {
		return nil, err
	}
	sk, err := newPrivateKey(id, raw)
	if err != nil {
		return nil, fmt.Errorf("%w: %v", ErrMalformed, err)
	}
	return sk, nil
}

// DeriveKey expands a KEM shared secret into an n-byte application key with
// HKDF-SHA-256 (the KDF of LC-H1, LC-D1 and LC-C0). info should name the
// purpose, e.g. "LatticeCore session key v1 client->server".
// For LC-P1 use DeriveKeyFor, which uses HKDF-SHA-384 as CNSA 2.0 requires.
func DeriveKey(sharedSecret, salt []byte, info string, n int) ([]byte, error) {
	return hkdf.Key(sha256.New, sharedSecret, salt, info, n)
}

// DeriveKeyFor expands a shared secret with the KDF of suite id:
// HKDF-SHA-384 for LC-P1 (CNSA 2.0), HKDF-SHA-256 otherwise.
func DeriveKeyFor(id suite.ID, sharedSecret, salt []byte, info string, n int) ([]byte, error) {
	s, err := suite.Lookup(id)
	if err != nil {
		return nil, err
	}
	if s.KDF == suite.HKDFSHA384 {
		return hkdf.Key(sha512.New384, sharedSecret, salt, info, n)
	}
	return hkdf.Key(sha256.New, sharedSecret, salt, info, n)
}
