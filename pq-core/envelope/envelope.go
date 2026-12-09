// Package envelope implements LatticeCore envelope encryption for data at rest.
//
// Every object gets a fresh 256-bit data-encryption key (DEK). The payload is
// sealed with AES-256-GCM under the DEK, and the DEK is wrapped by a
// key-encryption key (KEK) held by a KEKProvider (software, or an HSM via
// PKCS#11). Symmetric AES-256 is already considered quantum-resistant
// (Grover's algorithm leaves ~128-bit security), so post-quantum protection
// for stored data comes from how KEKs are distributed (hybridkem) rather
// than from the payload cipher.
//
// Blob layout (big-endian):
//
//	"LCE1" | fmt u8 | len8 suite | len8 kekID | kekVersion u32 |
//	len16 wrappedDEK | nonce[12] | ciphertext+tag
//
// The payload AAD binds magic, format, suite and the caller's AAD, but not
// the KEK version, so Rewrap can move a blob to a new KEK version without
// touching the payload.
package envelope

import (
	"crypto/aes"
	"crypto/cipher"
	"crypto/rand"
	"errors"
	"fmt"
	"sync"

	"github.com/NitaiB1/latticecore-research/pq-core/internal/wire"
	"github.com/NitaiB1/latticecore-research/pq-core/suite"
)

const (
	magic         = "LCE1"
	formatVersion = 1
	dekSize       = 32
	nonceSize     = 12
)

var (
	ErrMalformed        = errors.New("envelope: malformed blob")
	ErrDecrypt          = errors.New("envelope: decryption failed")
	ErrUnknownKEK       = errors.New("envelope: blob was sealed under a different KEK")
	ErrUnknownVersion   = errors.New("envelope: unknown KEK version")
	ErrHSMNotConfigured = errors.New("envelope: PKCS#11/HSM provider not configured in this build")
)

// KEKProvider wraps and unwraps DEKs. Implementations: SoftwareKEK (in
// process, for development and tests) and PKCS11KEK (HSM; stub here).
type KEKProvider interface {
	// ID names the key (e.g. "payments-kek"). Stored in the blob header.
	ID() string
	// CurrentVersion is the version new blobs are sealed under.
	CurrentVersion() uint32
	Wrap(version uint32, dek, aad []byte) ([]byte, error)
	Unwrap(version uint32, wrapped, aad []byte) ([]byte, error)
}

// Header is the parsed, non-secret part of a blob.
type Header struct {
	Suite      suite.ID
	KEKID      string
	KEKVersion uint32
	WrappedDEK []byte
	Nonce      []byte
	Ciphertext []byte
}

// ParseHeader decodes a blob without decrypting it.
func ParseHeader(blob []byte) (Header, error) {
	r := wire.Reader{B: blob}
	if string(r.Raw(4)) != magic || r.U8() != formatVersion {
		return Header{}, ErrMalformed
	}
	var h Header
	h.Suite = suite.ID(r.Bytes8())
	h.KEKID = string(r.Bytes8())
	h.KEKVersion = r.U32()
	h.WrappedDEK = r.Bytes16()
	h.Nonce = r.Raw(nonceSize)
	if r.Err() != nil {
		return Header{}, ErrMalformed
	}
	h.Ciphertext = r.B
	if len(h.Ciphertext) < 16 {
		return Header{}, ErrMalformed
	}
	return h, nil
}

func (h Header) encode() []byte {
	var b wire.Builder
	b.Raw([]byte(magic))
	b.U8(formatVersion)
	b.Bytes8([]byte(h.Suite))
	b.Bytes8([]byte(h.KEKID))
	b.U32(h.KEKVersion)
	b.Bytes16(h.WrappedDEK)
	b.Raw(h.Nonce)
	b.Raw(h.Ciphertext)
	return b.B
}

func payloadAAD(id suite.ID, aad []byte) []byte {
	var b wire.Builder
	b.Raw([]byte(magic))
	b.U8(formatVersion)
	b.Bytes8([]byte(id))
	b.Raw(aad)
	return b.B
}

func wrapAAD(id suite.ID, aad []byte) []byte {
	var b wire.Builder
	b.Raw([]byte(magic + "-DEK"))
	b.Bytes8([]byte(id))
	b.Raw(aad)
	return b.B
}

func gcm(key []byte) (cipher.AEAD, error) {
	block, err := aes.NewCipher(key)
	if err != nil {
		return nil, err
	}
	return cipher.NewGCM(block)
}

// Seal encrypts plaintext under a fresh DEK wrapped by kek. aad is
// authenticated but not stored; the same aad must be given to Open.
func Seal(kek KEKProvider, id suite.ID, plaintext, aad []byte) ([]byte, error) {
	s, err := suite.Lookup(id)
	if err != nil {
		return nil, err
	}
	if s.AEAD != suite.AES256GCM {
		return nil, fmt.Errorf("envelope: unsupported AEAD %s", s.AEAD)
	}
	dek := make([]byte, dekSize)
	if _, err := rand.Read(dek); err != nil {
		return nil, err
	}
	defer clear(dek)
	ver := kek.CurrentVersion()
	wrapped, err := kek.Wrap(ver, dek, wrapAAD(id, aad))
	if err != nil {
		return nil, err
	}
	a, err := gcm(dek)
	if err != nil {
		return nil, err
	}
	nonce := make([]byte, nonceSize)
	if _, err := rand.Read(nonce); err != nil {
		return nil, err
	}
	h := Header{
		Suite: id, KEKID: kek.ID(), KEKVersion: ver, WrappedDEK: wrapped, Nonce: nonce,
		Ciphertext: a.Seal(nil, nonce, plaintext, payloadAAD(id, aad)),
	}
	return h.encode(), nil
}

// Open decrypts a blob produced by Seal.
func Open(kek KEKProvider, blob, aad []byte) ([]byte, error) {
	h, err := ParseHeader(blob)
	if err != nil {
		return nil, err
	}
	if h.KEKID != kek.ID() {
		return nil, ErrUnknownKEK
	}
	dek, err := kek.Unwrap(h.KEKVersion, h.WrappedDEK, wrapAAD(h.Suite, aad))
	if err != nil {
		return nil, err
	}
	defer clear(dek)
	a, err := gcm(dek)
	if err != nil {
		return nil, ErrDecrypt
	}
	pt, err := a.Open(nil, h.Nonce, h.Ciphertext, payloadAAD(h.Suite, aad))
	if err != nil {
		return nil, ErrDecrypt
	}
	return pt, nil
}

// Rewrap re-wraps the blob's DEK under the KEK's current version without
// decrypting the payload. Use it after KEK rotation to retire old versions.
func Rewrap(kek KEKProvider, blob, aad []byte) ([]byte, error) {
	h, err := ParseHeader(blob)
	if err != nil {
		return nil, err
	}
	if h.KEKID != kek.ID() {
		return nil, ErrUnknownKEK
	}
	cur := kek.CurrentVersion()
	if h.KEKVersion == cur {
		return blob, nil
	}
	wa := wrapAAD(h.Suite, aad)
	dek, err := kek.Unwrap(h.KEKVersion, h.WrappedDEK, wa)
	if err != nil {
		return nil, err
	}
	defer clear(dek)
	if h.WrappedDEK, err = kek.Wrap(cur, dek, wa); err != nil {
		return nil, err
	}
	h.KEKVersion = cur
	return h.encode(), nil
}

// ---- SoftwareKEK ---------------------------------------------------------------

// SoftwareKEK keeps versioned AES-256 KEKs in memory. For development,
// tests and the demo only: production KEKs belong in an HSM or cloud KMS.
type SoftwareKEK struct {
	mu      sync.RWMutex
	id      string
	keys    map[uint32][]byte
	current uint32
}

// NewSoftwareKEK creates a provider with a random version-1 key.
func NewSoftwareKEK(id string) (*SoftwareKEK, error) {
	k := &SoftwareKEK{id: id, keys: map[uint32][]byte{}}
	if _, err := k.Rotate(); err != nil {
		return nil, err
	}
	return k, nil
}

func (k *SoftwareKEK) ID() string { return k.id }

func (k *SoftwareKEK) CurrentVersion() uint32 {
	k.mu.RLock()
	defer k.mu.RUnlock()
	return k.current
}

// Rotate adds a new random key version and makes it current. Old versions
// stay available for Unwrap until Retire is called.
func (k *SoftwareKEK) Rotate() (uint32, error) {
	key := make([]byte, 32)
	if _, err := rand.Read(key); err != nil {
		return 0, err
	}
	k.mu.Lock()
	defer k.mu.Unlock()
	k.current++
	k.keys[k.current] = key
	return k.current, nil
}

// Retire deletes an old key version. Blobs still wrapped under it become
// unreadable, so Rewrap them first. The current version cannot be retired.
func (k *SoftwareKEK) Retire(version uint32) error {
	k.mu.Lock()
	defer k.mu.Unlock()
	if version == k.current {
		return errors.New("envelope: cannot retire the current KEK version")
	}
	if key, ok := k.keys[version]; ok {
		clear(key)
		delete(k.keys, version)
	}
	return nil
}

func (k *SoftwareKEK) key(version uint32) ([]byte, error) {
	k.mu.RLock()
	defer k.mu.RUnlock()
	key, ok := k.keys[version]
	if !ok {
		return nil, ErrUnknownVersion
	}
	return key, nil
}

func (k *SoftwareKEK) Wrap(version uint32, dek, aad []byte) ([]byte, error) {
	key, err := k.key(version)
	if err != nil {
		return nil, err
	}
	a, err := gcm(key)
	if err != nil {
		return nil, err
	}
	nonce := make([]byte, nonceSize)
	if _, err := rand.Read(nonce); err != nil {
		return nil, err
	}
	return a.Seal(nonce, nonce, dek, aad), nil
}

func (k *SoftwareKEK) Unwrap(version uint32, wrapped, aad []byte) ([]byte, error) {
	key, err := k.key(version)
	if err != nil {
		return nil, err
	}
	if len(wrapped) < nonceSize+16 {
		return nil, ErrMalformed
	}
	a, err := gcm(key)
	if err != nil {
		return nil, err
	}
	dek, err := a.Open(nil, wrapped[:nonceSize], wrapped[nonceSize:], aad)
	if err != nil {
		return nil, ErrDecrypt
	}
	return dek, nil
}

// ---- PKCS11KEK (stub) ----------------------------------------------------------

// PKCS11KEK describes a KEK held in an HSM reached over PKCS#11
// (e.g. Thales Luna, Entrust nShield, AWS CloudHSM). This build does not
// link a PKCS#11 library; every operation returns ErrHSMNotConfigured.
// A real implementation would call C_WrapKey / C_UnwrapKey with
// CKM_AES_KEY_WRAP_KWP (or AES-GCM) so the KEK never leaves the HSM.
type PKCS11KEK struct {
	Module  string // path to the vendor PKCS#11 module (.so / .dylib / .dll)
	Slot    uint
	Label   string // object label of the KEK in the token
	Version uint32
}

func (p *PKCS11KEK) ID() string             { return "pkcs11:" + p.Label }
func (p *PKCS11KEK) CurrentVersion() uint32 { return p.Version }
func (p *PKCS11KEK) Wrap(uint32, []byte, []byte) ([]byte, error) {
	return nil, ErrHSMNotConfigured
}
func (p *PKCS11KEK) Unwrap(uint32, []byte, []byte) ([]byte, error) {
	return nil, ErrHSMNotConfigured
}

// Overhead returns the number of bytes a blob adds on top of the plaintext
// for the given suite and SoftwareKEK id.
func Overhead(id suite.ID, kekID string) int {
	wrapped := nonceSize + dekSize + 16
	return 4 + 1 + 1 + len(id) + 1 + len(kekID) + 4 + 2 + wrapped + nonceSize + 16
}
