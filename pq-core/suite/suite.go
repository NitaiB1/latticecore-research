// Package suite is the LatticeCore algorithm-suite registry and policy.
//
// Applications never name algorithms directly. They name a suite ID
// ("LC-H1", "LC-P1", "LC-D1", "LC-C0"), and every other package resolves the concrete
// primitives from this registry. Changing algorithms is then a policy change,
// not a code change (crypto-agility).
package suite

import (
	"errors"
	"fmt"
	"sort"
)

// ID identifies an algorithm suite. It is carried on the wire in key,
// ciphertext, signature, envelope and webhook encodings.
type ID string

const (
	// H1 is the default hybrid suite: X-Wing key establishment
	// (draft-connolly-cfrg-xwing-kem: ML-KEM-768 + X25519) and
	// Ed25519 + ML-DSA-65 composite signatures.
	H1 ID = "LC-H1"
	// P1 is the CNSA 2.0 profile: ML-KEM-1024, ML-DSA-87, AES-256,
	// SHA-384/SHA-512 and HKDF-SHA-384 (no SHA-3 or SHA-256 inside the suite).
	P1 ID = "LC-P1"
	// D1 is LC-H1 for every per-message operation, plus an independent,
	// non-lattice SLH-DSA-SHAKE-128s (FIPS 205) signature on Merkle batch
	// roots ("dual anchoring", package batchsig). It hedges against future
	// structured-lattice cryptanalysis for long-retention records.
	D1 ID = "LC-D1"
	// C0 is classical only (X25519 / Ed25519). It exists for interop with
	// legacy counterparties and is rejected by the default policy.
	C0 ID = "LC-C0"
)

// Primitive names used in the registry.
const (
	X25519     = "X25519"
	MLKEM768   = "ML-KEM-768"
	MLKEM1024  = "ML-KEM-1024"
	Ed25519    = "Ed25519"
	MLDSA65    = "ML-DSA-65"
	MLDSA87    = "ML-DSA-87"
	XWing      = "X-Wing"
	AES256GCM  = "AES-256-GCM"
	SHA3_256   = "SHA3-256"
	SHA384     = "SHA-384"
	SHA512     = "SHA-512"
	HKDFSHA256 = "HKDF-SHA-256"
	HKDFSHA384 = "HKDF-SHA-384"

	// Hash-based anchor signatures (FIPS 205).
	SLHDSASHAKE128s = "SLH-DSA-SHAKE-128s"
	SLHDSASHAKE192s = "SLH-DSA-SHAKE-192s"
	SLHDSASHAKE256s = "SLH-DSA-SHAKE-256s"
)

// Suite describes the primitives that make up one suite.
type Suite struct {
	ID          ID
	Description string

	// KEMConstruction names a standard combined KEM when the suite uses one
	// exactly (e.g. "X-Wing"); empty for LatticeCore-specific constructions.
	KEMConstruction string

	// Key establishment components. Empty string means "not used".
	ClassicalKEM string // X25519 or ""
	PQKEM        string // ML-KEM-768, ML-KEM-1024 or ""

	// Signature components. Empty string means "not used".
	ClassicalSig string // Ed25519 or ""
	PQSig        string // ML-DSA-65, ML-DSA-87 or ""

	AEAD string
	Hash string
	KDF  string

	// Base names the suite whose keys and per-message operations this suite
	// reuses (LC-D1 -> LC-H1). Empty means the suite stands alone.
	Base ID
	// Anchor names the independent, non-lattice signature used on batch
	// roots (package batchsig), or "" if none.
	Anchor string
	// CNSA2 marks suites whose algorithms are all in NSA's CNSA 2.0 list.
	CNSA2 bool

	// NISTLevel is the claimed post-quantum security category (0 = none).
	NISTLevel int
	// Legacy marks suites without post-quantum protection.
	Legacy bool
}

// IsHybrid reports whether the suite combines a classical and a PQ component
// for both key establishment and signatures.
func (s Suite) IsHybrid() bool {
	return s.ClassicalKEM != "" && s.PQKEM != "" && s.ClassicalSig != "" && s.PQSig != ""
}

// KEMName is a human-readable name for the suite's key establishment.
func (s Suite) KEMName() string {
	if s.KEMConstruction != "" {
		return s.KEMConstruction + " (" + joinNames(s.ClassicalKEM, s.PQKEM) + ")"
	}
	return joinNames(s.ClassicalKEM, s.PQKEM)
}

// SigName is a human-readable name for the suite's signature scheme.
func (s Suite) SigName() string { return joinNames(s.ClassicalSig, s.PQSig) }

func joinNames(a, b string) string {
	switch {
	case a != "" && b != "":
		return a + "+" + b
	case a != "":
		return a
	default:
		return b
	}
}

var registry = map[ID]Suite{
	H1: {
		ID:              H1,
		Description:     "Hybrid default: KEM = X-Wing (X25519+ML-KEM-768), SIG = Ed25519+ML-DSA-65",
		KEMConstruction: XWing,
		ClassicalKEM:    X25519,
		PQKEM:           MLKEM768,
		ClassicalSig:    Ed25519,
		PQSig:           MLDSA65,
		AEAD:            AES256GCM,
		Hash:            SHA3_256,
		KDF:             HKDFSHA256,
		NISTLevel:       3,
	},
	P1: {
		ID:          P1,
		Description: "CNSA 2.0 profile: ML-KEM-1024, ML-DSA-87, AES-256-GCM, SHA-384/512, HKDF-SHA-384",
		PQKEM:       MLKEM1024,
		PQSig:       MLDSA87,
		AEAD:        AES256GCM,
		Hash:        SHA512,
		KDF:         HKDFSHA384,
		NISTLevel:   5,
		CNSA2:       true,
	},
	D1: {
		ID:              D1,
		Description:     "LC-H1 per message + SLH-DSA-SHAKE-128s anchor on batch roots (algorithm diversity)",
		KEMConstruction: XWing,
		ClassicalKEM:    X25519,
		PQKEM:           MLKEM768,
		ClassicalSig:    Ed25519,
		PQSig:           MLDSA65,
		AEAD:            AES256GCM,
		Hash:            SHA3_256,
		KDF:             HKDFSHA256,
		NISTLevel:       3,
		Base:            H1,
		Anchor:          SLHDSASHAKE128s,
	},
	C0: {
		ID:           C0,
		Description:  "Classical legacy interop: X25519, Ed25519 (no PQ protection)",
		ClassicalKEM: X25519,
		ClassicalSig: Ed25519,
		AEAD:         AES256GCM,
		Hash:         SHA3_256,
		KDF:          HKDFSHA256,
		NISTLevel:    0,
		Legacy:       true,
	},
}

// Errors returned by Lookup and Policy.Check.
var (
	ErrUnknownSuite    = errors.New("suite: unknown suite")
	ErrSuiteNotAllowed = errors.New("suite: suite not allowed by policy")
	ErrLegacySuite     = errors.New("suite: legacy (non-PQ) suite rejected by policy")
)

// Lookup returns the registered suite for id.
func Lookup(id ID) (Suite, error) {
	s, ok := registry[id]
	if !ok {
		return Suite{}, fmt.Errorf("%w: %q", ErrUnknownSuite, id)
	}
	return s, nil
}

// MustLookup is Lookup that panics on unknown IDs. Use only with constants.
func MustLookup(id ID) Suite {
	s, err := Lookup(id)
	if err != nil {
		panic(err)
	}
	return s
}

// All returns every registered suite, sorted by ID.
func All() []Suite {
	out := make([]Suite, 0, len(registry))
	for _, s := range registry {
		out = append(out, s)
	}
	sort.Slice(out, func(i, j int) bool { return out[i].ID < out[j].ID })
	return out
}

// Policy decides which suites may be used. It is evaluated on every
// operation that accepts a suite from outside (parsing keys, verifying
// signatures, opening envelopes, verifying webhooks).
type Policy struct {
	// Allowed lists permitted suites. A suite missing from the map is denied.
	Allowed map[ID]bool
	// AllowLegacy must also be true for a Legacy suite to pass, even if it is
	// listed in Allowed. This makes enabling classical-only crypto a
	// deliberate two-step decision.
	AllowLegacy bool
}

// DefaultPolicy permits LC-H1, LC-P1 and LC-D1 and rejects LC-C0.
func DefaultPolicy() Policy {
	return Policy{Allowed: map[ID]bool{H1: true, P1: true, D1: true}}
}

// CNSA2Policy permits only suites made entirely of CNSA 2.0 algorithms
// (currently LC-P1).
func CNSA2Policy() Policy {
	allowed := map[ID]bool{}
	for id, s := range registry {
		if s.CNSA2 {
			allowed[id] = true
		}
	}
	return Policy{Allowed: allowed}
}

// KeySuite returns the suite whose keys serve id for per-message
// operations: Base if set, otherwise id itself.
func KeySuite(id ID) ID {
	if s, ok := registry[id]; ok && s.Base != "" {
		return s.Base
	}
	return id
}

// LegacyInteropPolicy additionally permits LC-C0. Use it only on interfaces
// to counterparties that cannot yet speak a PQ suite, and log its use.
func LegacyInteropPolicy() Policy {
	return Policy{Allowed: map[ID]bool{H1: true, P1: true, D1: true, C0: true}, AllowLegacy: true}
}

// Check returns nil if id is registered and allowed by the policy.
func (p Policy) Check(id ID) error {
	s, err := Lookup(id)
	if err != nil {
		return err
	}
	if !p.Allowed[id] {
		return fmt.Errorf("%w: %q", ErrSuiteNotAllowed, id)
	}
	if s.Legacy && !p.AllowLegacy {
		return fmt.Errorf("%w: %q", ErrLegacySuite, id)
	}
	return nil
}
