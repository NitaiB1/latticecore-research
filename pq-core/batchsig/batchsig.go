// Package batchsig implements Merkle batch signing with optional dual
// anchoring.
//
// A batch of n records is hashed into a padded binary Merkle tree of depth
// d = ceil(log2 n) (d = 0 for n = 1). Only the root is signed, so the large
// post-quantum signature is paid once per batch. Each record gets an
// inclusion proof of exactly d sibling hashes. Under the paper's padded-tree
// model the per-record cost is S/n + h*d bytes, minimised at the power of
// two in [S/2h, S/h) (S = signature + public-key bytes, h = hash length).
//
// Dual anchoring: for suites with an Anchor (LC-D1), the root is signed by
// the suite's lattice signature (Ed25519 + ML-DSA-65 composite) AND by an
// independent SLH-DSA (FIPS 205) signature (package anchor). A verifier
// requires both. Because per-record cost grows with log2 S, adding the
// anchor raises it only modestly (about 16% for SLH-DSA-SHAKE-128s at
// h = 32 at the optimal batch size).
//
// Encodings (H = SHA-256 for LC-H1/LC-D1/LC-C0, SHA-384 for LC-P1, CNSA 2.0):
//
//	leaf_i = H(0x00 || "LatticeCore-Batch-v1" || u64 i || u32 len || record_i)
//	pad_i  = H(0x02 || "LatticeCore-Batch-v1" || u64 i)          for n <= i < 2^d
//	node   = H(0x01 || left || right)
//	rootMsg = "LatticeCore-BatchRoot-v1" || len8 suite || len8 anchorAlg ||
//	          u64 batchID || u64 n || len8 root
//
// The leaf index is hashed into the leaf (position binding) and the suite,
// anchor algorithm, batch ID and size are in the signed root message, so an
// anchor cannot be stripped (relabelling LC-D1 to LC-H1 changes rootMsg) and
// proofs cannot be replayed across batches or positions.
package batchsig

import (
	"bytes"
	"crypto/sha256"
	"crypto/sha512"
	"errors"
	"fmt"
	"hash"
	"math/bits"
	"slices"

	"github.com/NitaiB1/latticecore-research/pq-core/anchor"
	"github.com/NitaiB1/latticecore-research/pq-core/compositesig"
	"github.com/NitaiB1/latticecore-research/pq-core/internal/wire"
	"github.com/NitaiB1/latticecore-research/pq-core/suite"
)

const (
	leafDomain    = "LatticeCore-Batch-v1"
	rootDomain    = "LatticeCore-BatchRoot-v1"
	sigContext    = "batchroot"
	formatVersion = 1
	// MaxBatch bounds n (and so tree memory) per batch.
	MaxBatch = 1 << 24
)

var (
	ErrEmptyBatch      = errors.New("batchsig: empty batch")
	ErrBatchTooLarge   = errors.New("batchsig: batch too large")
	ErrKeySuite        = errors.New("batchsig: key does not match suite")
	ErrAnchorRequired  = errors.New("batchsig: suite requires an anchor signature")
	ErrAnchorForbidden = errors.New("batchsig: suite has no anchor but one was supplied")
	ErrAnchorMismatch  = errors.New("batchsig: anchor algorithm mismatch")
	ErrBadProof        = errors.New("batchsig: inclusion proof invalid")
	ErrBadRoot         = errors.New("batchsig: recomputed root does not match")
	ErrMalformed       = errors.New("batchsig: malformed encoding")
)

// HashFor returns the tree hash for suite id: SHA-384 for CNSA 2.0 suites,
// SHA-256 otherwise.
func HashFor(id suite.ID) (func() hash.Hash, int, error) {
	s, err := suite.Lookup(id)
	if err != nil {
		return nil, 0, err
	}
	if s.CNSA2 {
		return sha512.New384, sha512.Size384, nil
	}
	return sha256.New, sha256.Size, nil
}

// Depth returns ceil(log2 n) for n >= 1.
func Depth(n uint64) int {
	if n <= 1 {
		return 0
	}
	return bits.Len64(n - 1)
}

func leafHash(newH func() hash.Hash, i uint64, record []byte) []byte {
	var b wire.Builder
	b.U8(0x00)
	b.Raw([]byte(leafDomain))
	b.U64(i)
	b.Bytes32(record)
	h := newH()
	h.Write(b.B)
	return h.Sum(nil)
}

func padHash(newH func() hash.Hash, i uint64) []byte {
	var b wire.Builder
	b.U8(0x02)
	b.Raw([]byte(leafDomain))
	b.U64(i)
	h := newH()
	h.Write(b.B)
	return h.Sum(nil)
}

func nodeHash(newH func() hash.Hash, l, r []byte) []byte {
	h := newH()
	h.Write([]byte{0x01})
	h.Write(l)
	h.Write(r)
	return h.Sum(nil)
}

// tree builds all levels; levels[0] are the 2^d padded leaves, the last level
// holds the root.
func tree(newH func() hash.Hash, records [][]byte) [][][]byte {
	n := uint64(len(records))
	width := uint64(1) << Depth(n)
	level := make([][]byte, width)
	for i := uint64(0); i < width; i++ {
		if i < n {
			level[i] = leafHash(newH, i, records[i])
		} else {
			level[i] = padHash(newH, i)
		}
	}
	levels := [][][]byte{level}
	for len(level) > 1 {
		next := make([][]byte, len(level)/2)
		for i := range next {
			next[i] = nodeHash(newH, level[2*i], level[2*i+1])
		}
		levels = append(levels, next)
		level = next
	}
	return levels
}

// RootSig is the signed batch root.
type RootSig struct {
	Suite      suite.ID
	AnchorAlg  string // "" when the suite has no anchor
	BatchID    uint64
	N          uint64
	Root       []byte
	PrimarySig []byte // compositesig signature
	AnchorSig  []byte // anchor (SLH-DSA) signature, or nil
}

// Proof is a record's inclusion proof.
type Proof struct {
	Index    uint64
	Siblings [][]byte // bottom-up, exactly Depth(N) hashes
}

func rootMessage(id suite.ID, anchorAlg string, batchID, n uint64, root []byte) []byte {
	var b wire.Builder
	b.Raw([]byte(rootDomain))
	b.Bytes8([]byte(id))
	b.Bytes8([]byte(anchorAlg))
	b.U64(batchID)
	b.U64(n)
	b.Bytes8(root)
	return b.B
}

// Signer signs batch roots for one suite.
type Signer struct {
	Suite   suite.ID
	Primary *compositesig.PrivateKey
	Anchor  *anchor.PrivateKey // required iff the suite has an Anchor
}

// NewSigner validates that the keys fit suite id.
func NewSigner(id suite.ID, primary *compositesig.PrivateKey, anc *anchor.PrivateKey) (*Signer, error) {
	s, err := suite.Lookup(id)
	if err != nil {
		return nil, err
	}
	if primary == nil || primary.Suite != suite.KeySuite(id) {
		return nil, fmt.Errorf("%w: primary key must be %s", ErrKeySuite, suite.KeySuite(id))
	}
	switch {
	case s.Anchor != "" && anc == nil:
		return nil, ErrAnchorRequired
	case s.Anchor == "" && anc != nil:
		return nil, ErrAnchorForbidden
	case anc != nil && !slices.Contains(anchor.Algs(), anc.Alg):
		return nil, ErrAnchorMismatch
	}
	return &Signer{Suite: id, Primary: primary, Anchor: anc}, nil
}

// SignBatch builds the tree over records, signs its root, and returns the
// root signature and one inclusion proof per record (in input order).
func (s *Signer) SignBatch(batchID uint64, records [][]byte) (*RootSig, []Proof, error) {
	n := uint64(len(records))
	if n == 0 {
		return nil, nil, ErrEmptyBatch
	}
	if n > MaxBatch {
		return nil, nil, ErrBatchTooLarge
	}
	newH, _, err := HashFor(s.Suite)
	if err != nil {
		return nil, nil, err
	}
	levels := tree(newH, records)
	root := levels[len(levels)-1][0]
	rs := &RootSig{Suite: s.Suite, BatchID: batchID, N: n, Root: root}
	if s.Anchor != nil {
		rs.AnchorAlg = s.Anchor.Alg
	}
	msg := rootMessage(rs.Suite, rs.AnchorAlg, batchID, n, root)
	if rs.PrimarySig, err = compositesig.Sign(s.Primary, sigContext, msg); err != nil {
		return nil, nil, err
	}
	if s.Anchor != nil {
		if rs.AnchorSig, err = anchor.Sign(s.Anchor, sigContext, msg); err != nil {
			return nil, nil, err
		}
	}
	d := Depth(n)
	proofs := make([]Proof, n)
	for i := uint64(0); i < n; i++ {
		sib := make([][]byte, d)
		idx := i
		for lvl := 0; lvl < d; lvl++ {
			sib[lvl] = levels[lvl][idx^1]
			idx >>= 1
		}
		proofs[i] = Proof{Index: i, Siblings: sib}
	}
	return rs, proofs, nil
}

// Verifier checks batch roots and inclusion proofs.
type Verifier struct {
	Primary *compositesig.PublicKey
	Anchor  *anchor.PublicKey // required for suites with an Anchor
	Policy  suite.Policy
}

// VerifyRoot checks the root signature(s) only.
func (v *Verifier) VerifyRoot(rs *RootSig) error {
	if err := v.Policy.Check(rs.Suite); err != nil {
		return err
	}
	s := suite.MustLookup(rs.Suite)
	_, hl, _ := HashFor(rs.Suite)
	if len(rs.Root) != hl || rs.N == 0 || rs.N > MaxBatch {
		return ErrMalformed
	}
	if v.Primary == nil || v.Primary.Suite != suite.KeySuite(rs.Suite) {
		return ErrKeySuite
	}
	if s.Anchor != "" {
		if v.Anchor == nil || len(rs.AnchorSig) == 0 {
			return ErrAnchorRequired
		}
		if rs.AnchorAlg != v.Anchor.Alg {
			return ErrAnchorMismatch
		}
	} else if rs.AnchorAlg != "" || len(rs.AnchorSig) != 0 {
		return ErrAnchorForbidden
	}
	msg := rootMessage(rs.Suite, rs.AnchorAlg, rs.BatchID, rs.N, rs.Root)
	if err := compositesig.Verify(v.Primary, sigContext, msg, rs.PrimarySig); err != nil {
		return err
	}
	if s.Anchor != "" {
		if err := anchor.Verify(v.Anchor, sigContext, msg, rs.AnchorSig); err != nil {
			return err
		}
	}
	return nil
}

// ComputeRoot recomputes a root from a record and its proof.
func ComputeRoot(id suite.ID, n uint64, record []byte, p Proof) ([]byte, error) {
	newH, hl, err := HashFor(id)
	if err != nil {
		return nil, err
	}
	if p.Index >= n || len(p.Siblings) != Depth(n) {
		return nil, ErrBadProof
	}
	cur := leafHash(newH, p.Index, record)
	idx := p.Index
	for _, sib := range p.Siblings {
		if len(sib) != hl {
			return nil, ErrBadProof
		}
		if idx&1 == 0 {
			cur = nodeHash(newH, cur, sib)
		} else {
			cur = nodeHash(newH, sib, cur)
		}
		idx >>= 1
	}
	return cur, nil
}

// BuildProof recomputes the inclusion proof for record i of a batch without
// signing (e.g. an archive regenerating per-record evidence from a retained
// batch). It also returns the root, to compare with a RootSig.
func BuildProof(id suite.ID, records [][]byte, i uint64) (Proof, []byte, error) {
	n := uint64(len(records))
	if n == 0 {
		return Proof{}, nil, ErrEmptyBatch
	}
	if n > MaxBatch {
		return Proof{}, nil, ErrBatchTooLarge
	}
	if i >= n {
		return Proof{}, nil, ErrBadProof
	}
	newH, _, err := HashFor(id)
	if err != nil {
		return Proof{}, nil, err
	}
	levels := tree(newH, records)
	d := Depth(n)
	sib := make([][]byte, d)
	idx := i
	for lvl := 0; lvl < d; lvl++ {
		sib[lvl] = levels[lvl][idx^1]
		idx >>= 1
	}
	return Proof{Index: i, Siblings: sib}, levels[len(levels)-1][0], nil
}

// VerifyRecord checks one record against its proof and the signed root.
func (v *Verifier) VerifyRecord(record []byte, p Proof, rs *RootSig) error {
	if err := v.VerifyRoot(rs); err != nil {
		return err
	}
	root, err := ComputeRoot(rs.Suite, rs.N, record, p)
	if err != nil {
		return err
	}
	if !bytes.Equal(root, rs.Root) {
		return ErrBadProof
	}
	return nil
}

// VerifyBatch checks the signed root against the complete batch.
func (v *Verifier) VerifyBatch(records [][]byte, rs *RootSig) error {
	if err := v.VerifyRoot(rs); err != nil {
		return err
	}
	if uint64(len(records)) != rs.N {
		return ErrBadRoot
	}
	newH, _, _ := HashFor(rs.Suite)
	levels := tree(newH, records)
	if !bytes.Equal(levels[len(levels)-1][0], rs.Root) {
		return ErrBadRoot
	}
	return nil
}

// Bytes encodes the root signature.
func (rs *RootSig) Bytes() []byte {
	var b wire.Builder
	b.U8(formatVersion)
	b.Bytes8([]byte(rs.Suite))
	b.Bytes8([]byte(rs.AnchorAlg))
	b.U64(rs.BatchID)
	b.U64(rs.N)
	b.Bytes8(rs.Root)
	b.Bytes32(rs.PrimarySig)
	b.Bytes32(rs.AnchorSig)
	return b.B
}

// ParseRootSig decodes RootSig.Bytes().
func ParseRootSig(data []byte) (*RootSig, error) {
	r := wire.Reader{B: data}
	ver := r.U8()
	rs := &RootSig{
		Suite:     suite.ID(r.Bytes8()),
		AnchorAlg: string(r.Bytes8()),
		BatchID:   r.U64(),
		N:         r.U64(),
	}
	rs.Root = slices.Clone(r.Bytes8())
	rs.PrimarySig = slices.Clone(r.Bytes32())
	if a := r.Bytes32(); len(a) > 0 {
		rs.AnchorSig = slices.Clone(a)
	}
	if r.Err() != nil || !r.Empty() || ver != formatVersion {
		return nil, ErrMalformed
	}
	return rs, nil
}

// Bytes encodes the proof: u64 index || u8 count || siblings (each len8).
func (p Proof) Bytes() []byte {
	var b wire.Builder
	b.U64(p.Index)
	b.U8(uint8(len(p.Siblings)))
	for _, s := range p.Siblings {
		b.Bytes8(s)
	}
	return b.B
}

// ParseProof decodes Proof.Bytes().
func ParseProof(data []byte) (Proof, error) {
	r := wire.Reader{B: data}
	p := Proof{Index: r.U64()}
	k := int(r.U8())
	for i := 0; i < k; i++ {
		p.Siblings = append(p.Siblings, slices.Clone(r.Bytes8()))
	}
	if r.Err() != nil || !r.Empty() {
		return Proof{}, ErrMalformed
	}
	return p, nil
}
