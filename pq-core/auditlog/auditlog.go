// Package auditlog is an append-only, hash-chained, signed audit log.
//
// Each entry commits to the previous entry's hash, and each entry hash is
// signed with a composite (Ed25519 + ML-DSA-65 for LC-H1) signature. Any
// edit, deletion, insertion or reordering breaks the chain and Verify
// reports the first bad index. Signatures stay meaningful after a quantum
// computer exists, which matters for records banks must keep for years.
//
// Entry hash (H = SHA3-256, or SHA-384 when the log key is LC-P1, the CNSA 2.0
// profile):
//
//	H("LCAUDIT1" || seq u64 || time i64 || len16 actor || len16 action ||
//	  len32 data || prevHash)
//
// data is the entry's JSON in the canonical form Append stores: json.Compact
// of the bytes given to Append, with U+2028/U+2029 escaped. WriteJSONL writes
// exactly these bytes.
//
// Checkpoints (optional): Checkpoint signs a Merkle batch root over the entry
// hashes appended since the previous checkpoint, using package batchsig. With
// an LC-D1 signer each checkpoint is dual-anchored (Ed25519 + ML-DSA-65 AND
// SLH-DSA), so the log stays verifiable even if structured lattices are later
// broken; per-entry signatures can then be treated as short-term evidence and
// checkpoints as the long-term (archival) anchor.
package auditlog

import (
	"bufio"
	"bytes"
	"crypto/sha3"
	"crypto/sha512"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"sync"
	"time"

	"github.com/NitaiB1/latticecore-research/pq-core/batchsig"
	"github.com/NitaiB1/latticecore-research/pq-core/compositesig"
	"github.com/NitaiB1/latticecore-research/pq-core/internal/wire"
	"github.com/NitaiB1/latticecore-research/pq-core/suite"
)

const sigContext = "auditlog"

// Entry is one log record.
type Entry struct {
	Seq      uint64          `json:"seq"`
	Time     int64           `json:"time_unix_nano"`
	Actor    string          `json:"actor"`
	Action   string          `json:"action"`
	Data     json.RawMessage `json:"data,omitempty"`
	PrevHash []byte          `json:"prev_hash"`
	Hash     []byte          `json:"hash"`
	Sig      []byte          `json:"sig"`
}

// ChainError reports where verification failed.
type ChainError struct {
	Index  int
	Reason string
}

func (e *ChainError) Error() string {
	return fmt.Sprintf("auditlog: chain broken at entry %d: %s", e.Index, e.Reason)
}

// ErrInvalidData is returned when Append is given non-JSON data.
var ErrInvalidData = errors.New("auditlog: data must be valid JSON")

// hashLen is the entry-hash length for logs keyed with suite id.
func hashLen(id suite.ID) int {
	if id == suite.P1 {
		return sha512.Size384
	}
	return 32
}

func genesisFor(id suite.ID) []byte { return make([]byte, hashLen(id)) }

func entryHash(id suite.ID, e *Entry) []byte {
	var b wire.Builder
	b.Raw([]byte("LCAUDIT1"))
	b.U64(e.Seq)
	b.U64(uint64(e.Time))
	b.Bytes16([]byte(e.Actor))
	b.Bytes16([]byte(e.Action))
	b.Bytes32(e.Data)
	b.Raw(e.PrevHash)
	if id == suite.P1 {
		h := sha512.Sum384(b.B)
		return h[:]
	}
	h := sha3.Sum256(b.B)
	return h[:]
}

// Log is an in-memory append-only log. Persist it with WriteJSONL.
type Log struct {
	mu          sync.Mutex
	key         *compositesig.PrivateKey
	entries     []Entry
	checkpoints []Checkpoint
	Now         func() time.Time
}

// New creates an empty log signed by key.
func New(key *compositesig.PrivateKey) *Log { return &Log{key: key} }

// canonicalData returns data in the form Append stores and hashes: json.Compact
// (insignificant whitespace removed) with U+2028 and U+2029 written as the
// escapes \u2028 and \u2029. WriteJSONL writes this form byte for byte with
// both the classic and the jsonv2-backed encoding/json (Go 1.27 escapes those
// two characters in a json.RawMessage even with SetEscapeHTML(false)). Data
// that is already compact and free of U+2028/U+2029 is returned unchanged,
// so its entry hash is the same as before this canonical form existed.
func canonicalData(data []byte) (json.RawMessage, error) {
	if !json.Valid(data) {
		return nil, ErrInvalidData
	}
	var buf bytes.Buffer
	if err := json.Compact(&buf, data); err != nil {
		return nil, ErrInvalidData
	}
	b := buf.Bytes()
	// In valid JSON these byte sequences occur only inside strings, where
	// the escape denotes the same character.
	b = bytes.ReplaceAll(b, []byte("\u2028"), []byte(`\u2028`))
	b = bytes.ReplaceAll(b, []byte("\u2029"), []byte(`\u2029`))
	return b, nil
}

// Append adds an entry. data may be nil or a JSON document. data is stored
// and hashed in a canonical form (see canonicalData) so that the entry
// verifies after a WriteJSONL/ReadJSONL round trip; whitespace differences
// in data do not change the entry hash.
func (l *Log) Append(actor, action string, data []byte) (Entry, error) {
	var canon json.RawMessage
	if len(data) > 0 {
		var err error
		if canon, err = canonicalData(data); err != nil {
			return Entry{}, err
		}
	}
	l.mu.Lock()
	defer l.mu.Unlock()
	now := time.Now()
	if l.Now != nil {
		now = l.Now()
	}
	prev := genesisFor(l.key.Suite)
	if n := len(l.entries); n > 0 {
		prev = l.entries[n-1].Hash
	}
	e := Entry{
		Seq:      uint64(len(l.entries)),
		Time:     now.UnixNano(),
		Actor:    actor,
		Action:   action,
		Data:     canon,
		PrevHash: append([]byte(nil), prev...),
	}
	e.Hash = entryHash(l.key.Suite, &e)
	sig, err := compositesig.Sign(l.key, sigContext, e.Hash)
	if err != nil {
		return Entry{}, err
	}
	e.Sig = sig
	l.entries = append(l.entries, e)
	return e, nil
}

// Entries returns a copy of the log.
func (l *Log) Entries() []Entry {
	l.mu.Lock()
	defer l.mu.Unlock()
	return append([]Entry(nil), l.entries...)
}

// Head returns the latest entry hash (the value to anchor externally, e.g.
// publish daily), or the genesis hash for an empty log.
func (l *Log) Head() []byte {
	l.mu.Lock()
	defer l.mu.Unlock()
	if len(l.entries) == 0 {
		return genesisFor(l.key.Suite)
	}
	return append([]byte(nil), l.entries[len(l.entries)-1].Hash...)
}

// Verify checks sequence numbers, hash links, entry hashes and signatures
// over the whole chain. It returns a *ChainError on the first failure.
func Verify(pk *compositesig.PublicKey, entries []Entry) error {
	prev := genesisFor(pk.Suite)
	for i := range entries {
		e := &entries[i]
		if e.Seq != uint64(i) {
			return &ChainError{i, "sequence number out of order"}
		}
		if !bytes.Equal(e.PrevHash, prev) {
			return &ChainError{i, "previous-hash link mismatch"}
		}
		if !bytes.Equal(entryHash(pk.Suite, e), e.Hash) {
			return &ChainError{i, "entry hash mismatch (content modified)"}
		}
		if err := compositesig.Verify(pk, sigContext, e.Hash, e.Sig); err != nil {
			return &ChainError{i, "signature invalid: " + err.Error()}
		}
		prev = e.Hash
	}
	return nil
}

// VerifyHead is Verify plus a check that the chain ends at an externally
// anchored head hash (detects truncation of the tail).
func VerifyHead(pk *compositesig.PublicKey, entries []Entry, head []byte) error {
	if err := Verify(pk, entries); err != nil {
		return err
	}
	last := genesisFor(pk.Suite)
	if len(entries) > 0 {
		last = entries[len(entries)-1].Hash
	}
	if !bytes.Equal(last, head) {
		return &ChainError{len(entries), "chain does not end at the anchored head (truncated?)"}
	}
	return nil
}

// Checkpoint is a signed Merkle root over entries FromSeq..ToSeq (inclusive).
type Checkpoint struct {
	FromSeq uint64 `json:"from_seq"`
	ToSeq   uint64 `json:"to_seq"`
	RootSig []byte `json:"root_sig"` // batchsig.RootSig encoding
}

// ErrNothingToCheckpoint is returned when no entries were appended since the
// previous checkpoint.
var ErrNothingToCheckpoint = errors.New("auditlog: no new entries to checkpoint")

// Checkpoint signs a batch root over the entry hashes appended since the
// previous checkpoint. The batch ID is FromSeq, so a checkpoint cannot be
// moved to another range. Call it periodically (e.g. hourly, or every
// batchsig-optimal number of entries).
func (l *Log) Checkpoint(s *batchsig.Signer) (Checkpoint, error) {
	l.mu.Lock()
	defer l.mu.Unlock()
	from := uint64(0)
	if n := len(l.checkpoints); n > 0 {
		from = l.checkpoints[n-1].ToSeq + 1
	}
	if from >= uint64(len(l.entries)) {
		return Checkpoint{}, ErrNothingToCheckpoint
	}
	recs := make([][]byte, 0, uint64(len(l.entries))-from)
	for _, e := range l.entries[from:] {
		recs = append(recs, e.Hash)
	}
	rs, _, err := s.SignBatch(from, recs)
	if err != nil {
		return Checkpoint{}, err
	}
	cp := Checkpoint{FromSeq: from, ToSeq: uint64(len(l.entries)) - 1, RootSig: rs.Bytes()}
	l.checkpoints = append(l.checkpoints, cp)
	return cp, nil
}

// Checkpoints returns a copy of the checkpoints.
func (l *Log) Checkpoints() []Checkpoint {
	l.mu.Lock()
	defer l.mu.Unlock()
	return append([]Checkpoint(nil), l.checkpoints...)
}

// VerifyCheckpoints checks that checkpoints cover entries contiguously from
// seq 0, and that each signed root (including any anchor signature) matches
// the entry hashes it covers. It does not re-verify per-entry signatures;
// combine with Verify for that. Entries after the last checkpoint are
// reported as uncovered via the returned count.
func VerifyCheckpoints(v *batchsig.Verifier, entries []Entry, cps []Checkpoint) (uncovered int, err error) {
	next := uint64(0)
	for i, cp := range cps {
		if cp.FromSeq != next || cp.ToSeq < cp.FromSeq || cp.ToSeq >= uint64(len(entries)) {
			return 0, &ChainError{int(cp.FromSeq), fmt.Sprintf("checkpoint %d does not continue the covered range", i)}
		}
		rs, err := batchsig.ParseRootSig(cp.RootSig)
		if err != nil {
			return 0, &ChainError{int(cp.FromSeq), "checkpoint " + fmt.Sprint(i) + ": " + err.Error()}
		}
		if rs.BatchID != cp.FromSeq || rs.N != cp.ToSeq-cp.FromSeq+1 {
			return 0, &ChainError{int(cp.FromSeq), fmt.Sprintf("checkpoint %d range does not match its signed root", i)}
		}
		recs := make([][]byte, 0, rs.N)
		for _, e := range entries[cp.FromSeq : cp.ToSeq+1] {
			recs = append(recs, e.Hash)
		}
		if err := v.VerifyBatch(recs, rs); err != nil {
			return 0, &ChainError{int(cp.FromSeq), fmt.Sprintf("checkpoint %d: %v", i, err)}
		}
		next = cp.ToSeq + 1
	}
	return len(entries) - int(next), nil
}

// WriteJSONL writes entries as JSON lines. HTML escaping is off, so Data in
// the form Append stores is written byte for byte and the entry hashes still
// match after ReadJSONL.
func WriteJSONL(w io.Writer, entries []Entry) error {
	enc := json.NewEncoder(w)
	enc.SetEscapeHTML(false)
	for i := range entries {
		if err := enc.Encode(&entries[i]); err != nil {
			return err
		}
	}
	return nil
}

// ReadJSONL reads entries written by WriteJSONL.
func ReadJSONL(r io.Reader) ([]Entry, error) {
	var out []Entry
	sc := bufio.NewScanner(r)
	sc.Buffer(make([]byte, 0, 64*1024), 16<<20)
	for sc.Scan() {
		line := bytes.TrimSpace(sc.Bytes())
		if len(line) == 0 {
			continue
		}
		var e Entry
		if err := json.Unmarshal(line, &e); err != nil {
			return nil, err
		}
		out = append(out, e)
	}
	return out, sc.Err()
}
