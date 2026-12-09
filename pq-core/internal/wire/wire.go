// Package wire has small helpers for the length-prefixed binary encodings
// used across LatticeCore. All integers are big-endian.
package wire

import (
	"encoding/binary"
	"errors"
)

// ErrShort is returned when a buffer ends before a field is complete.
var ErrShort = errors.New("wire: truncated input")

// Builder appends fields to a byte slice.
type Builder struct{ B []byte }

func (b *Builder) U8(v uint8)   { b.B = append(b.B, v) }
func (b *Builder) U16(v uint16) { b.B = binary.BigEndian.AppendUint16(b.B, v) }
func (b *Builder) U32(v uint32) { b.B = binary.BigEndian.AppendUint32(b.B, v) }
func (b *Builder) U64(v uint64) { b.B = binary.BigEndian.AppendUint64(b.B, v) }
func (b *Builder) Raw(p []byte) { b.B = append(b.B, p...) }

// Bytes8 writes a uint8 length prefix then p. p must be < 256 bytes.
func (b *Builder) Bytes8(p []byte) {
	if len(p) > 0xff {
		panic("wire: Bytes8 field too long")
	}
	b.U8(uint8(len(p)))
	b.Raw(p)
}

// Bytes16 writes a uint16 length prefix then p.
func (b *Builder) Bytes16(p []byte) {
	if len(p) > 0xffff {
		panic("wire: Bytes16 field too long")
	}
	b.U16(uint16(len(p)))
	b.Raw(p)
}

// Bytes32 writes a uint32 length prefix then p.
func (b *Builder) Bytes32(p []byte) {
	b.U32(uint32(len(p)))
	b.Raw(p)
}

// Reader consumes fields from a byte slice. After the first error every
// further read returns zero values; check Err() once at the end.
type Reader struct {
	B   []byte
	err error
}

func (r *Reader) Err() error { return r.err }

// Empty reports whether all input has been consumed.
func (r *Reader) Empty() bool { return len(r.B) == 0 }

func (r *Reader) take(n int) []byte {
	if r.err != nil {
		return nil
	}
	if n < 0 || len(r.B) < n {
		r.err = ErrShort
		return nil
	}
	out := r.B[:n:n]
	r.B = r.B[n:]
	return out
}

func (r *Reader) U8() uint8 {
	p := r.take(1)
	if p == nil {
		return 0
	}
	return p[0]
}

func (r *Reader) U16() uint16 {
	p := r.take(2)
	if p == nil {
		return 0
	}
	return binary.BigEndian.Uint16(p)
}

func (r *Reader) U32() uint32 {
	p := r.take(4)
	if p == nil {
		return 0
	}
	return binary.BigEndian.Uint32(p)
}

func (r *Reader) U64() uint64 {
	p := r.take(8)
	if p == nil {
		return 0
	}
	return binary.BigEndian.Uint64(p)
}

func (r *Reader) Raw(n int) []byte { return r.take(n) }
func (r *Reader) Bytes8() []byte   { return r.take(int(r.U8())) }
func (r *Reader) Bytes16() []byte  { return r.take(int(r.U16())) }
func (r *Reader) Bytes32() []byte {
	n := r.U32()
	if n > 1<<30 {
		r.err = ErrShort
		return nil
	}
	return r.take(int(n))
}
