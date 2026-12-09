package wire

import (
	"bytes"
	"errors"
	"testing"
)

func TestRoundTrip(t *testing.T) {
	var b Builder
	b.U8(7)
	b.U16(0xBEEF)
	b.U32(0xDEADBEEF)
	b.U64(1 << 40)
	b.Bytes8([]byte("suite"))
	b.Bytes16(bytes.Repeat([]byte{1}, 300))
	b.Bytes32([]byte("payload"))
	b.Raw([]byte{9, 9})

	r := Reader{B: b.B}
	if r.U8() != 7 || r.U16() != 0xBEEF || r.U32() != 0xDEADBEEF || r.U64() != 1<<40 {
		t.Fatal("integer round trip failed")
	}
	if string(r.Bytes8()) != "suite" || len(r.Bytes16()) != 300 || string(r.Bytes32()) != "payload" {
		t.Fatal("bytes round trip failed")
	}
	if !bytes.Equal(r.Raw(2), []byte{9, 9}) || !r.Empty() || r.Err() != nil {
		t.Fatal("tail / state wrong")
	}
}

func TestTruncation(t *testing.T) {
	var b Builder
	b.Bytes16([]byte("hello world"))
	r := Reader{B: b.B[:5]}
	if r.Bytes16() != nil || !errors.Is(r.Err(), ErrShort) {
		t.Fatal("truncated field not detected")
	}
	// Sticky error: later reads return zero values.
	if r.U32() != 0 || r.Err() == nil {
		t.Fatal("error should be sticky")
	}
	r = Reader{B: []byte{0xff, 0xff, 0xff, 0xff}}
	if r.Bytes32() != nil || r.Err() == nil {
		t.Fatal("oversized length not rejected")
	}
}

func TestBytes8Panics(t *testing.T) {
	defer func() {
		if recover() == nil {
			t.Fatal("expected panic for >255-byte Bytes8 field")
		}
	}()
	var b Builder
	b.Bytes8(make([]byte, 256))
}
