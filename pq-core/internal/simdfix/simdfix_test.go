package simdfix

import "testing"

func TestClearIsSafe(t *testing.T) {
	for i := 0; i < 1000; i++ {
		Clear()
	}
}
