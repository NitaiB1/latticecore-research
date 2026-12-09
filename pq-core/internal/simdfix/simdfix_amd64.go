//go:build amd64 && !purego

package simdfix

import "golang.org/x/sys/cpu"

var hasAVX = cpu.X86.HasAVX

func vzeroupper()

// Clear issues VZEROUPPER if the CPU supports AVX.
func Clear() {
	if hasAVX {
		vzeroupper()
	}
}
