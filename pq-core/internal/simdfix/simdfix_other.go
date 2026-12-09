//go:build !amd64 || purego

package simdfix

// Clear is a no-op on this platform.
func Clear() {}
