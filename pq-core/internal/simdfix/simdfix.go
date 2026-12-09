// Package simdfix works around a performance bug in CIRCL v1.6.5: the AVX2
// assembly in github.com/cloudflare/circl/sign/internal/dilithium (used by
// ML-DSA) returns without VZEROUPPER. The dirty upper YMM state makes later
// SSE code on the same core (including SHA-NI SHA-256) pay an AVX->SSE
// transition penalty on many Intel CPUs. On the benchmark Xeon this made
// SHA-256 Merkle hashing run about 60x slower after an ML-DSA verify.
//
// Clear executes VZEROUPPER on amd64 CPUs with AVX and is a no-op elsewhere.
// compositesig calls it after every ML-DSA operation. It has no effect on
// results, only on speed. Remove once CIRCL adds VZEROUPPER upstream.
package simdfix
