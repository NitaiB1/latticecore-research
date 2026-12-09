"""Parameter sizes (bytes) and shared model functions for the paper.

All sizes are taken from the defining standards/specifications:
  * ML-KEM: FIPS 203, Table 3 (encapsulation key, decapsulation key, ciphertext).
  * ML-DSA: FIPS 204, Table 2 (public key, private key, signature).
  * Falcon: Falcon specification v1.2 (padded signature format); FN-DSA (to be
    specified in FIPS 206, not yet published as of December 2026) is expected to
    keep these sizes.
  * Ed25519: RFC 8032; X25519: RFC 7748.
Composite sizes are sums of component encodings and EXCLUDE any length-prefix
framing added by an implementation (the prototype adds a few bytes).

Paths are never hard-coded: every script resolves files relative to its own
location so that it runs unchanged on Linux and macOS.
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
PAPER = HERE.parent
GENERATED = PAPER / "generated"
FIGURES = PAPER / "figures"

H_BYTES = 32  # SHA3-256 / SHA-256 output length used for Merkle nodes


@dataclass(frozen=True)
class Sig:
    name: str
    pk: int
    sk: int | None
    sig: int
    nist_level: str
    note: str = ""


@dataclass(frozen=True)
class Kem:
    name: str
    pk: int
    sk: int
    ct: int
    ss: int = 32


SIGS = [
    Sig("Ed25519", 32, 32, 64, "classical"),
    Sig("ML-DSA-44", 1312, 2560, 2420, "2"),
    Sig("ML-DSA-65", 1952, 4032, 3309, "3"),
    Sig("ML-DSA-87", 2592, 4896, 4627, "5"),
    Sig("Falcon-512", 897, 1281, 666, "1", "FIPS 206 (FN-DSA), not yet published"),
    Sig("Falcon-1024", 1793, 2305, 1280, "5", "FIPS 206 (FN-DSA), not yet published"),
]
SIG = {s.name: s for s in SIGS}

# Composite / suite-level signature sizes (sum of components, no framing).
COMPOSITE_H1 = Sig("Ed25519+ML-DSA-65", 32 + 1952, 32 + 4032, 64 + 3309, "3 (hybrid)")
SUITE_SIGS = {
    "LC-C0": SIG["Ed25519"],
    "LC-H1": COMPOSITE_H1,
    "LC-P1": SIG["ML-DSA-87"],
}

KEMS = [
    Kem("X25519", 32, 32, 32),
    Kem("ML-KEM-512", 800, 1632, 768),
    Kem("ML-KEM-768", 1184, 2400, 1088),
    Kem("ML-KEM-1024", 1568, 3168, 1568),
]
KEM = {k.name: k for k in KEMS}
HYBRID_H1 = Kem("X25519+ML-KEM-768", 32 + 1184, 32 + 2400, 32 + 1088)
SUITE_KEMS = {"LC-C0": KEM["X25519"], "LC-H1": HYBRID_H1, "LC-P1": KEM["ML-KEM-1024"]}


# --------------------------------------------------------------------------
# Batching model (Section 4)
# --------------------------------------------------------------------------

def clog2(n: int) -> int:
    """Exact ceil(log2 n) for integers n >= 1 (no floating point)."""
    if n < 1:
        raise ValueError("n must be >= 1")
    return (n - 1).bit_length()


def cost_ceiling(n: int, S, h) -> Fraction:
    """Per-record cost c(n) = S/n + h*ceil(log2 n), exact rational."""
    return Fraction(S) / n + Fraction(h) * clog2(n)


def cost_smooth(x: float, S: float, h: float) -> float:
    """Continuous relaxation f(x) = S/x + h*log2 x."""
    return S / x + h * math.log2(x)


def x_star(S: float, h: float) -> float:
    """Continuous minimiser of f: S ln 2 / h."""
    return S * math.log(2) / h


def k_star(S, h) -> int:
    """Theorem 1: k* = max(0, ceil(log2(S/h)) - 1), computed exactly.

    ceil(log2(r)) for rational r = S/h > 0 is the least integer m with 2^m >= r.
    """
    r = Fraction(S) / Fraction(h)
    if r <= 1:
        return 0
    m = 0
    while Fraction(2) ** m < r:
        m += 1
    return max(0, m - 1)


def n_opt(S, h) -> int:
    return 2 ** k_star(S, h)


def n_opt_set(S, h) -> set[int]:
    """All minimisers predicted by Theorem 1 (a tie occurs iff S/h = 2^j, j>=1)."""
    k = k_star(S, h)
    out = {2 ** k}
    r = Fraction(S) / Fraction(h)
    if r == Fraction(2) ** (k + 1) and r >= 2:
        out.add(2 ** (k + 1))
    return out


def constrained_opt(S, h, N: int) -> set[int]:
    """Theorem 2: minimisers of c(n) over 1 <= n <= N."""
    if N >= n_opt(S, h):
        # unconstrained optimum feasible; ties may include 2^(k+1) if <= N
        return {n for n in n_opt_set(S, h) if n <= N}
    m = N.bit_length() - 1  # largest power of two <= N is 2^m
    p = 2 ** m
    cp, cN = cost_ceiling(p, S, h), cost_ceiling(N, S, h)
    if p == N or cp < cN:
        return {p}
    if cN < cp:
        return {N}
    return {p, N}


def max_batch_for_delay(lam: float, D: float) -> int:
    """Largest n with mean count-triggered batching delay (n-1)/(2 lam) <= D."""
    return max(1, int(math.floor(1 + 2 * lam * D + 1e-12)))


# --------------------------------------------------------------------------
# Variable-depth (unpadded) Merkle trees (Section 4.2)
# --------------------------------------------------------------------------

def bal_total_depth(n: int) -> int:
    """Total leaf depth of a complete (most balanced) binary tree with n leaves.

    With K = ceil(log2 n): 2^K - n leaves at depth K-1 and 2(n - 2^(K-1)) at
    depth K, total (K+1) n - 2^K.
    """
    K = clog2(n)
    return (K + 1) * n - 2 ** K


def cost_balanced(n: int, S, h) -> Fraction:
    """Average per-record R2 cost in an unpadded complete tree: (S - h 2^K)/n + h(K+1)."""
    return Fraction(S) / n + Fraction(h) * bal_total_depth(n) / n


_CT_CACHE = {1: 0}


def ct_total_depth(n: int) -> int:
    """Total leaf depth of the RFC 6962 (Certificate Transparency) tree with n leaves.

    MTH splits n > 1 leaves at k = largest power of two < n, so
    D(n) = D(k) + D(n - k) + n.
    """
    if n in _CT_CACHE:
        return _CT_CACHE[n]
    stack = [n]
    while stack:
        m = stack[-1]
        if m in _CT_CACHE:
            stack.pop()
            continue
        k = 1 << ((m - 1).bit_length() - 1)
        missing = [x for x in (k, m - k) if x not in _CT_CACHE]
        if missing:
            stack.extend(missing)
            continue
        _CT_CACHE[m] = _CT_CACHE[k] + _CT_CACHE[m - k] + m
        stack.pop()
    return _CT_CACHE[n]


def cost_ct(n: int, S, h) -> Fraction:
    return Fraction(S) / n + Fraction(h) * ct_total_depth(n) / n


def is_pow2_rational(r: Fraction) -> int | None:
    """Return j if r == 2^j for an integer j >= 0, else None."""
    if r <= 0:
        return None
    if r.denominator != 1:
        return None
    v = r.numerator
    return v.bit_length() - 1 if v & (v - 1) == 0 else None


def balanced_opt_set(S, h, N: int | None = None) -> set[int]:
    """Theorem 2: minimisers of cost_balanced over 1..N (N=None: unbounded)."""
    r = Fraction(S) / Fraction(h)
    j = is_pow2_rational(r)
    if j is not None and j >= 1:
        full = set(range(2 ** (j - 1), 2 ** j + 1))
    else:
        full = {n_opt(S, h)}
    if N is None:
        return full
    if N < n_opt(S, h):
        return {N}
    return {n for n in full if n <= N}
