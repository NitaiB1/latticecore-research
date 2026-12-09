"""Numerical verification of the closed-form results of paper 1: every closed-form result
of Sections 3-4 (`sec:model`, `sec:batch`) and Corollary `cor:dual`. Results are named by
their LaTeX labels; the check names (T1, P1, ...) are historical.

Run:  python3 scripts/verify_math.py        (from the paper folder or anywhere)
Exit status 0 iff every check passes. A summary is written to
generated/verify_report.txt.

Checks
  T1   thm:batch (ceiling model): brute-force argmin of c(n)=S/n+h*ceil(log2 n)
       equals the predicted set {2^k*} (plus 2^(k*+1) on ties).
  T1b  Search-range lemma: no minimiser exceeds 2^(k*+1) < 2S/h.
  T1c  thm:batch (i), (ii) and its last sentence: for r > 1 the brute-force optimum is
       the unique power of two in [r/2, r) and lies in {2^floor(log2 x*), 2^ceil(log2 x*)};
       for 0 < r <= 1, (ii) fails exactly when r <= 1/(2 ln 2).
  P1   prop:smooth (smooth model): integer argmin of S/n+h*log2(n) lies in
       {floor(x*), ceil(x*)}, x* = S ln2 / h; x* is the continuous minimiser.
  P0   prop:throughput (fluid model of its proof): the largest sustainable rate, found by
       bisection on the fluid-model constraints, is min{B/(P+A), C/V}; signer bound C_s/sum t_j.
  L3   lem:ratio (capacity ratio) on random instances.
  S0   Storage formula and regime costs R0-R3 (sec:model): Poisson arrivals over a horizon T,
       batched in arrival order, accumulate about lambda*T*theta tag bytes with theta = S,
       S/n, c(n) and S + h*ceil(log2 n); R3 exceeds R0 for n >= 2.
  C1   cor:bounds: h(log2(S/h)+log2(e ln2)) <= c_opt <= h(log2(S/h)+1) and
       n_opt/x* in [1/(2 ln2), 1/ln2).
  C1t  cor:bounds (tight form): c* - f(x*) = h(t - log2 t - log2(e ln2)) with
       t = r/2^k*, so c* <= h(log2 r + 1) and gain >= r/(log2 r + 1).
  L1   lem:delay: mean count-triggered batching delay = (n-1)/(2 lambda)
       (Monte Carlo).
  T2   thm:latency (a) (latency-constrained optimum, padded trees) vs brute force.
  U1   thm:unpadded (a): complete-tree total depth (K+1)n - 2^K equals the Huffman
       (minimum) total external path length for equal weights.
  U2   RFC 6962 tree depths: recursion = explicit construction; max depth
       = ceil(log2 n); balanced <= CT <= padded; equality at powers of two.
  U3   thm:unpadded (b), (c): argmin of the balanced cost = predicted set
       (whole octave [2^(j-1),2^j] when S/h = 2^j); min value equal to c(n_opt)
       for padded, balanced and CT trees; n_opt minimises the CT cost.
  U5   thm:unpadded (d): if 2^d > r, every n strictly between 2^(d-1) and 2^d has
       b(n) < b(2^d) = c(2^d).
  U4   thm:latency (b): for N < n_opt the balanced constrained optimum is N.
  X1   Numbers of sec:unpadded, sec:latency and ex:latency (S=3373, h=32): CT n=200 vs
       padded 256; count of n in (128,256) beating 256; n=5 costs (padded/balanced/CT),
       c(4) and S(1/4 - 1/5); RFC 6962 optimum with N=17.
  E1   Prefix-free composite message encoding decodes uniquely.
  P3   prop:timer (padded trees) checked against a direct simulation of the Poisson
       arrival process (not of the batch-size distribution): cost and tau/2 delay.
  P3b  prop:timer (complete unpadded trees): the same simulation, with each window's
       total path length taken from a Huffman construction.
  D1   cor:dual: for S1/h > 1, |F(S1+S2) - F(S1) - h log2(1+S2/S1)|
       <= (1 - log2(e ln2)) h, with F(S) = min_n c_S(n) found by brute force;
       also recomputes the dual-anchoring table entries by brute force.
"""
from __future__ import annotations

import math
import random
import sys
from fractions import Fraction

import numpy as np

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from params import (GENERATED, SIGS, COMPOSITE_H1, balanced_opt_set,  # noqa: E402
                    bal_total_depth, clog2, cost_balanced, cost_ceiling, cost_ct,
                    cost_smooth, constrained_opt, ct_total_depth, k_star, n_opt,
                    n_opt_set, x_star)

RESULTS: list[tuple[str, bool, str]] = []


def record(name: str, ok: bool, detail: str) -> None:
    RESULTS.append((name, ok, detail))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: {detail}")


def brute_argmin_ceiling(S: int, h: int, nmax: int) -> set[int]:
    n = np.arange(1, nmax + 1, dtype=np.float64)
    k = np.ceil(np.log2(n))  # exact for n < 2^53 at powers of two
    c = S / n + h * k
    cmin = c.min()
    cand = np.nonzero(c <= cmin * (1 + 1e-12) + 1e-12)[0] + 1
    exact = {int(m): cost_ceiling(int(m), S, h) for m in cand}
    best = min(exact.values())
    return {m for m, v in exact.items() if v == best}


def check_T1(rng: random.Random) -> None:
    cases = []
    for h in (16, 32, 48, 64):
        cases += [(S, h) for S in range(1, 4001)]
    cases += [(rng.randint(1, 10**6), rng.choice([16, 32, 48, 64])) for _ in range(400)]
    # exact powers of two times h (tie cases) and scheme sizes
    cases += [(h * 2**j, h) for h in (16, 32) for j in range(0, 16)]
    for s in SIGS + [COMPOSITE_H1]:
        for h in (32,):
            cases += [(s.sig, h), (s.sig + s.pk, h)]
    bad, ties, beyond = 0, 0, 0
    for S, h in cases:
        nmax = 4 * math.ceil(S / h) + 8
        got = brute_argmin_ceiling(S, h, nmax)
        pred = n_opt_set(S, h)
        if got != pred:
            bad += 1
            if bad < 5:
                print("   mismatch", S, h, got, pred)
        if len(pred) > 1:
            ties += 1
        if max(got) > 2 ** (k_star(S, h) + 1) or (S > h and max(got) >= 2 * S / h):
            beyond += 1
    record("T1", bad == 0, f"{len(cases)} (S,h) instances, {ties} tie cases, mismatches={bad}")
    record("T1b", beyond == 0, f"no minimiser beyond 2^(k*+1) < 2S/h (violations={beyond})")


def check_P1(rng: random.Random) -> None:
    from scipy.optimize import minimize_scalar
    bad, bad_cont = 0, 0
    trials = 3000
    for _ in range(trials):
        S = rng.uniform(1, 2e5)
        h = rng.choice([16.0, 32.0, 48.0, 64.0])
        xs = x_star(S, h)
        hi = max(4.0, 4 * xs + 8)
        n = np.arange(1, int(hi) + 1, dtype=np.float64)
        f = S / n + h * np.log2(n)
        m = int(np.argmin(f)) + 1
        allowed = {max(1, math.floor(xs)), max(1, math.ceil(xs))}
        # tolerate exact float ties between floor and ceil
        if m not in allowed:
            fm = f[m - 1]
            if not any(abs(fm - cost_smooth(a, S, h)) < 1e-9 * fm for a in allowed):
                bad += 1
        res = minimize_scalar(lambda x: cost_smooth(x, S, h), bounds=(0.5, hi), method="bounded",
                              options={"xatol": 1e-10})
        if xs >= 0.5 and abs(res.x - xs) > 1e-5 * max(1.0, xs):
            bad_cont += 1
    record("P1", bad == 0 and bad_cont == 0,
           f"{trials} random instances; integer-argmin violations={bad}, continuous-optimum mismatches={bad_cont}")


def check_C1(rng: random.Random) -> None:
    lo_c = math.log2(math.e * math.log(2))
    bad = 0
    ratios = []
    for _ in range(20000):
        h = rng.choice([16, 32, 48, 64])
        S = rng.randint(2 * h + 1, 10**7)  # S/h > 2 so that k* >= 1
        n = n_opt(S, h)
        c = float(cost_ceiling(n, S, h))
        r = S / h
        if not (h * (math.log2(r) + lo_c) - 1e-9 <= c <= h * (math.log2(r) + 1) + 1e-9):
            bad += 1
        q = n / x_star(S, h)
        ratios.append(q)
        if not (1 / (2 * math.log(2)) - 1e-12 <= q < 1 / math.log(2)):
            bad += 1
    record("C1", bad == 0,
           f"20000 instances; h(log2 r+log2(e ln2)) <= c_opt <= h(log2 r+1) and n_opt/x* in [{1/(2*math.log(2)):.4f}, {1/math.log(2):.4f}); "
           f"observed ratio range [{min(ratios):.4f}, {max(ratios):.4f}]; violations={bad}")


def check_L1() -> None:
    nrng = np.random.default_rng(20261208)
    worst = 0.0
    for lam in (1.0, 16.0, 190.0):
        for n in (1, 2, 8, 64, 128):
            batches = 40000
            gaps = nrng.exponential(1 / lam, size=(batches, n))
            t = np.cumsum(gaps, axis=1)
            close = t[:, -1:]
            mean_delay = float((close - t).mean())
            pred = (n - 1) / (2 * lam)
            err = abs(mean_delay - pred) / max(pred, 1e-9) if n > 1 else abs(mean_delay)
            worst = max(worst, err)
    record("L1", worst < 0.02, f"Monte Carlo mean delay vs (n-1)/(2 lambda); worst relative error={worst:.4f}")


def check_T2(rng: random.Random) -> None:
    bad = 0
    trials = 0
    for h in (16, 32):
        for S in list(range(1, 1500, 7)) + [s.sig for s in SIGS] + [COMPOSITE_H1.sig]:
            for N in list(range(1, 80)) + [100, 127, 128, 129, 300, 1000]:
                trials += 1
                cand = {n: cost_ceiling(n, S, h) for n in range(1, N + 1)}
                best = min(cand.values())
                got = {n for n, v in cand.items() if v == best}
                if got != constrained_opt(S, h, N):
                    bad += 1
                    if bad < 5:
                        print("   T2 mismatch", S, h, N, got, constrained_opt(S, h, N))
    record("T2", bad == 0, f"{trials} (S,h,N) instances; mismatches={bad}")


def time_triggered_formula(S: float, h: float, lam: float, tau: float, kmax: int = 4000,
                           path=None) -> float:
    """c_tau of prop:timer. `path(z)` is the total path length of a window with z >= 1 records:
    z*ceil(log2 z) for padded trees (default), (ceil(log2 z)+1)z - 2^ceil(log2 z) for complete trees."""
    mu = lam * tau
    if path is None:
        path = lambda k: k * clog2(k)  # noqa: E731
    # P(N=k) computed in log space
    total_tree = 0.0
    p0 = math.exp(-mu)
    for k in range(1, kmax):
        logp = -mu + k * math.log(mu) - math.lgamma(k + 1)
        p = math.exp(logp)
        total_tree += p * path(k)
        if k > mu and p < 1e-18:
            break
    return (S * (1 - p0) + h * total_tree) / mu


def check_P3() -> None:
    """Simulate the arrival process itself: exponential gaps, timer windows."""
    nrng = np.random.default_rng(7)
    worst = 0.0
    for S, h, lam, tau in [(3373, 32, 16.0, 2.0), (3373, 32, 190.0, 0.5), (5261, 32, 5.0, 10.0),
                           (64, 32, 1.0, 1.0), (3373, 32, 1.0, 0.8)]:
        horizon_windows = 200000
        T = horizon_windows * tau
        n_expected = int(lam * T * 1.05) + 1000
        gaps = nrng.exponential(1 / lam, size=n_expected)
        t = np.cumsum(gaps)
        t = t[t < T]
        win = np.floor(t / tau).astype(np.int64)
        counts = np.bincount(win, minlength=horizon_windows)
        cost = sum(S + h * int(k) * clog2(int(k)) for k in counts if k >= 1)
        sim = cost / len(t)
        pred = time_triggered_formula(S, h, lam, tau)
        worst = max(worst, abs(sim - pred) / pred)
        delay = float(((win + 1) * tau - t).mean())
        worst = max(worst, abs(delay - tau / 2) / (tau / 2))
    record("P3", worst < 0.01, f"Poisson-process simulation (timer windows) vs renewal-reward cost and tau/2 delay; "
           f"worst relative error={worst:.4f}")


def check_C1t(rng: random.Random) -> None:
    L = math.log2(math.e * math.log(2))
    bad = 0
    max_gap = 0.0
    for _ in range(50000):
        h = rng.choice([16, 32, 48, 64])
        S = rng.randint(h + 1, 10**7)  # r > 1
        r = Fraction(S, h)
        k = k_star(S, h)
        t = float(r / 2 ** k)
        c = float(cost_ceiling(2 ** k, S, h))
        f_star = h * (math.log2(S / h) + L)
        gap = (c - f_star) / h
        if not (1 < t <= 2) or abs(gap - (t - math.log2(t) - L)) > 1e-9:
            bad += 1
        if c > h * (math.log2(S / h) + 1) + 1e-9 or S / c < (S / h) / (math.log2(S / h) + 1) - 1e-9:
            bad += 1
        max_gap = max(max_gap, gap)
    # equality case: r a power of two
    eq = all(abs(float(cost_ceiling(n_opt(32 * 2 ** j, 32), 32 * 2 ** j, 32)) - 32 * (j + 1)) < 1e-9 for j in range(1, 20))
    record("C1t", bad == 0 and max_gap <= 1 - L + 1e-12 and eq,
           f"50000 instances; gap/h = t - log2 t - log2(e ln2) exactly; max observed gap/h={max_gap:.5f} "
           f"<= 1-log2(e ln2)={1-L:.5f}; c* = h(log2 r + 1) when r = 2^j: {eq}; violations={bad}")


def huffman_total_depth(n: int) -> int:
    import heapq
    if n == 1:
        return 0
    heap = [1] * n  # equal weights; total external path length = sum of merged weights
    heapq.heapify(heap)
    total = 0
    while len(heap) > 1:
        a = heapq.heappop(heap); b = heapq.heappop(heap)
        total += a + b
        heapq.heappush(heap, a + b)
    return total


def ct_depths_explicit(n: int, d: int = 0) -> list[int]:
    if n == 1:
        return [d]
    k = 1 << ((n - 1).bit_length() - 1)
    return ct_depths_explicit(k, d + 1) + ct_depths_explicit(n - k, d + 1)


def check_U1() -> None:
    bad = sum(1 for n in range(1, 3001) if huffman_total_depth(n) != bal_total_depth(n))
    record("U1", bad == 0, f"complete-tree total depth equals the Huffman optimum for n=1..3000; mismatches={bad}")


def check_U2() -> None:
    bad = 0
    for n in range(1, 2049):
        dep = ct_depths_explicit(n)
        if sum(dep) != ct_total_depth(n) or max(dep) != clog2(n):
            bad += 1
        if not (bal_total_depth(n) <= ct_total_depth(n) <= n * clog2(n)):
            bad += 1
        if n & (n - 1) == 0 and not (bal_total_depth(n) == ct_total_depth(n) == n * clog2(n)):
            bad += 1
    record("U2", bad == 0, f"RFC 6962 depths (recursion vs construction, max depth, ordering) for n=1..2048; violations={bad}")


def brute_argmin(costfn, S, h, nmax):
    vals = {n: costfn(n, S, h) for n in range(1, nmax + 1)}
    best = min(vals.values())
    return {n for n, v in vals.items() if v == best}, best


def check_U3(rng: random.Random) -> None:
    bad = 0
    cases = [(S, h) for h in (16, 32) for S in range(1, 1201)]
    cases += [(h * 2 ** j, h) for h in (16, 32) for j in range(0, 10)]
    cases += [(s.sig, 32) for s in SIGS + [COMPOSITE_H1]] + [(s.sig + s.pk, 32) for s in SIGS + [COMPOSITE_H1]]
    cases += [(rng.randint(1, 20000), rng.choice([16, 32])) for _ in range(200)]
    ties = 0
    for S, h in cases:
        nmax = 4 * math.ceil(S / h) + 8
        gb, vb = brute_argmin(cost_balanced, S, h, nmax)
        gc, vc = brute_argmin(cost_ct, S, h, nmax)
        vp = cost_ceiling(n_opt(S, h), S, h)
        if gb != balanced_opt_set(S, h):
            bad += 1
            if bad < 4:
                print("   U3 mismatch", S, h, sorted(gb)[:5], sorted(balanced_opt_set(S, h))[:5])
        if not (vb == vc == vp) or n_opt(S, h) not in gc:
            bad += 1
        if len(gb) > 1:
            ties += 1
    record("U3", bad == 0, f"{len(cases)} instances; balanced argmin = predicted set ({ties} octave-tie cases); "
           f"min value equal for padded/balanced/CT; n_opt minimises CT cost; violations={bad}")


def check_U4() -> None:
    bad = 0
    trials = 0
    ct_not_N = 0
    for h in (16, 32):
        for S in list(range(1, 1500, 3)) + [s.sig for s in SIGS] + [COMPOSITE_H1.sig]:
            no = n_opt(S, h)
            for N in range(1, min(no, 400)):
                trials += 1
                got, _ = brute_argmin(cost_balanced, S, h, N)
                if got != {N} or balanced_opt_set(S, h, N) != {N}:
                    bad += 1
                gct, _ = brute_argmin(cost_ct, S, h, N)
                if gct != {N}:
                    ct_not_N += 1
    record("U4", bad == 0, f"{trials} (S,h,N<n_opt) instances: balanced constrained optimum is N; violations={bad} "
           f"(information: RFC 6962 trees had a constrained optimum other than N in {ct_not_N} instances)")


def check_X1() -> None:
    S, h = 3373, 32
    a = float(cost_ct(200, S, h)); b = float(cost_ceiling(256, S, h))
    cnt = sum(1 for n in range(129, 256) if cost_ct(n, S, h) < cost_ceiling(256, S, h))
    ex = (float(cost_ceiling(5, S, h)), float(cost_balanced(5, S, h)), float(cost_ct(5, S, h)))
    ct17 = {n: cost_ct(n, S, h) for n in range(1, 18)}
    ct17_arg = min(ct17, key=lambda n: (ct17[n], n))
    c4 = float(cost_ceiling(4, S, h)); thr = float(S * (Fraction(1, 4) - Fraction(1, 5)))
    ok = a < b and abs(a - 269.025) < 1e-9 and cnt == 97 and ct17_arg == 16 \
        and abs(c4 - 907.25) < 1e-9 and abs(thr - 168.65) < 1e-9 and thr > h \
        and abs(float(ct17[16]) - 338.8125) < 1e-9 and abs(float(ct17[17]) - 350.88235294117646) < 1e-9 and abs(ex[0] - 770.6) < 1e-9 \
        and abs(ex[1] - 751.4) < 1e-9 and abs(ex[2] - 757.8) < 1e-9
    record("X1", ok, f"CT(200)={a:.3f} < c(256)={b:.3f}; {cnt} sizes in (128,256) beat 256 in CT trees; "
           f"n=5: padded {ex[0]:.1f}, balanced {ex[1]:.1f}, CT {ex[2]:.1f}; c(4)={c4:.2f}, S(1/4-1/5)={thr:.2f} > h; CT with N=17: optimum n={ct17_arg} "
           f"({float(ct17[16]):.1f} vs {float(ct17[17]):.1f})")


def check_P3b() -> None:
    """prop:timer for complete unpadded trees: simulate the arrival process; a window's total
    path length is the Huffman (minimum) total depth, not the closed form under test."""
    nrng = np.random.default_rng(11)
    worst = 0.0
    closed = lambda z: (clog2(z) + 1) * z - 2 ** clog2(z)  # noqa: E731  (the paper's expression)
    huff: dict[int, int] = {}
    for S, h, lam, tau in [(3373, 32, 16.0, 2.0), (5261, 32, 5.0, 10.0), (3373, 32, 1.0, 0.8)]:
        horizon_windows = 200000
        T = horizon_windows * tau
        gaps = nrng.exponential(1 / lam, size=int(lam * T * 1.05) + 1000)
        t = np.cumsum(gaps)
        t = t[t < T]
        counts = np.bincount(np.floor(t / tau).astype(np.int64), minlength=horizon_windows)
        for k in set(int(k) for k in counts if k >= 1):
            if k not in huff:
                huff[k] = huffman_total_depth(k)
        cost = sum(S + h * huff[int(k)] for k in counts if k >= 1)
        sim = cost / len(t)
        pred = time_triggered_formula(S, h, lam, tau, path=closed)
        worst = max(worst, abs(sim - pred) / pred)
    record("P3b", worst < 0.01, f"Poisson-process simulation (timer windows, complete trees, Huffman depths) vs "
           f"renewal-reward cost; worst relative error={worst:.4f}")


def check_T1c(rng: random.Random) -> None:
    """thm:batch (i), (ii) and the exact failure range of (ii) for 0 < r <= 1."""
    def in_ii(n: int, xs: float) -> bool:
        lx = math.log2(xs)
        return n in {2.0 ** math.floor(lx), 2.0 ** math.ceil(lx)}
    bad, nr_gt1 = 0, 0
    cases = [(S, h) for h in (16, 32, 48, 64) for S in range(h + 1, 4001)]
    cases += [(rng.randint(2, 10**6), rng.choice([16, 32, 48, 64])) for _ in range(400)]
    cases = [(S, h) for S, h in cases if S > h]
    for S, h in cases:
        nr_gt1 += 1
        n = min(brute_argmin_ceiling(S, h, 4 * math.ceil(S / h) + 8))
        r = Fraction(S, h)
        pows = [2 ** j for j in range(0, 64) if Fraction(2 ** j) * 2 >= r and 2 ** j < r]  # 2^j in [r/2, r)
        if pows != [n] or not in_ii(n, x_star(S, h)):
            bad += 1
    fail_bad, nr_le1 = 0, 0
    thr = 1 / (2 * math.log(2))
    for h in range(1, 401):
        for S in range(1, h + 1):  # 0 < r = S/h <= 1
            nr_le1 += 1
            vals = {n: cost_ceiling(n, S, h) for n in range(1, 9)}
            best = min(vals.values())
            n = min(m for m, v in vals.items() if v == best)
            if n != 1 or (not in_ii(n, x_star(S, h))) != (S / h <= thr):
                fail_bad += 1
    record("T1c", bad == 0 and fail_bad == 0,
           f"{nr_gt1} instances with r > 1: optimum is the unique power of two in [r/2, r) and satisfies (ii), "
           f"violations={bad}; {nr_le1} instances with 0 < r <= 1: optimum 1, and (ii) fails iff r <= 1/(2 ln 2), "
           f"violations={fail_bad}")


def check_P0(rng: random.Random) -> None:
    """prop:throughput in the fluid model of its proof: a rate lam is sustainable iff over every
    interval of length T0 > 0 the node receives lam*T0*(P+A) <= B*T0 bytes and does
    lam*T0*V <= C*T0 core-seconds of verification. The supremum is found by bisection."""
    def sustainable(lam, need_bytes, need_work, B, C, intervals):
        tol = 1 + 1e-12  # floating-point rounding only
        return all(lam * T0 * need_bytes <= B * T0 * tol and lam * T0 * need_work <= C * T0 * tol
                   for T0 in intervals)

    def sup_rate(need_bytes, need_work, B, C, intervals):
        lo, hi = 0.0, 1.0
        while sustainable(hi, need_bytes, need_work, B, C, intervals):
            hi *= 2.0
        for _ in range(200):
            mid = (lo + hi) / 2
            if sustainable(mid, need_bytes, need_work, B, C, intervals):
                lo = mid
            else:
                hi = mid
        return lo

    bad = 0
    trials = 2000
    for i in range(trials):
        P = rng.uniform(0, 5000)
        A = rng.uniform(0, 20000)
        if P + A == 0:
            A = 1.0
        V = rng.uniform(1e-6, 1e-2)
        B = 0.0 if i % 97 == 0 else rng.uniform(1e3, 1e9)
        C = 0.0 if i % 89 == 0 else rng.uniform(1, 256)
        intervals = [rng.uniform(1e-3, 1e4) for _ in range(5)]
        pred = min(B / (P + A), C / V)
        got = sup_rate(P + A, V, B, C, intervals)
        if abs(got - pred) > 1e-9 * max(1.0, pred) or not sustainable(pred, P + A, V, B, C, intervals):
            bad += 1
        # signer bound: C_s cores and sum_j t_j core-seconds of signing per record
        Cs = rng.uniform(1, 64)
        ts = [rng.uniform(1e-5, 5e-3) for _ in range(rng.randint(1, 4))]
        pred_s = Cs / sum(ts)
        got_s = sup_rate(0.0, sum(ts), 1.0, Cs, intervals)
        if abs(got_s - pred_s) > 1e-9 * max(1.0, pred_s):
            bad += 1
    record("P0", bad == 0, f"{trials} random instances (incl. B=0 or C=0): bisection supremum of the fluid-model "
           f"sustainable rate = min(B/(P+A), C/V), and signer rate = C_s/sum t_j; violations={bad}")


def check_S0() -> None:
    """Storage formula lambda*T*theta (sec:model) and the per-record regime costs R0-R3: simulate
    Poisson arrivals over a horizon T, batch records in arrival order (the last batch may be
    partial) and add up the tag bytes each regime stores."""
    nrng = np.random.default_rng(5)
    worst = 0.0
    bad = 0
    for S, h in [(3373, 32), (3309, 32), (64, 32), (5261, 32)]:
        for lam, T in [(1.0, 4e5), (16.07, 3e4), (268.4, 2e3)]:
            gaps = nrng.exponential(1 / lam, size=int(lam * T * 1.05) + 1000)
            N = int(np.searchsorted(np.cumsum(gaps), T))  # arrivals in [0, T)
            for n in (1, 2, 5, 64, 200):
                full, rest = divmod(N, n)
                sizes = [n] * full + ([rest] if rest else [])
                tags = {
                    "R0": S * N,
                    "R1": S * len(sizes),
                    "R2": sum(S + h * m * clog2(m) for m in set(sizes) for _ in range(sizes.count(m))),
                    "R3": sum(m * (S + h * clog2(m)) for m in set(sizes) for _ in range(sizes.count(m))),
                }
                theta = {"R0": S, "R1": S / n, "R2": float(cost_ceiling(n, S, h)), "R3": S + h * clog2(n)}
                for reg in tags:
                    pred = lam * T * theta[reg]
                    worst = max(worst, abs(tags[reg] - pred) / pred)
                if n >= 2 and not theta["R3"] > theta["R0"]:
                    bad += 1
                if n == 1 and theta["R3"] != theta["R0"]:
                    bad += 1
    record("S0", worst < 0.01 and bad == 0,
           f"stored tag bytes for Poisson arrivals over horizon T vs lambda*T*theta (theta = S, S/n, c(n), "
           f"S + h ceil(log2 n)); worst relative error={worst:.4f}; R3 > R0 for n >= 2 and R3 = R0 at n = 1: "
           f"violations={bad}")


def check_U5() -> None:
    """thm:unpadded (d): above the optimum, sizes strictly between powers of two beat the next
    power of two in complete trees."""
    bad = 0
    trials = 0
    for h in (16, 32):
        for S in list(range(1, 1500, 3)) + [s.sig for s in SIGS] + [COMPOSITE_H1.sig]:
            r = Fraction(S, h)
            for d in range(1, 11):
                if Fraction(2 ** d) <= r:
                    continue
                top = cost_balanced(2 ** d, S, h)
                if top != cost_ceiling(2 ** d, S, h):
                    bad += 1
                for n in range(2 ** (d - 1) + 1, 2 ** d):
                    trials += 1
                    if not cost_balanced(n, S, h) < top:
                        bad += 1
    record("U5", bad == 0, f"{trials} (S,h,n) instances with 2^(d-1) < n < 2^d and 2^d > r: b(n) < b(2^d) = c(2^d); "
           f"violations={bad}")


def check_L3(rng: random.Random) -> None:
    bad = 0
    for _ in range(100000):
        a0, b0, a1, b1 = (rng.uniform(1e-3, 1e6) for _ in range(4))
        lhs = min(a1, b1) / min(a0, b0)
        rhs = min(a1 / a0, b1 / b0)
        if lhs < rhs * (1 - 1e-12):
            bad += 1
    record("L3", bad == 0, f"min(a1,b1)/min(a0,b0) >= min(a1/a0,b1/b0) on 100000 random instances; violations={bad}")


def encode(suite: str, ctx: bytes, digest: bytes) -> bytes:
    prefix = b"LatticeCore-Composite-v1" + b"\x00"
    s = suite.encode()
    return prefix + bytes([len(s)]) + s + len(ctx).to_bytes(2, "big") + ctx + digest


def decode(b: bytes):
    prefix = b"LatticeCore-Composite-v1" + b"\x00"
    assert b.startswith(prefix)
    i = len(prefix)
    ls = b[i]; i += 1
    s = b[i:i + ls].decode(); i += ls
    lc = int.from_bytes(b[i:i + 2], "big"); i += 2
    c = b[i:i + lc]; i += lc
    d = b[i:]
    return s, c, d


def check_E1(rng: random.Random) -> None:
    bad = 0
    seen = {}
    for _ in range(20000):
        suite = rng.choice(["LC-C0", "LC-H1", "LC-P1"])
        ctx = bytes(rng.getrandbits(8) for _ in range(rng.randint(0, 12)))
        dig = bytes(rng.getrandbits(8) for _ in range(64))
        e = encode(suite, ctx, dig)
        if decode(e) != (suite, ctx, dig):
            bad += 1
        key = (suite, ctx, dig)
        if e in seen and seen[e] != key:
            bad += 1
        seen[e] = key
    record("E1", bad == 0, f"encode/decode round trip and injectivity on 20000 random inputs; failures={bad}")


def brute_F(S: int, h: int) -> Fraction:
    nmax = max(4, 4 * S // h + 4)
    return min(cost_ceiling(n, S, h) for n in range(1, nmax + 1))


def check_D1(rng: random.Random) -> None:
    eps = 1 - math.log2(math.e * math.log(2))
    worst = 0.0
    bad = 0
    trials = 0
    for _ in range(4000):
        h = rng.choice([16, 24, 32, 48, 64])
        S1 = rng.randint(h + 1, 60 * h)
        S2 = rng.randint(1, 60 * h)
        d = float(brute_F(S1 + S2, h) - brute_F(S1, h))
        dev = abs(d - h * math.log2(1 + S2 / S1)) / h
        worst = max(worst, dev)
        bad += dev > eps + 1e-12
        trials += 1
    import json as _json
    tab = GENERATED / "dual.json"
    tab_bad = 0
    ntab = 0
    if tab.exists():
        for r in _json.loads(tab.read_text()):
            ntab += 1
            d = float(brute_F(r["S1"] + r["S2"], r["h"]) - brute_F(r["S1"], r["h"]))
            tab_bad += abs(d - r["delta"]) > 1e-9
    record("D1", bad == 0 and tab_bad == 0,
           f"{trials} instances; max |Delta - h log2(1+S2/S1)|/h = {worst:.5f} <= {eps:.5f}; "
           f"violations={bad}; dual table entries rechecked by brute force: {ntab}, mismatches={tab_bad}")


def main() -> int:
    rng = random.Random(20261208)
    check_T1(rng)
    check_P1(rng)
    check_C1(rng)
    check_L1()
    check_T2(rng)
    check_P3()
    check_L3(rng)
    check_E1(rng)
    check_C1t(rng)
    check_U1()
    check_U2()
    check_U3(rng)
    check_U4()
    check_X1()
    check_D1(rng)
    # Added for the remaining closed-form results of Sections 3-4 (run last, with their own
    # random streams, so the earlier checks see the same random numbers as before).
    rng2 = random.Random(20261209)
    check_T1c(rng2)
    check_P0(rng2)
    check_S0()
    check_U5()
    check_P3b()
    GENERATED.mkdir(parents=True, exist_ok=True)
    with open(GENERATED / "verify_report.txt", "w") as fh:
        for name, ok, detail in RESULTS:
            fh.write(f"{'PASS' if ok else 'FAIL'}\t{name}\t{detail}\n")
    ok = all(r[1] for r in RESULTS)
    print("ALL CHECKS PASSED" if ok else "SOME CHECKS FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
