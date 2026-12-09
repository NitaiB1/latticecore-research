# LeanBatching: a Lean 4 formalisation of paper 1's cost model and batching results

> **Status (9 December 2026).** Twelve modules, imported by `LeanBatching.lean`, cover every definition, proposition, lemma, theorem and corollary of Sections 3–4 of paper 1 (`paper/main.tex`) and Corollary `cor:dual`, within the scope in the table below (Observation `obs:timer` is numerical and is not formalised). Each module was elaborated without errors or `sorry` by an independent referee on 9 December 2026 (`../research/reviews/lean-batching-referee.md`, `lean-batching-wave1-referee.md`, `unpadded-latency-referee.md`, `delay-timer-referee.md`, `poissonprocess-referee.md`; the theorems added later for the exact failure range of `thm:batch`: `failrange-referee.md`). `scripts/PrintAxioms.lean` has **441** `#print axioms` lines, covering every theorem and lemma of the library (443) except two helper lemmas of `Batching.lean`, `nat_le_two_pow_sub_one` and `two_mul_sub_le`, which are used in the proof of `pow_opt` (counts per file below); `python3 scripts/check_axioms.py` rejects `sorry`, `admit`, `native_decide` and `axiom` declarations and passes only if every listed declaration depends on nothing but `propext`, `Classical.choice` and `Quot.sound`. CI (`../.github/workflows/lean.yml`) runs this build (`lake build --wfail`) and the axiom check on every push and pull request that touches this project; the release v1.0 passed it with 441 theorems. The original statements of `Batching.lean` were also brute-force checked in exact rational arithmetic (`scripts/check_statement.py`, about 19.8 million cases, 0 violations).

The project follows the layout and pinning of Anthropic's [`formal-math/lattices`](https://github.com/anthropics/formal-math/tree/main/lattices). It uses the same Lean toolchain (`leanprover/lean4:v4.34.1`), the same Mathlib revision (`d13f23b723b8a846827a245b89c10fc7d3f11612`), and the same axiom check: only `propext`, `Classical.choice` and `Quot.sound` are allowed.

Paper numbering in the compiled PDF: Definition 1 = `def:overhead`; Proposition 1 = `prop:throughput`, 2 = `prop:smooth`, 3 = `prop:timer`; Lemma 1 = `lem:ratio`, 2 = `lem:delay`; Theorem 1 = `thm:batch`, 2 = `thm:unpadded`, 3 = `thm:latency`; Corollary 1 = `cor:bounds`, 2 = `cor:dual`; Example 1 = `ex:latency`; Observation 1 = `obs:timer`. Some module headers of the ℕ files predate the current statements (for example, `Optimum.lean` splits Theorem 1 into parts (a)–(d), which the paper does not); the labels are authoritative.

## Status by file

Names are relative to the namespace `LeanBatching` (`CostModel.` and `BTree.` where shown). "Not formalised" lists what of the paper's corresponding text has no Lean statement.

| File | `#print axioms` lines | Paper label | Main theorems | Not formalised |
|---|---|---|---|---|
| `Batching.lean` | 7 | `thm:batch` (original ℕ form) | `batching_optimum`, `no_batching_optimal`, `dual_anchor_optimum`, `dual_anchor_le_separate` | superseded by `Optimum.lean` and `RealOptimum.lean` |
| `Optimum.lean` | 23 | `thm:batch` for S, h ∈ ℕ | `minimiser_pow_two`, `kstar_isMinimiser`, `isMinimiser_iff`, `minimisers_eq`, `tie_iff_rat`, `kstar_octave` | — (real S, h in `RealOptimum.lean`) |
| `Relaxation.lean` | 17 | `prop:smooth` (real S, h > 0); location clause of `thm:batch` for S, h ∈ ℕ | `frel_unique_minimiser`, `frel_xstar`, `frel_nat_minimiser`, `two_pow_kstar_mem` | — |
| `Corollary.lean` | 21 | `cor:bounds` for S, h ∈ ℕ | `cor_ratio`, `cor_gap_eq`, `cor_gap_le`, `cstar_bounds`, `one_sub_logb_lt`, `cor_gain` | decimals of (i), [0.721, 1.443) |
| `RealOptimum.lean` | 59 | `thm:batch`, `cor:bounds` for real S, h > 0 | `nopt_isMinimiserR`, `isMinimiserR_iff`, `minimisersR_eq`, `minimiserR_unique_iff'`, `tieR_iff`, `nopt_octave`, `nopt_mem_floor_ceil`, `nopt_not_mem_floor_ceil` (the location clause fails for r ≤ 1/2), `nopt_not_mem_floor_ceil_iff` (for 0 < r ≤ 1 it fails exactly when r ≤ 1/(2 ln 2), the theorem's last sentence), `nopt_not_mem_floor_ceil_of_le`, `nopt_mem_floor_ceil_of_gt`, `nopt_mem_floor_ceil_iff` (clause (ii) holds iff r > 1/(2 ln 2), for all r > 0); `corR_ratio`, `corR_gap_eq`, `corR_gap_le`, `FoptR_bounds`, `FoptR_eq_upper_iff`, `corR_gain`; `Fopt_isLeast` (F(S) is the minimum) | decimals of `cor:bounds` (i); "within 2.8 bytes" for h = 32; table values |
| `CostModel.lean` | 38 | `def:overhead`; byte costs of R0–R3; `prop:throughput`; `lem:ratio` | `CostModel.Overhead.A`, `CostModel.Overhead.V` (defs), `CostModel.costR0`–`costR3` (defs), `costR0_lt_costR3` (R3 > R0 for n ≥ 2, h > 0), `throughput_le` (P + A > 0, V > 0), `throughput_isGreatest` (B, C ≥ 0), `signer_le`, `signer_isGreatest`, `capacity_ratio` (B, C > 0, P + Aᵢ > 0, Vᵢ > 0), `capacity_ratio_fails_of_B_eq_zero` | the work clauses of R1 (v/n plus O(1) hashes) and R3 (t/n plus about two hashes); the storage formula λTθ. `prop:throughput` is checked in the fluid model `Sustainable`, which restates the premises of the paper's proof |
| `DualCost.lean` | 12 | `cor:dual` | `dual_cost_bound`, `dual_cost_bound_of_nonneg` (S₂ ≥ 0), `dual_cost_bound_fails` (S₁/h > 1 is needed: h = 4, S₁ = 1, S₂ = 7), `dual_nopt_mono`, `dual_R1`, `epsDual_lt` | table values (`tab:dual`); "deviations up to 0.0857h" (numerical) |
| `Trees.lean` | 49 | `thm:unpadded` (a), and the tree facts that (b)–(d) need; (b)–(d) are proved in `Unpadded.lean` | `BTree.sumDepth_completeTree`, `BTree.bT_eq_bcomplete_of_close`, `BTree.close_needs_full` (the complete tree must be full), `BTree.bcomplete_eq`, `BTree.bcomplete_le_bT`, `BTree.bT_le_cpad`, `BTree.bct_le_cpad`, `BTree.bcomplete_bct_cpad_pow`, `BTree.exists_depth_ge_clog` | the text's numbers (b_CT(200) = 269.03 B, 97 sizes beat 256) |
| `Unpadded.lean` | 61 | `thm:unpadded` (b)–(d); `thm:latency` (a), (b); minimisers of `ex:latency` | `unpadded_b`, `unpadded_b_attained`, `minimisersB_of_pow`, `minimisersB_of_not_pow`, `minimiserB_unique_iff`, `unpadded_d`; `latency_a_ge`, `latency_a_pow`, `latency_a_subset`, `latency_a_N_unique_iff`, `latency_a_pow_unique_iff`, `latency_a_both_iff`, `latency_b_lt`, `latency_b_ge`, `latency_b_ge_explicit`; `latency_example_padded`, `latency_example_complete` | the byte values of `ex:latency`; the RFC 6962 remark after `thm:latency` (N = 17); both are numerical and checked by `paper/scripts/verify_math.py` (X1) |
| `Delay.lean` | 28 | `lem:delay` (i.i.d. Exp(λ) inter-arrival times) | `delay_mean_per_batch`, `delay_longrun_batches`, `delay_longrun` (a.s. long-run average over the first N transactions), `exists_iid_exp`, `integral_id_expMeasure` | — |
| `Timer.lean` | 34 | `prop:timer`, for the window representation `PoissonWindows` (independent windows, Poisson(λτ) counts, offsets i.i.d. uniform given the count, on a suitable probability space) | `PoissonWindows.timer_cost_longrun`, `timer_cost_padded`, `timer_cost_complete`, `PoissonWindows.timer_delay_longrun`, `exists_poissonWindows`, `integral_windowWait` | superseded for the paper's model by `PoissonProcess.lean`; `obs:timer` is numerical |
| `PoissonProcess.lean` | 92 | `prop:timer` for the model of `lem:delay` (i.i.d. Exp(λ) inter-arrival times): window independence and identical distribution, Poisson(λτ) counts, expected window wait λτ·τ/2, then the long-run results | `timer_cost_padded_exp`, `timer_cost_complete_exp`, `timer_cost_longrun_exp`, `timer_delay_longrun_exp`, `timer_delay_longrun_records_exp`, `hasLaw_windowCount_exp`, `iIndepFun_windowData_exp`, `integral_windowDelay_exp` | conditional uniformity of offsets (not needed by the proof) |

Total: 441 `#print axioms` lines.

Not in this project: everything in paper 1's Section 5 (security) and `prop:dual`, which are in `../lean-records/`; Theorem `thm:xwing` (cited, not proved); Observation `obs:timer` (numerical); the remarks; the numerical values in the paper's tables and text, which `paper/scripts/verify_math.py` and the table scripts check instead.

## Detailed statements of the ℕ files

The tables below describe the four original files (`Batching.lean`, `Optimum.lean`, `Relaxation.lean`, `Corollary.lean`), which prove Theorem 1 and Corollary 1 for natural S and h. The real-valued versions, and the other files, are summarised in the status table above; each file's header lists its results.

Cost per record of a batch of `n` records under one `S`-byte signature, with `h`-byte hashes and authentication paths padded to depth ⌈log₂ n⌉. The cost is computed exactly in ℚ, with no reals:

  c(n) = S/n + h·⌈log₂ n⌉ (`LeanBatching.cost`, using `Nat.clog 2 n`)

Notation: r = S/h; k* = max{0, ⌈log₂ r⌉ − 1} (`kstar S h`); "minimiser" means a minimiser of c over n ≥ 1 (`IsMinimiser S h n`); f(x) = S/x + h·log₂ x (`frel`); x* = r·ln 2 (`xstar`); c* = c(2^{k*}) (`cstar`); t = r/2^{k*}. In `Optimum.lean` and `Corollary.lean`, S and h are natural numbers (byte counts) and the ℚ-valued cost is cast to ℝ where needed; in Proposition 2 (`prop:smooth`, `Relaxation.lean`), S and h are real numbers. "r > 1" is written `h < S` in Lean.

### `Batching.lean` (padded optimum, original file)

| Lean name | Statement |
|---|---|
| `cost_pow` | c(2^j) = S/2^j + h·j. |
| `cost_pow_clog_le` | For n ≥ 1, c(2^⌈log₂ n⌉) ≤ c(n): within an octave, the power of two at the top wins. |
| `pow_opt` | If 2^k·h < S ≤ 2^(k+1)·h, then c(2^k) ≤ c(2^j) for every j. |
| `batching_optimum` | **Main theorem.** If 2^k·h < S ≤ 2^(k+1)·h (that is, S/2h ≤ 2^k < S/h), then c(2^k) ≤ c(n) for every n ≥ 1. |
| `no_batching_optimal` | If S ≤ 2h, then n = 1 is optimal. |
| `dual_anchor_optimum` | Signing one root with two schemes of sizes S₁ and S₂ is the main theorem with S = S₁ + S₂. |
| `dual_anchor_le_separate` | c_{S₁+S₂}(n) ≤ c_{S₁}(n) + c_{S₂}(n): one shared path is never worse than two separate trees. |

### `Optimum.lean` (Theorem 1, discrete part, S, h ∈ ℕ)

| Lean name | Statement |
|---|---|
| `IsMinimiser` (def) | n ≥ 1 and c(n) ≤ c(m) for every m ≥ 1. |
| `kstar` (def) | k* = max{0, ⌈log₂ r⌉ − 1}, computed as `(Int.clog 2 (S/h : ℚ) - 1).toNat`; `Int.clog 2 r` is the least integer k with r ≤ 2^k. |
| `div_le_two_pow_iff` | For h > 0: r ≤ 2^k ↔ S ≤ 2^k·h. |
| `two_pow_lt_div_iff` | For h > 0: 2^k < r ↔ 2^k·h < S. |
| `kstar_spec` | For h > 0: S ≤ 2^(k*+1)·h, and 2^{k*}·h < S if k* > 0 (so k* is the least k ≥ 0 with S ≤ 2^(k+1)·h). |
| `kstar_eq_zero_of_le` | For h > 0, if r ≤ 1 then k* = 0. |
| `kstar_bounds` | If r > 1, then 2^{k*}·h < S ≤ 2^(k*+1)·h. |
| `eq_kstar_iff` | If r > 1: k = k* ↔ 2^k·h < S ≤ 2^(k+1)·h. The hypothesis of `batching_optimum` holds exactly for k = k*. |
| `kstar_eq_max_ceil_logb` | For h > 0, k* = max{0, ⌈log₂ r⌉ − 1} with the real logarithm `Real.logb 2`: the paper's definition, word for word. |
| `cost_pow_succ_sub` | c(2^(j+1)) − c(2^j) = h − S/2^(j+1). |
| `cost_pow_succ_lt` | If 2^(j+1)·h < S, then c(2^(j+1)) < c(2^j). |
| `cost_pow_lt_succ` | If S < 2^(j+1)·h, then c(2^j) < c(2^(j+1)). |
| `cost_pow_le_succ` | If S ≤ 2^(j+1)·h, then c(2^j) ≤ c(2^(j+1)). |
| `cost_pow_succ_eq_iff` | c(2^(j+1)) = c(2^j) ↔ S = 2^(j+1)·h. |
| `cost_pow_lt_of_lt` | If 2^k·h < S and j < k, then c(2^k) < c(2^j). |
| `cost_pow_lt_of_gt` | If h > 0, S ≤ 2^(k+1)·h and j > k + 1, then c(2^k) < c(2^j). |
| `cost_pow_clog_lt` | **Theorem 1 (a), strict form.** If S > 0, n ≥ 1 and n is not a power of two, then c(2^⌈log₂ n⌉) < c(n). |
| `minimiser_pow_two` | **Theorem 1 (a).** If S > 0, every minimiser is a power of two. |
| `kstar_isMinimiser` | **Theorem 1 (b).** If h > 0, then 2^{k*} is a minimiser. |
| `isMinimiser_iff` | **Theorem 1 (c).** If S, h > 0: n is a minimiser ↔ n = 2^{k*}, or (S = 2^(k*+1)·h and n = 2^(k*+1)). |
| `minimisers_eq` | **Theorem 1 (c), set form.** If S, h > 0, the set of minimisers is {2^{k*}, 2^(k*+1)} when S = 2^(k*+1)·h (r = 2^(k*+1)), and {2^{k*}} otherwise. |
| `minimiser_unique` | If S, h > 0 and S ≠ 2^(k*+1)·h, every minimiser equals 2^{k*}. |
| `tie_iff` | If h > 0: S = 2^(k*+1)·h ↔ S = 2^j·h for some j ≥ 1. |
| `tie_iff_rat` | If h > 0: r = 2^(k*+1) ↔ (r ≥ 2 and r = 2^j for some j ∈ ℤ), i.e. "r ≥ 2 is a power of two". |
| `kstar_octave` | **Theorem 1 (d).** If r > 1, then r/2 ≤ 2^{k*} < r, and every j ∈ ℤ with r/2 ≤ 2^j < r equals k*. |

### `Relaxation.lean` (Proposition 2, S, h ∈ ℝ; location clause of Theorem 1)

| Lean name | Statement |
|---|---|
| `frel` (def) | f(x) = S/x + h·log₂ x (`Real.logb 2`). |
| `xstar` (def) | x* = (S/h)·ln 2. |
| `zero_lt_log_two` | 0 < ln 2. |
| `xstar_pos` | If S, h > 0, then x* > 0. |
| `frel_eq` | If h > 0, then f(x) = (h/ln 2)·(x*/x + ln x). |
| `frel_sub_frel_xstar` | For S, h, x > 0: f(x) − f(x*) = (h/ln 2)·(u − 1 − ln u) with u = x*/x. |
| `frel_xstar_lt` | **Proposition 2.** For S, h, x > 0 with x ≠ x*: f(x*) < f(x). |
| `frel_xstar_le` | For S, h, x > 0: f(x*) ≤ f(x). |
| `frel_unique_minimiser` | **Proposition 2.** For S, h > 0: x* > 0, x* minimises f on (0, ∞), and every y > 0 that minimises f on (0, ∞) equals x*. |
| `frel_xstar` | **Proposition 2.** For S, h > 0: f(x*) = h·(log₂ r + log₂(e·ln 2)). |
| `frel_strictAntiOn` | f is strictly decreasing on (0, x*]. |
| `frel_strictMonoOn` | f is strictly increasing on [x*, ∞). |
| `frel_nat_minimiser` | **Proposition 2 (integers).** Some m ∈ {⌊x*⌋, ⌈x*⌉} with m ≥ 1 minimises f over the integers n ≥ 1. |
| `ceil_xstar_eq_one` | If x* < 1, then ⌈x*⌉ = 1, so the integer minimiser above is n = 1. |
| `one_half_lt_log_two` | 1/2 < ln 2. |
| `log_two_lt_one` | ln 2 < 1. |
| `logb_xstar_bounds` | S, h ∈ ℕ, r > 1: k* − 1 < log₂ x* < k* + 1. |
| `kstar_eq_floor_or_ceil` | **Theorem 1 (location).** S, h ∈ ℕ, r > 1: k* = ⌊log₂ x*⌋ or k* = ⌈log₂ x*⌉. |
| `two_pow_kstar_mem` | **Theorem 1 (location), paper form.** S, h ∈ ℕ, r > 1: 2^{k*} ∈ {2^⌊log₂ x*⌋, 2^⌈log₂ x*⌉}. |

### `Corollary.lean` (Corollary 1, S, h ∈ ℕ with 0 < h < S, i.e. r > 1, unless stated)

| Lean name | Statement |
|---|---|
| `cstar` (def) | c* = c(2^{k*}), in ℚ. |
| `cost_cast` | (c(n) : ℝ) = S/n + h·⌈log₂ n⌉ (any S, h, n). |
| `cstar_cast` | (c* : ℝ) = S/2^{k*} + h·k* (any S, h). |
| `frel_two_pow` | f(2^k) = S/2^k + h·k (any real S, h). |
| `frel_two_pow_kstar` | f(2^{k*}) = c* (any S, h): the relaxation agrees with c on powers of two. |
| `real_kstar_bounds` | 2^{k*} < r ≤ 2·2^{k*}, in ℝ. |
| `t_mem_Ioc` | t ∈ (1, 2]. |
| `t_eq_two_iff` | For h > 0: t = 2 ↔ S = 2^(k*+1)·h. |
| `pow_two_iff_tie` | (r = 2^j for some j ∈ ℤ) ↔ S = 2^(k*+1)·h. |
| `logb_r_eq` | log₂ r = log₂ t + k*. |
| `cor_ratio` | **Corollary 1 (i).** 1/(2 ln 2) ≤ 2^{k*}/x* < 1/ln 2. |
| `sub_logb_lt_one` | If 1 < t < 2 (t real), then t − log₂ t < 1 (strict concavity of log). |
| `sub_logb_le_one` | If 1 < t ≤ 2, then t − log₂ t ≤ 1, with equality iff t = 2. |
| `cor_gap_eq` | **Corollary 1 (ii).** c* − f(x*) = h·(t − log₂ t − log₂(e·ln 2)). |
| `cor_gap_nonneg` | **Corollary 1 (ii).** 0 ≤ c* − f(x*) (only needs S, h > 0). |
| `cor_gap_le` | **Corollary 1 (ii).** c* − f(x*) ≤ (1 − log₂(e·ln 2))·h, with equality iff t = 2. |
| `cor_gap_eq_iff_tie` | Equality in `cor_gap_le` ↔ S = 2^(k*+1)·h. |
| `cstar_bounds` | **Corollary 1 (ii), consequence.** h·(log₂ r + log₂(e·ln 2)) ≤ c* ≤ h·(log₂ r + 1). |
| `cstar_eq_upper_iff` | c* = h·(log₂ r + 1) ↔ r is a power of two (r = 2^j, j ∈ ℤ). |
| `one_sub_logb_lt` | **Corollary 1 (ii), constant.** 1 − log₂(e·ln 2) < 0.0861, as the paper states. |
| `cost_one` | c(1) = S (any S, h). |
| `cor_gain` | **Corollary 1 (iii).** c(1)/c* ≥ r/(log₂ r + 1). |

## Build

With [elan](https://github.com/leanprover/elan) installed, in this folder:

```sh
lake exe cache get      # Mathlib's compiled files
lake build --wfail                       # warnings (including sorry) fail the build
python3 scripts/check_axioms.py          # fails unless only propext, Classical.choice, Quot.sound
python3 scripts/check_statement.py       # independent brute-force check of the Batching.lean statements
```

## Axiom check

`scripts/check_axioms.py` first scans `LeanBatching/` for `sorry`, `admit`, `native_decide` and `axiom` declarations (comment-aware), then runs `lake env lean scripts/PrintAxioms.lean` and fails unless every printed declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. It ends with `check_axioms: OK, N theorems use only [...]`, where N counts the `#print axioms` lines: 441 at the time of writing (7 + 23 + 17 + 21 + 59 + 38 + 12 + 49 + 61 + 28 + 34 + 92, by file in the order of the status table). Every new theorem must be added to `scripts/PrintAxioms.lean`.

The full output is not reproduced here, because it changes with every new theorem; CI prints it on every run. The first build (68 theorems, before `CostModel.lean` and the later files existed) reported only the three standard axioms, as did the referee runs listed at the top.
