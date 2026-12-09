# Referee report: `lean-batching` against `paper/main.tex` (prop:smooth, thm:batch, cor:bounds)

Referee: independent check, 9 December 2026. No project files were edited. The scratch files used are `/tmp/referee_spot.lean` and `/tmp/referee_scale.lean` (run with `lake env lean` from `lean-batching/`).

Reproduced: `lake build --wfail` succeeds (8929 jobs). `python3 scripts/check_axioms.py` passes: 68 theorems use only `propext`, `Classical.choice` and `Quot.sound`. The sources contain no `set_option`, `instance`, `notation`, `macro`, `attribute`, `axiom`, `unsafe` or `implemented_by`, so nothing changes the meaning of the standard symbols. The two helper lemmas that `PrintAxioms.lean` does not list (`nat_le_two_pow_sub_one`, `two_mul_sub_le`) are used by `pow_opt`, which it does list, so the axiom check covers them.

## A. Clause-by-clause map

Paper lines: prop:smooth at main.tex:128–130, thm:batch at :137–140, cor:bounds at :149–154, set-up at :125–126 ("Fix S>0 and h>0").

| # | Paper clause | Lean | Verdict |
|---|---|---|---|
| D1 | c(n)=S/n+h⌈log₂n⌉, n∈ℤ≥1 | `def cost (S h n : ℕ) : ℚ := (S : ℚ) / n + h * (Nat.clog 2 n : ℚ)` (Batching.lean:24) | Correct for n ≥ 1. `#eval` gives Nat.clog 2 n = [0,0,1,2,2,3,3,3,3,4] for n=0..9. n=0 gives the junk value `cost S h 0 = 0`, which every statement excludes with a `1 ≤ n` guard (see C3). **S, h ∈ ℕ only** (finding 1). |
| D2 | minimiser over ℤ≥1 | `def IsMinimiser (S h n : ℕ) : Prop := 1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → cost S h n ≤ cost S h m` (Optimum.lean:22) | Equivalent. |
| D3 | k* = max{0, ⌈log₂ r⌉ − 1} | `def kstar (S h : ℕ) : ℕ := (Int.clog 2 ((S : ℚ) / h) - 1).toNat` plus `kstar_eq_max_ceil_logb (hh : 0 < h) : (kstar S h : ℤ) = max 0 (⌈Real.logb 2 ((S : ℝ) / h)⌉ - 1)` (Optimum.lean:29, :101) | Equivalent for all h > 0 and all S ∈ ℕ. `#eval`: (3373,32)→6, (64,32)→0, (32,32) [r=1]→0, (1,32) [r<1]→0, (96,32)→1, (128,32) [r=4]→1, (129,32)→2. At S=0 it agrees only through the junk value logb 2 0 = 0, which is outside the paper's domain and harmless. |
| D4 | f(x)=S/x+h log₂x, x>0 | `def frel (S h x : ℝ) : ℝ := S / x + h * Real.logb 2 x`; `xstar S h := S / h * Real.log 2` (Relaxation.lean:17, :20) | Correct. f is defined on all of ℝ (f(0)=0 is junk), but every statement assumes `0 < x` or `1 ≤ n`. Real S, h. |
| P1.1 | unique global minimiser x* = r ln2 on (0,∞) | `frel_unique_minimiser (hS : 0 < S) (hh : 0 < h) : 0 < xstar S h ∧ (∀ x, 0 < x → frel S h (xstar S h) ≤ frel S h x) ∧ ∀ y, 0 < y → (∀ x, 0 < x → frel S h y ≤ frel S h x) → y = xstar S h` | Equivalent. |
| P1.2 | f(x*) = h(log₂r + log₂(e ln2)) | `frel_xstar : frel S h (xstar S h) = h * (Real.logb 2 (S / h) + Real.logb 2 (Real.exp 1 * Real.log 2))` | Equivalent. |
| P1.3 | over n≥1, f minimised at ⌊x*⌋ or ⌈x*⌉ | `frel_nat_minimiser : ∃ m : ℕ, (m = ⌊xstar S h⌋₊ ∨ m = ⌈xstar S h⌉₊) ∧ 1 ≤ m ∧ ∀ n : ℕ, 1 ≤ n → frel S h m ≤ frel S h n` | Equivalent under the "a minimum is attained there" reading. Weaker than the "every integer minimiser is there" reading, which the paper's proof gives (finding 3). |
| P1.4 | …or at n=1 if x*<1 | `ceil_xstar_eq_one (hlt : xstar S h < 1) : ⌈xstar S h⌉₊ = 1` | Not stated as a theorem; it follows from P1.3 in 6 lines (finding 4). |
| T1.1 | c attains its min over ℤ≥1 at 2^{k*} | `kstar_isMinimiser {S h : ℕ} (hh : 0 < h) : IsMinimiser S h (2 ^ kstar S h)` | Equivalent for S, h ∈ ℕ. |
| T1.2 | unique except when r = 2^{k*+1}; then exactly {2^{k*}, 2^{k*+1}} | `isMinimiser_iff (hS : 0 < S) (hh : 0 < h) : IsMinimiser S h n ↔ n = 2 ^ kstar S h ∨ (S = 2 ^ (kstar S h + 1) * h ∧ n = 2 ^ (kstar S h + 1))`; `minimisers_eq`; `minimiser_unique` | Equivalent for S, h ∈ ℕ. |
| T1.3 | "i.e. when r ≥ 2 is a power of two" | `tie_iff_rat (hh : 0 < h) : (S : ℚ) / h = 2 ^ (kstar S h + 1) ↔ 2 ≤ (S : ℚ) / h ∧ ∃ j : ℤ, (S : ℚ) / h = 2 ^ j` | Equivalent (integer exponents allowed, which is the honest reading). |
| T1.4 | if r>1, 2^{k*} is the unique power of two in [r/2, r) | `kstar_octave (hh : 0 < h) (hhS : h < S) : (S : ℚ) / h / 2 ≤ 2 ^ kstar S h ∧ (2 : ℚ) ^ kstar S h < (S : ℚ) / h ∧ ∀ j : ℤ, (S : ℚ) / h / 2 ≤ 2 ^ j → (2 : ℚ) ^ j < (S : ℚ) / h → j = kstar S h` | Stronger (uniqueness over all j ∈ ℤ). |
| T1.5 | n_opt ∈ {2^⌊log₂x*⌋, 2^⌈log₂x*⌉} | `two_pow_kstar_mem (hh : 0 < h) (hhS : h < S) : (2 : ℝ) ^ kstar S h ∈ ({(2 : ℝ) ^ ⌊Real.logb 2 (xstar S h)⌋, (2 : ℝ) ^ ⌈Real.logb 2 (xstar S h)⌉} : Set ℝ)`; also `kstar_eq_floor_or_ceil` at the exponent level | Equivalent (and stronger, at the exponent level). |
| (proof) | every minimiser is a power of two | `minimiser_pow_two (hS : 0 < S) (hmin : IsMinimiser S h n) : ∃ k, n = 2 ^ k` | Matches Step 1. |
| C0 | t = r/2^{k*} ∈ (1,2] | `t_mem_Ioc` | Equivalent. |
| C(i) | n_opt/x* ∈ [1/(2ln2), 1/ln2) ≈ [0.721,1.443) | `cor_ratio : 1 / (2 * Real.log 2) ≤ 2 ^ kstar S h / xstar S h ∧ 2 ^ kstar S h / xstar S h < 1 / Real.log 2` (elaborates in ℝ, `(2:ℝ)^kstar S h / xstar ↑S ↑h`) | Exact form equivalent. The decimals are not formalised (disclosed). They check out: 0.72135, 1.44270. |
| C(ii)a | c*−f(x*) = h(t − log₂t − log₂(e ln2)) | `cor_gap_eq` | Equivalent. |
| C(ii)b | …∈ [0, (1−log₂(e ln2))h] | `cor_gap_nonneg` (only needs 0 < S, 0 < h), `cor_gap_le` (also gives equality iff t = 2) | Equivalent, slightly stronger. |
| C(ii)c | 1−log₂(e ln2) < 0.0862 | `one_sub_logb_lt : 1 - Real.logb 2 (Real.exp 1 * Real.log 2) < 0.0861` (prints as `< 861e-4` in ℝ) | Stronger than the paper. This is exactly the "< 0.0861" claim in the brief, but the paper's cor:bounds says 0.0862 (finding 5). |
| C(ii)d | h(log₂r+log₂(e ln2)) ≤ c* ≤ h(log₂r+1) | `cstar_bounds` | Equivalent. |
| C(ii)e | equality on the right iff r is a power of two | `cstar_eq_upper_iff : ((cstar S h : ℚ) : ℝ) = h * (Real.logb 2 ((S : ℝ) / h) + 1) ↔ ∃ j : ℤ, (S : ℝ) / h = 2 ^ j` | Equivalent. |
| C(iii) | c(1)/c* ≥ r/(log₂r+1) | `cor_gain : (S : ℝ) / h / (Real.logb 2 ((S : ℝ) / h) + 1) ≤ ((cost S h 1 : ℚ) : ℝ) / ((cstar S h : ℚ) : ℝ)` | Equivalent. Neither denominator is zero under r>1 (`hcpos`, `hL`), so this is not a division-by-zero junk result. |

All of Theorem 1 and Corollary 1 is for `S h : ℕ`. "r > 1" is written `0 < h` and `h < S`, which is exact over ℕ.

## B. Spot checks (all compiled in `/tmp/referee_spot.lean`)

- `cost 3373 32 64 = 15661/64 = 244.703125`. The paper's c* = 244.7 B. Powers of two give 3373, 1718.5, 907.25, 517.6, 338.8, 265.4, **244.70**, 250.4, 269.2, a single minimum at 2^6.
- Proved, not just evaluated:
  - `{n | IsMinimiser 3373 32 n} = {64}`
  - `cstar 3373 32 = 15661/64`
  - `{n | IsMinimiser 64 32 n} = {1, 2}` (Ed25519 tie, r = 2)
  - `{n | IsMinimiser 32 32 n} = {1}` (r = 1)
  - `{n | IsMinimiser 1 32 n} = {1}` (r < 1)
  - `{n | IsMinimiser 128 32 n} = {2, 4}` (r = 4)
- 3373/244.703 = 13.78, which matches `\HoneRtwoGain = 13.8`. 32·(1−log₂(e ln2)) = 2.754 < 2.8 B (main.tex:159).
- Vacuity: every hypothesis family is satisfiable, for example `eq_kstar_iff` and `minimisers_eq` at (3373, 32) and `kstar_eq_zero_of_le` at (1, 32). Without the `1 ≤ m` guard, nothing would be a minimiser: `¬ ∀ m, cost 3373 32 64 ≤ cost 3373 32 m` holds, because m = 0 gives cost 0. So the guard is necessary and it is present.

## C. Findings

**1. should-fix: Theorem 1 and Corollary 1 are formalised only for natural S, h; the paper states them for real S, h > 0.**
- Location: Batching.lean:24 (`cost : ℕ → ℕ → ℕ → ℚ`), Optimum.lean:29 (`kstar`), all of Optimum.lean and Corollary.lean; paper main.tex:125 ("Fix S>0 and h>0"); README "It covers the full statements of Proposition 1, Theorem 1 and Corollary 1".
- Evidence: `#check @isMinimiser_iff : ∀ {S h n : ℕ}, 0 < S → 0 < h → …`. A real S such as 3373.5 cannot be stated. c is homogeneous in (S, h): `cost (q*S) (q*h) n = q * cost S h n`, proved in `/tmp/referee_scale.lean`. So the Lean results do cover every positive rational r after rescaling, but the library does not contain that rescaling lemma, and irrational r is not covered at all. The README discloses the restriction under "Not formalised", but its headline sentence ("full statements") contradicts that.
- Fix, either of:
  - (a) In the paper, state §batch for integers S, h ≥ 1 (byte counts, which is all the paper uses, including S₁+S₂ and σ+πp). Add the homogeneity lemma to Lean and mention rational r.
  - (b) Generalise `cost`/`kstar` to `S h : ℝ` with `Int.clog 2 (S/h : ℝ)`. The proofs use only ordered-field facts, and `Int.clog` works over ℝ.

  In both cases, change the README headline to "full statements for S, h ∈ ℕ".

**2. should-fix (paper text): the paper's description of the formalisation is out of date.**
- Location: main.tex:425: "A Lean 4 formalisation of Theorem thm:batch is in progress; it has not yet been machine-checked, and we make no claim based on it."
- Evidence: the project builds with `--wfail`, passes the axiom check, and covers prop:smooth and cor:bounds as well as thm:batch.
- Fix: if the authors intend to cite it, update the sentence with the scope from finding 1 (S, h positive integers; decimals and thm:unpadded, cor:dual and the other results not covered), the toolchain and the theorem names. Otherwise reword it so that it is not false.

**3. nit: the integer clause of Prop 1 is only proved in existential form.**
- Location: Relaxation.lean:145 `frel_nat_minimiser`.
- Evidence: Lean proves that *some* m ∈ {⌊x*⌋₊, ⌈x*⌉₊} with m ≥ 1 minimises f over n ≥ 1. The paper's proof ("f decreases on {1..⌊x*⌋} and increases from ⌈x*⌉") gives the stronger and more natural reading: *every* integer minimiser lies in {⌊x*⌋, ⌈x*⌉}. The referee proved that stronger form in about 25 lines from `frel_strictAntiOn`/`frel_strictMonoOn` (`/tmp/referee_spot.lean` §5b).
- Fix: add it as `frel_nat_minimiser_mem`.

**4. nit: "or at n = 1 if x* < 1" is not a stated theorem.**
- Location: Relaxation.lean:181 `ceil_xstar_eq_one`. The README row says "so the integer minimiser above is n = 1", but that inference is not formalised.
- Evidence: it follows in 6 lines from `frel_nat_minimiser`, `Nat.floor_eq_zero` and `ceil_xstar_eq_one`. The referee proved `xstar S h < 1 → ∀ n ≥ 1, frel S h 1 ≤ frel S h n` (§5a).
- Fix: add that lemma, or drop the "so …" from the README row.

**5. nit: the paper is inconsistent about the constant; Lean proves the sharper value.**
- Location: main.tex:152 (cor:bounds) says "< 0.0862"; main.tex:351 (cor:dual) says "ε = 1 − log₂(e ln2) < 0.0861". Lean `one_sub_logb_lt` proves `< 0.0861` (`(0.0861 : ℝ) = 861/10000` checked).
- Evidence: the true value is 0.0860713…, so both bounds hold. The Lean statement is exactly 1 − log₂(e·ln 2) < 0.0861, with `Real.logb 2`, `Real.exp 1` and `Real.log 2`, so there are no junk logarithms (e·ln 2 > 0).
- Fix: change cor:bounds to 0.0861 so that cor:dual, which cites it, is literally supported. The README already notes the difference.

**6. nit: minor imprecision in the README table and its "Not formalised" list.**
- Rows `frel_strictAntiOn`, `frel_strictMonoOn` and `ceil_xstar_eq_one` omit the hypotheses `0 < S` and `0 < h`.
- The `ceil_xstar_eq_one` row adds the inference from finding 4, which is not proved.
- "Not formalised" omits prop:dual and cor:dual. The table rows `dual_anchor_optimum` and `dual_anchor_le_separate` are described accurately, but the ±εh bound and the monotonicity of n_opt in cor:dual (main.tex:350–353) are not formalised, and a reader could assume they are.
- Fix: add the hypotheses, and list cor:dual and prop:dual under "Not formalised".

**7. no action: points checked and found sound.**
- The `Nat.clog` behaviour at n = 0, 1 is guarded.
- `kstar` is correct for r < 1, r = 1, r a power of two and h = 0 (junk 0, always guarded by `0 < h`).
- The `Int.toNat` in `kstar` is exactly max{0, ·}, which `kstar_eq_max_ceil_logb` confirms.
- The ℚ→ℝ casts in Corollary.lean preserve meaning (`cost_cast`, `cstar_cast`).
- `frel` uses `Real.logb 2`, and every use is restricted to x > 0.
- No theorem holds only because of a division-by-zero or logb-of-nonpositive junk value.
- `no_batching_optimal` and `batching_optimum` lack `0 < h`, but they are then either still true or vacuous for h = 0, which is harmless.
- `cstar` is c(2^{k*}). In the tie case this is the smaller minimiser, which is the choice cor:bounds(i) needs.
- The README's 19.8M-case count for `check_statement.py` matches its loops (19,808,256).

## D. Verdict

**Accept with minor revisions.** I found no clause of prop:smooth, thm:batch or cor:bounds that the Lean code misstates. The guards prevent all the junk-value exploits I tested, the definitions match the paper (including k* at r ≤ 1, r = 1 and powers of two), and the concrete cases (3373/32 → {64}, 64/32 → {1,2}) are proved from the library theorems. These are the real gaps:
- (1) Theorem 1 and Corollary 1 hold in Lean only for natural S, h, i.e. rational r after a rescaling that the library does not state, while the paper says real S, h > 0.
- (2) The paper's own sentence about the formalisation is now false.
- Smaller points: Prop 1's integer clause is proved in its weaker existential form, the n = 1 sub-clause is not a stated theorem, the decimals are unformalised (disclosed), and the paper's 0.0862 vs 0.0861 inconsistency.

None is a blocker. Fix 1 and 2 before the paper cites the formalisation.
