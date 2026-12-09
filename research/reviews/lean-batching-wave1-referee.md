# Referee report (ref1): `lean-batching` wave 1 — RealOptimum, DualCost, CostModel, Trees

Referee: ref1, independent and adversarial, 9 December 2026. No library file was edited.
Scratch file: `lean-batching/drafts/scratch_ref1.lean`, checked with
`leancheck lean-batching drafts/scratch_ref1.lean`
(0 errors). Independent Python check: `/tmp/ref1py/rfc.py`, which has its own RFC 6962 tree implementation.
I also ran `scripts/PrintAxioms.lean` through `leancheck`: all 221 `#print axioms` lines report a subset of
{propext, Classical.choice, Quot.sound}, and there is no `sorryAx`. Every `theorem`/`lemma` in the four files under review is
listed in `PrintAxioms.lean`. The oleans in `.lake/build` are newer than the sources (01:39–01:40, against sources at 01:27–01:32).

Scope: `RealOptimum.lean` (thm:batch, cor:bounds for real S, h > 0), `DualCost.lean` (cor:dual),
`CostModel.lean` (def:overhead, regimes R0–R3, prop:throughput, lem:ratio), `Trees.lean`
(thm:unpadded (a)). Paper: `paper/main.tex` lines 86–121, 137–185, 350–357, 425. I do not re-report
the items in `research/paper1-corrections.md`, and I agree with all of them (two refinements in F12).

## 1. Findings

| ID | Severity | Location | Finding | Suggested fix / safer wording |
|---|---|---|---|---|
| F1 | should-fix | main.tex:425; paper1-corrections.md item 7 | The "Machine-checked results" paragraph is now wrong in the *other* direction. It says that only prop:smooth, thm:batch and cor:bounds are formalised, for integer S, h, and that "the other results are not formalised". Wave 1 adds cor:dual, def:overhead, the R0–R3 byte costs, prop:throughput, lem:ratio and thm:unpadded (a). Correction item 7 only covers the real-S, h point. | Extend item 7. Proposed wording: "Theorem 1 and Corollaries 1–2 (real S, h > 0), Definition 1, Proposition 1 (in the fluid model of its proof: a rate is sustainable iff, per unit time, bytes and core-seconds fit B and C), Lemma 1 (with B, C > 0), and part (a) of Theorem thm:unpadded are formalised. Parts (b)–(d) of thm:unpadded, the work-amortisation remarks in R1/R3 and the numerical claims in the text are not." Whether lem:delay belongs in the list depends on `Delay.lean`. That file is outside this review and is not imported by `LeanBatching.lean`. |
| F2 | should-fix | lean-batching/README.md:5 ("for natural S and h"), :110–114 ("Not formalised") | The README contradicts wave 1. It lists thm:unpadded, prop:throughput and lem:ratio as not formalised, says that Theorem 1/Corollary 1 are ℕ-only, and has no tables for the four new files. | Add statement tables for the four files. Move those items out of "Not formalised" and list there what is still open: thm:unpadded (b)–(d), the R1/R3 work clauses, Storage, and the text numerics. |
| F3 | should-fix | Trees.lean:2–3 | The header "part (a), plus the tree facts that parts (b)–(d) need" can be read as saying that (b)–(d) are covered. No Lean statement of (b), (c) or (d) exists anywhere: `grep` finds no min_n b, no minimiser set of b, and no block-monotonicity theorem. | Reword: "part (a). Parts (b)–(d) are NOT formalised; `cpad` here is definitionally `costR` (RealOptimum), which a future proof of (b) will need." |
| F4 | nit | CostModel.lean:8–9, :239–240 | `Sustainable` hard-codes the two inequalities of the paper's proof. It is homogeneous in T₀, so it is equivalent to λ(P+A) ≤ B ∧ λV ≤ C (2-line proof in scratch). `throughput_le` is therefore division algebra over a modelling definition, not an independent check of the model. The header phrase "proved to be the greatest sustainable rate" is true only relative to that definition. | Change the docstring to "…greatest rate sustainable in the fluid model `Sustainable` (the premises of the paper's proof)". The paper should use the same qualifier (F1). |
| F5 | nit | Batching.lean:24 `cost`, RealOptimum.lean:29 `costR`, CostModel.lean:181 `costR2`, Trees.lean:588 `cpad` | There are four copies of c(n). The three real ones are `rfl`-equal (checked), but no named lemma links them. Names also collide: `costR` means "real cost" while `CostModel.costR0..3` means "regime cost", and both `LeanBatching.costR_one` and `LeanBatching.CostModel.costR_one` exist, with different statements. | Add `costR2 = costR`, `cpad = costR` (`rfl`) lemmas, or have CostModel/Trees reuse `costR`. Rename the regime functions, e.g. `costReg0..3`. |
| F6 | nit | RealOptimum.lean:31–32 | The `kstarR` docstring says "`Int.clog 2 r` is the least integer k with r ≤ 2^k". That holds only for r > 0; for r ≤ 0 it is 0 (junk). No theorem depends on this: every use is guarded by `0 ≤ S/h` or `1 < S/h`. | Add "(for r > 0)". |
| F7 | nit | DualCost.lean:76 | `dual_cost_bound` is stated for `Fopt = c(2^{k*})`. The paper's F(S) is min_n c_S(n). The bridge `Fopt_isLeast` exists, but the theorem itself does not mention the minimum. | Add the IsLeast form (proved in scratch as `Ref1.dual_cost_bound_isLeast`, 3 lines: `IsLeast.unique` + `Fopt_isLeast` + `dual_cost_bound_of_nonneg`). |
| F8 | nit | DualCost.lean:119 | `dual_R1` is the bare field identity `(S₁+S₂)/n − S₁/n = S₂/n` over ℝ. It also holds at n = 0, by junk, and it is not tied to the R1 regime definition. | State it as `CostModel.costR1 (S₁+S₂) n − CostModel.costR1 S₁ n = S₂/n` for `n : ℕ`, `1 ≤ n`. |
| F9 | nit | DualCost.lean:113 | `dual_nopt_mono` is about the canonical choice n_opt = 2^{k*}, which matches the paper's definition. A reader may read "the optimal batch size does not decrease" as a statement about the minimiser *sets*. That stronger form is also true for S₂ > 0: in a tie, r₁ = 2^{k+1} < r₂ forces k*(S₁+S₂) ≥ k+1. It is false for S₂ = 0. This is my argument and is not machine-checked. | Optional: add the set version, or keep the paper's wording (n_opt is defined as 2^{k*}). |
| F10 | nit | CostModel.lean:174–184; main.tex:99, 101, 121 | Only the byte costs of R0–R3 are formalised. Not formalised: "v/n plus O(1) hash evaluations" (R1), "t/n plus about two hash evaluations" (R3) and the Storage paragraph (λTθ). | List them as not formalised (README and F1). |
| F11 | nit | main.tex:185 | The text claims (b_CT(200) = 269.03 < c(256) = 269.18; 97 sizes in (128, 256) beat 256; none beats 64) are not in the library. I checked them all (§3), and proved the first in Lean. | Optional: move `ctSplit200`, `sd72`, `sd200`, `bct200`, `cpad256`, `paper_text_claim` from the scratch file into a `Trees` examples section. |
| F12 | nit | paper1-corrections.md (thm:batch item, lem:ratio item) | (a) The location clause fails *exactly* for 0 < r ≤ 1/(2 ln 2) ≈ 0.7213. For 1/(2 ln 2) < r ≤ 1, ⌈log₂ x*⌉ = 0, so n_opt = 1 is in the set. Lean only shows failure for r ≤ 1/2, which is enough for the correction; the exact threshold is my argument and is not machine-checked. (b) For lem:ratio, a cleaner alternative to adding B, C > 0 is the multiplicative form ρ·λ⁽⁰⁾ ≤ λ⁽¹⁾ (`capacity_ratio_mul`, which needs only B, C ≥ 0). | Optional rewording of the two correction items. |

No blockers. I found no Lean statement that is false to the paper, weaker than it without disclosure, vacuous, or true only because of a junk value.

## 2. Clause-by-clause map

E = equivalent, S = stronger than the paper, W = weaker, — = not formalised.

| Paper clause (main.tex line) | Lean | Verdict |
|---|---|---|
| def:overhead A = Σ(σ_j+π_j p_j)+K/μ (90) | `CostModel.Overhead.A`, `A_eq_sum_S`, `A_eq_filter` | E (μ > 0 is built into the structure) |
| π_j ∈ {0,1}, p_j irrelevant when π_j = 0 | `Msg.π : Bool`, `Msg.piR_mem`, `A_congr`, `A_setPk_of_not_pi`, `A_setPk_strictMono_of_pi` | S |
| V = Σ v_j | `Overhead.V` (+ `V_nonneg`, `V_pos`) | E |
| S = σ + πp | `Msg.S` | E |
| R0: S (98) | `costR0` | E (definition) |
| R1: S/n (99) | `costR1`, `costR1_le_costR0` | E; the v/n + O(1) hashes clause — (F10) |
| R2: c(n) (100) | `costR2` (= `costR` = `cpad` by `rfl`) | E |
| R3: S + h⌈log₂n⌉, "more than R0" (101) | `costR3`, `costR0_le_costR3`, `costR0_lt_costR3` (n ≥ 2, h > 0) | E with logged correction; the t/n clause — |
| Storage λTθ (121) | — | — (F10) |
| prop:throughput, receive/verify ≤ min{B/(P+A), C/V} (104–107) | `throughput_le` (P+A > 0, V > 0), `sustainable_iff`, `throughput_isGreatest` (B, C ≥ 0), `not_sustainable_of_neg` | S (also tight), within the fluid model `Sustainable` (F4); hypotheses logged |
| prop:throughput, signer ≤ C_s/Σt_j | `signer_le`, `signer_isGreatest` (T > 0), `Overhead.throughput` | S |
| lem:ratio (113–116) | `capacity_ratio` (B, C > 0, P+A_i > 0, V_i > 0), `capacity_ratio_mul`, `capacity_ratio_sustainable`; counterexamples `capacity_ratio_fails_of_B_eq_zero`, `capacity_ratio_mul_fails_of_neg` | E + logged hypotheses |
| thm:batch: k* = max{0, ⌈log₂r⌉−1} (138) | `kstarR`, `kstarR_eq_max_ceil_logb` (r ≥ 0), `kstarR_le_iff`, `eq_kstarR_iff` | E |
| c attains its min over ℤ≥1 at n_opt | `nopt_isMinimiserR` (S ≥ 0, h > 0) | S |
| unique except r = 2^{k*+1}; then exactly {2^{k*}, 2^{k*+1}} | `isMinimiserR_iff`, `minimisersR_eq`, `minimiserR_unique_iff` | E |
| "i.e. r ≥ 2 is a power of two" | `tieR_iff`, `minimiserR_unique_iff'` (j ∈ ℤ) | E |
| r > 1 ⇒ n_opt the unique power of two in [r/2, r) | `nopt_octave` (no h hypothesis; uniqueness over j ∈ ℤ) | S |
| r > 1 ⇒ n_opt ∈ {2^⌊log₂x*⌋, 2^⌈log₂x*⌉} | `nopt_mem_floor_ceil`; necessity `nopt_not_mem_floor_ceil` | E |
| proof step 1: minimisers are powers of two | `minimiserR_pow_two` (S > 0, any h) | S |
| F(S) = min_n c_S(n) (348) | `Fopt_le`, `Fopt_isLeast` | E |
| ℕ ↔ ℝ consistency | `costR_natCast`, `kstarR_natCast`, `isMinimiserR_natCast`, `nopt_natCast`, `Fopt_natCast` | E |
| cor:bounds t ∈ (1,2] (150) | `tR_mem_Ioc` | E |
| (i) n_opt/x* ∈ [1/(2ln2), 1/ln2) | `corR_ratio` | E (decimals not formalised; see the earlier review) |
| (ii) gap identity | `corR_gap_eq` | E |
| (ii) gap ∈ [0, (1−log₂(e ln2))h] | `corR_gap_nonneg` (no r > 1 needed), `corR_gap_le` (+ equality iff t = 2) | S |
| (ii) 1−log₂(e ln2) < 0.0861 | `one_sub_logb_lt`, `epsDual_lt` | E |
| (ii) h(log₂r+log₂(e ln2)) ≤ c* ≤ h(log₂r+1), equality iff power of two | `FoptR_bounds`, `FoptR_eq_upper_iff`, `corR_gap_eq_iff_pow` | E |
| (iii) c(1)/c* ≥ r/(log₂r+1) | `corR_gain` (denominators provably > 0) | E |
| cor:dual main bound, ε < 0.0861 (350–353) | `dual_cost_bound` (paper's hypotheses), `dual_cost_bound_of_nonneg` (S₂ ≥ 0), `dual_cost_bound_of_lt`; necessity `dual_cost_bound_fails` | E / S; stated for `Fopt` (F7) |
| n_opt(S₁+S₂) ≥ n_opt(S₁) | `dual_nopt_mono` (h > 0, S₂ ≥ 0) | S (canonical n_opt; F9) |
| R1: anchor costs S₂/n | `dual_R1` (+ `dual_R2_fixed`) | E (trivial identity; F8) |
| thm:unpadded (a) Σd_i = (d+1)n − 2^d for the complete tree (174) | `sumDepth_completeTree`, `_int`; for any full tree with close depths: `sumDepth_of_isFull_of_close`; `close_needs_full` | E (needs "full", already logged) |
| (a) b(n) = (S − h2^d)/n + h(d+1) | `bcomplete_eq` (any real S, h; n ≥ 1) | E |
| (a) every binary tree: b(n) ≤ b_T(n) | `bcomplete_le_bT` (h ≥ 0), `sumDepth_completeTree_le`, `clog_bound_le_sumDepth` | S (unary nodes allowed) |
| (a) depth ≤ d ⇒ b_T(n) ≤ c(n), incl. RFC 6962 | `bT_le_cpad`, `bT_le_of_height_le`, `bct_le_cpad`, `height_ctTree`, `ctSplit_isGreatest` | E |
| (a) b(2^d) = b_CT(2^d) = c(2^d) | `bcomplete_bct_cpad_pow` (no hypotheses) | E |
| (b) min b = min b_CT = min c = c(n_opt) | — | — (F3) |
| (c) minimisers of b | — | — (F3) |
| (d) b(n) < b(2^d) strictly between powers above r | — | — (F3) |
| worst-case record still has ⌈log₂n⌉ path nodes (185) | `exists_depth_ge_clog`, `clog_mem_depths_ctTree` | E |
| text numerics (185) | not in the library; scratch proofs and evals | see §3 |

## 3. Definition checks and spot checks (scratch_ref1.lean unless noted)

**Definitions**
- `Nat.clog 2 n = ⌈log₂ n⌉` for every n is proved (`Ref1.clog_eq_ceil_logb`, via `Real.ceil_logb_natCast` + `Int.clog_natCast`). `#eval` for n = 0..9 gives [0,0,1,2,2,3,3,3,3,4].
- `costR S h n = CostModel.costR2 S h n = BTree.cpad S h n` by `rfl`. Agreement with the ℚ `cost` on naturals is `costR_natCast`.
- `kstarR` at r ≤ 1, exact powers of two, non-integer and irrational r. The minimiser set is proved in each case:
  - r = 1 (32/32): {1}
  - r = 2 (64/32): {1, 2}
  - r = 4 (128/32): {2, 4}
  - r = 1.5: {1}
  - r = π (S = 32π): {2}
- The minimiser predicate ranges over n ≥ 1, and the guard is needed: `costR 3373 32 0 = 0`.
- `ctSplit` for m = 2..10 gives [1,2,2,4,4,4,4,8,8], the largest power of two strictly below m (also `ctSplit_isGreatest`).
- `depths (ctTree 7)` = [3,3,3,3,3,3,2]. This matches the 7-leaf example of RFC 6962 §2.1.3, where d6 hangs at depth 2.
- The independent Python RFC 6962 implementation agrees on height = ⌈log₂ n⌉ and on b ≤ b_CT ≤ c for n ≤ 2999.
- `completeTree` is full and its depths lie in {d−1, d}. Examples: `depths (completeTree 6)` = [3,3,2,3,3,2], and `sumDepth (completeTree 200)` = 1544 = 9·200 − 256.
- `#eval` for n = 1..600 confirms the identity Σd + 2^d = (d+1)n, Σd(complete) ≤ Σd(CT) ≤ n·d, height(CT) = d and leaves(CT) = n.
- `Sustainable B C P A V λ ↔ λ(P+A) ≤ B ∧ λV ≤ C` (given λ ≥ 0) is proved in scratch (F4).

**Numbers**
- S = 3373, h = 32. These facts are proved:
  - `kstarR` = 6 and `nopt` = 64
  - `Fopt` = 15661/64 = 244.703125, so 244.7 < c* < 244.71
  - the minimiser set is exactly {64}
  - the location instance holds (x* ≈ 73.06, log₂ x* ≈ 6.19, so the set is {64, 128})
- c(1)/c* = 13.78, matching `\HoneRtwoGain` = 13.8. 32ε = 2.754 < 2.8 B.
- cor:dual instance with S₁ = 3373, S₂ = 7856, h = 32 elaborates, so the hypotheses are satisfiable.
- "200-leaf RFC 6962 tree costs 269.03 B < c(256) = 269.18 B": **proved in Lean**.
  - `sumDepth (ctTree 200) = 1576` (`Ref1.sd200`, via ctSplit 200 = 128 and ctSplit 72 = 64)
  - `bct 3373 32 200 = 269.025`
  - `cpad 3373 32 256 = 68909/256 = 269.1758`
  - `Ref1.paper_text_claim : bct 3373 32 200 < cpad 3373 32 256`
- "97 of the sizes between 128 and 256 beat 256": `#eval` gives 97, and Python gives 97 (the sizes are 144..255). For information: 127 of them beat 256 with complete trees.
- "None of them beats n_opt = 64": `#eval` gives 0 sizes in 129..255 with b_CT ≤ 15661/64. Python's minimum over n ≤ 4096 of b_CT is 15661/64, at n = 64.

**Axioms**
- The full `scripts/PrintAxioms.lean` run (221 lines) shows only standard axioms. Some Trees lemmas use only `[propext]` or `[propext, Quot.sound]`.
- Sample in scratch, all `[propext, Classical.choice, Quot.sound]`:
  - RealOptimum: `nopt_isMinimiserR`, `isMinimiserR_iff`, `minimiserR_unique_iff'`, `nopt_octave`, `nopt_mem_floor_ceil`, `corR_gap_le`, `FoptR_bounds`, `FoptR_eq_upper_iff`, `corR_gain`, `kstarR_eq_max_ceil_logb`
  - DualCost: `dual_cost_bound`, `dual_nopt_mono`, `epsDual_lt`
  - CostModel: `throughput_isGreatest`, `Overhead.throughput`, `capacity_ratio`, `costR0_lt_costR3`
  - Trees: `sumDepth_completeTree_int`, `bcomplete_eq`, `bcomplete_le_bT`, `bct_le_cpad`, `bcomplete_bct_cpad_pow`, `ctSplit_isGreatest`, `height_ctTree`, `sumDepth_of_isFull_of_close`
  - Referee lemmas: `clog_eq_ceil_logb`, `set3373`, `set_pi`, `paper_text_claim`, `dual_cost_bound_isLeast`

**Vacuity and junk**
- Every hypothesis family is satisfiable. The witnesses are:
  - the instances above (3373/32; S₁ = 3373, S₂ = 7856)
  - `exampleOverhead_hyps`
  - `throughput_isGreatest`, which gives membership
  - any n ≥ 1 for the tree results
- Junk values are always guarded:
  - n = 0 is excluded by `1 ≤ n` or by `leaves t = n`.
  - h = 0 makes S/0 = 0, so `kstarR` = 0. This is excluded by `0 < h` or `1 < S/h`, and `tieR_iff` is consistent at h = 0.
  - Real division by P+A, V or λ⁽⁰⁾ is guarded by positivity hypotheses.
  - `Int.toNat` is exactly max{0, ·}.
  - `corR_gain` has denominators that are proved positive.

## 4. Verdict

**Accept with minor revisions; no blockers.** Every paper clause in scope has a Lean theorem that is equivalent to it or stronger:
- Theorem 1 and Corollaries 1–2 now hold for real S, h, including irrational r.
- The trees are full and RFC-exact.
- The minimiser predicates range over n ≥ 1, with nothing true only through junk values.

The only clauses formalised in a weaker form are the hypotheses already logged in `paper1-corrections.md`. What remains is documentation:
- the paper paragraph main.tex:425 and the README must describe the new coverage accurately (F1, F2);
- Trees.lean must not suggest that thm:unpadded (b)–(d) are covered (F3);
- prop:throughput should be described as checked "in the fluid model of its proof" (F4).

Fix F1–F3 before the paper cites the formalisation.
