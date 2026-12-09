/-
  Corollary 2 of paper 1 (`cor:dual`, cost of dual anchoring), for real
  `S₁, S₂ > 0`, `h > 0` with `S₁/h > 1`.

  `F(S) = min_{n ≥ 1} c_S(n)` is `Fopt S h` (see `Fopt_isLeast` in
  `RealOptimum.lean`) and `ε = 1 − log₂(e ln 2)` is `epsDual`.
  * `dual_cost_bound`: `|F(S₁+S₂) − F(S₁) − h log₂(1 + S₂/S₁)| ≤ ε h`;
    `dual_cost_bound_of_lt` proves it under the weaker hypotheses
    `S₁/h > 1`, `(S₁+S₂)/h > 1` (so `S₂ ≥ 0`, or even `S₂ > h − S₁`, suffices);
    `dual_cost_bound_fails` shows that `S₁/h > 1` cannot be dropped.
  * `epsDual_lt`: `ε < 0.0861` (and `epsDual_pos`: `ε > 0`).
  * `dual_nopt_mono`: `n_opt(S₁+S₂) ≥ n_opt(S₁)` (needs only `S₂ ≥ 0`, `h > 0`).
  * `dual_R1`: in regime R1 the anchor costs exactly `S₂/n` per record.
-/
import LeanBatching.RealOptimum

namespace LeanBatching

open Real

/-- The constant `ε = 1 − log₂(e ln 2)` of Corollary 2. -/
noncomputable def epsDual : ℝ := 1 - Real.logb 2 (Real.exp 1 * Real.log 2)

/-- **Corollary 2 (`cor:dual`), constant.** `ε = 1 − log₂(e ln 2) < 0.0861`. -/
theorem epsDual_lt : epsDual < 0.0861 := one_sub_logb_lt

/-- `ε > 0` (equivalently `e ln 2 < 2`). -/
theorem epsDual_pos : 0 < epsDual := by
  unfold epsDual
  have hl := zero_lt_log_two
  have he := Real.exp_one_lt_d9
  have hl2 := Real.log_two_lt_d9
  have hepos := Real.exp_pos 1
  have hpos : 0 < Real.exp 1 * Real.log 2 := by positivity
  have hlt : Real.exp 1 * Real.log 2 < 2 := by nlinarith
  have : Real.logb 2 (Real.exp 1 * Real.log 2) < 1 := by
    rw [Real.logb_lt_iff_lt_rpow one_lt_two hpos, Real.rpow_one]; exact hlt
  linarith

/-- `log₂((S₁+S₂)/h) = log₂(S₁/h) + log₂(1 + S₂/S₁)`. -/
lemma logb_sum_div {S₁ S₂ h : ℝ} (hS₁ : 0 < S₁) (hh : 0 < h) (hsum : 0 < S₁ + S₂) :
    Real.logb 2 ((S₁ + S₂) / h) = Real.logb 2 (S₁ / h) + Real.logb 2 (1 + S₂ / S₁) := by
  have e : 1 + S₂ / S₁ = (S₁ + S₂) / S₁ := by field_simp
  have h1 : 0 < 1 + S₂ / S₁ := by rw [e]; positivity
  rw [← Real.logb_mul (div_pos hS₁ hh).ne' h1.ne', e]
  congr 1
  field_simp

/-- **Corollary 2 (`cor:dual`), main bound, general form.** For `h > 0`, `S₁/h > 1` and
`(S₁+S₂)/h > 1` (no sign condition on `S₂`),
`|F(S₁+S₂) − F(S₁) − h log₂(1 + S₂/S₁)| ≤ ε h`. -/
theorem dual_cost_bound_of_lt {S₁ S₂ h : ℝ} (hh : 0 < h) (h1 : 1 < S₁ / h)
    (h2 : 1 < (S₁ + S₂) / h) :
    |Fopt (S₁ + S₂) h - Fopt S₁ h - h * Real.logb 2 (1 + S₂ / S₁)| ≤ epsDual * h := by
  have hS₁ := pos_of_one_lt_div hh h1
  have hS := pos_of_one_lt_div hh h2
  obtain ⟨lo1, up1⟩ := FoptR_bounds hh h1
  obtain ⟨lo2, up2⟩ := FoptR_bounds hh h2
  rw [logb_sum_div hS₁ hh hS] at lo2 up2
  rw [abs_le]
  unfold epsDual
  constructor <;> linarith

/-- **Corollary 2 (`cor:dual`), main bound, with `S₂ ≥ 0`.** -/
theorem dual_cost_bound_of_nonneg {S₁ S₂ h : ℝ} (hS₂ : 0 ≤ S₂) (hh : 0 < h)
    (hr : 1 < S₁ / h) :
    |Fopt (S₁ + S₂) h - Fopt S₁ h - h * Real.logb 2 (1 + S₂ / S₁)| ≤ epsDual * h := by
  refine dual_cost_bound_of_lt hh hr ?_
  have : S₁ / h ≤ (S₁ + S₂) / h := div_le_div_of_nonneg_right (by linarith) hh.le
  linarith

/-- **Corollary 2 (`cor:dual`), main bound, as in the paper.** Let `S₁, S₂ > 0`,
`h > 0`, `S₁/h > 1` and `ε = 1 − log₂(e ln 2)`. Then
`|F(S₁+S₂) − F(S₁) − h log₂(1 + S₂/S₁)| ≤ ε h`, and `ε < 0.0861`.
(`S₁ > 0` follows from `h > 0`, `S₁/h > 1`, and `S₂ ≥ 0` suffices.) -/
theorem dual_cost_bound {S₁ S₂ h : ℝ} (_hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hh : 0 < h)
    (hr : 1 < S₁ / h) :
    |Fopt (S₁ + S₂) h - Fopt S₁ h - h * Real.logb 2 (1 + S₂ / S₁)| ≤ epsDual * h ∧
      epsDual < 0.0861 :=
  ⟨dual_cost_bound_of_nonneg hS₂.le hh hr, epsDual_lt⟩

/-- The hypothesis `S₁/h > 1` of Corollary 2 cannot be dropped: for `h = 4`, `S₁ = 1`,
`S₂ = 7` (so `S₁/h = 1/4`), `|F(8) − F(1) − 4 log₂ 8| = 5 > 4ε`. -/
theorem dual_cost_bound_fails :
    epsDual * 4 < |Fopt (1 + 7) 4 - Fopt 1 4 - 4 * Real.logb 2 (1 + 7 / 1)| := by
  have hk1 : kstarR 1 4 = 0 := kstarR_eq_zero_of_le (by norm_num)
  have hk8 : kstarR (1 + 7) 4 = 0 := by
    symm
    rw [eq_kstarR_iff (by norm_num)]
    norm_num
  have hF1 : Fopt 1 4 = 1 := by rw [Fopt_eq, hk1]; norm_num
  have hF8 : Fopt (1 + 7) 4 = 8 := by rw [Fopt_eq, hk8]; norm_num
  have hlog : Real.logb 2 (1 + 7 / 1 : ℝ) = 3 := by
    rw [show (1 + 7 / 1 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [hF1, hF8, hlog]
  have := epsDual_lt
  rw [show (8 : ℝ) - 1 - 4 * 3 = -5 by norm_num, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  linarith

/-- `k*` is monotone in `S` (for fixed `h > 0`, every real `S ≤ S'`). -/
theorem kstarR_mono {S S' h : ℝ} (hh : 0 < h) (hSS : S ≤ S') : kstarR S h ≤ kstarR S' h := by
  rw [kstarR_le_iff]
  exact (div_le_div_of_nonneg_right hSS hh.le).trans (kstarR_spec_hi S' h)

/-- `n_opt` is monotone in `S` (for fixed `h > 0`). -/
theorem nopt_mono {S S' h : ℝ} (hh : 0 < h) (hSS : S ≤ S') : nopt S h ≤ nopt S' h :=
  Nat.pow_le_pow_right (by norm_num) (kstarR_mono hh hSS)

/-- **Corollary 2 (`cor:dual`), monotonicity.** `n_opt(S₁+S₂) ≥ n_opt(S₁)`
(needs only `h > 0` and `S₂ ≥ 0`). -/
theorem dual_nopt_mono {S₁ S₂ h : ℝ} (hh : 0 < h) (hS₂ : 0 ≤ S₂) :
    nopt S₁ h ≤ nopt (S₁ + S₂) h :=
  nopt_mono hh (by linarith)

/-- **Corollary 2 (`cor:dual`), R1 statement.** In regime R1 (per-record cost `S/n`)
the anchor costs exactly `(S₁+S₂)/n − S₁/n = S₂/n` bytes per record. -/
theorem dual_R1 (S₁ S₂ n : ℝ) : (S₁ + S₂) / n - S₁ / n = S₂ / n := by
  rw [add_div]
  ring

/-- At a fixed batch size `n` in regime R2 the anchor also costs exactly `S₂/n`
per record: the shared authentication path is paid once. -/
theorem dual_R2_fixed (S₁ S₂ h : ℝ) (n : ℕ) :
    costR (S₁ + S₂) h n - costR S₁ h n = S₂ / n := by
  unfold costR
  rw [add_div]
  ring

end LeanBatching
