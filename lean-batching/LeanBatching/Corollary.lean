/-
  Corollary 1 of the paper (quality of the optimum), over ℝ.

  For natural `S`, `h` with `0 < h < S` (so `r = S/h > 1`), `c* = c(2^{k*})`
  (the ℚ-valued `cost`, cast to ℝ) and `t = r / 2^{k*} ∈ (1, 2]`:
  (i)   2^{k*}/x* ∈ [1/(2 ln 2), 1/ln 2);
  (ii)  c* − f(x*) = h(t − log₂ t − log₂(e ln 2)) ∈ [0, (1 − log₂(e ln 2))h],
        with equality on the right iff t = 2, and 1 − log₂(e ln 2) < 0.0861;
        consequently h(log₂ r + log₂(e ln 2)) ≤ c* ≤ h(log₂ r + 1), with
        equality on the right iff r is a power of two;
  (iii) c(1)/c* ≥ r/(log₂ r + 1).
-/
import LeanBatching.Relaxation

namespace LeanBatching

open Real

/-- The optimal per-record cost `c* = c(2^{k*})`, in `ℚ`. -/
def cstar (S h : ℕ) : ℚ := cost S h (2 ^ kstar S h)

/-- The ℚ-valued cost, cast to ℝ. -/
lemma cost_cast (S h n : ℕ) :
    ((cost S h n : ℚ) : ℝ) = (S : ℝ) / n + h * (Nat.clog 2 n : ℝ) := by
  unfold cost
  push_cast
  ring

lemma cstar_cast (S h : ℕ) :
    ((cstar S h : ℚ) : ℝ) = (S : ℝ) / 2 ^ kstar S h + h * kstar S h := by
  unfold cstar
  rw [cost_pow]
  push_cast
  ring

/-- On powers of two the relaxation agrees with the padded cost:
`f(2^k) = S/2^k + h·k = c(2^k)`. -/
lemma frel_two_pow (S h : ℝ) (k : ℕ) : frel S h (2 ^ k) = S / 2 ^ k + h * k := by
  unfold frel
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]
  ring

lemma frel_two_pow_kstar (S h : ℕ) :
    frel S h (2 ^ kstar S h) = ((cstar S h : ℚ) : ℝ) := by
  rw [frel_two_pow, cstar_cast]

/-! ### Basic facts in ℝ for `r > 1` -/

section
variable {S h : ℕ}

lemma real_kstar_bounds (hh : 0 < h) (hhS : h < S) :
    (2 : ℝ) ^ kstar S h < (S : ℝ) / h ∧ (S : ℝ) / h ≤ 2 * 2 ^ kstar S h := by
  obtain ⟨hlo, hhi⟩ := kstar_bounds hh hhS
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  constructor
  · rw [lt_div_iff₀ hhr]; exact_mod_cast hlo
  · rw [div_le_iff₀ hhr, ← pow_succ']; exact_mod_cast hhi

/-- `t = r / 2^{k*} ∈ (1, 2]`. -/
theorem t_mem_Ioc (hh : 0 < h) (hhS : h < S) :
    1 < (S : ℝ) / h / 2 ^ kstar S h ∧ (S : ℝ) / h / 2 ^ kstar S h ≤ 2 := by
  obtain ⟨h1, h2⟩ := real_kstar_bounds hh hhS
  have hp : (0 : ℝ) < 2 ^ kstar S h := by positivity
  constructor
  · rw [one_lt_div hp]; exact h1
  · rw [div_le_iff₀ hp]; linarith

/-- `t = 2` iff `S = 2^(k*+1)·h`, the tie case of Theorem 1. -/
lemma t_eq_two_iff (hh : 0 < h) :
    (S : ℝ) / h / 2 ^ kstar S h = 2 ↔ S = 2 ^ (kstar S h + 1) * h := by
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hp : (0 : ℝ) < 2 ^ kstar S h := by positivity
  rw [div_eq_iff hp.ne', div_eq_iff hhr.ne', ← pow_succ']
  constructor
  · intro h1; exact_mod_cast h1
  · intro h1; exact_mod_cast h1

/-- For `r > 1`, "`r` is a power of two" (with an integer exponent) is the tie
case `S = 2^(k*+1)·h`. -/
lemma pow_two_iff_tie (hh : 0 < h) (hhS : h < S) :
    (∃ j : ℤ, (S : ℝ) / h = 2 ^ j) ↔ S = 2 ^ (kstar S h + 1) * h := by
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  constructor
  · rintro ⟨j, hj⟩
    have hr1 : (1 : ℝ) < (S : ℝ) / h := by
      rw [one_lt_div hhr]; exact_mod_cast hhS
    have hj0 : 0 < j := by
      have : (2 : ℝ) ^ (0 : ℤ) < 2 ^ j := by rw [← hj]; simpa using hr1
      exact (zpow_lt_zpow_iff_right₀ (by norm_num)).mp this
    have hjn : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0.le
    have hr : (S : ℝ) / h = 2 ^ j.toNat := by rw [hj, ← zpow_natCast, hjn]
    rw [div_eq_iff hhr.ne'] at hr
    have hS : S = 2 ^ j.toNat * h := by exact_mod_cast hr
    exact (tie_iff hh).mpr ⟨j.toNat, by omega, hS⟩
  · intro hS
    refine ⟨(kstar S h + 1 : ℕ), ?_⟩
    rw [zpow_natCast, div_eq_iff hhr.ne']
    exact_mod_cast hS

/-- `log₂ r = k* + log₂ t` and `S / 2^{k*} = h·t`. -/
lemma logb_r_eq (hh : 0 < h) (hhS : h < S) :
    Real.logb 2 ((S : ℝ) / h) = Real.logb 2 ((S : ℝ) / h / 2 ^ kstar S h) + kstar S h := by
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hSr : (0 : ℝ) < S := by exact_mod_cast (lt_trans hh hhS)
  have hp : (0 : ℝ) < 2 ^ kstar S h := by positivity
  rw [Real.logb_div (by positivity) hp.ne', Real.logb_pow, Real.logb_self_eq_one one_lt_two]
  ring

/-! ### (i) -/

/-- **Corollary 1 (i).** If `r > 1`, then `2^{k*} / x* ∈ [1/(2 ln 2), 1/ln 2)`. -/
theorem cor_ratio (hh : 0 < h) (hhS : h < S) :
    1 / (2 * Real.log 2) ≤ 2 ^ kstar S h / xstar S h ∧
      2 ^ kstar S h / xstar S h < 1 / Real.log 2 := by
  obtain ⟨h1, h2⟩ := real_kstar_bounds hh hhS
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hSr : (0 : ℝ) < S := by exact_mod_cast (lt_trans hh hhS)
  have hxs := xstar_pos hSr hhr
  have hl := zero_lt_log_two
  have hp : (0 : ℝ) < 2 ^ kstar S h := by positivity
  constructor
  · rw [div_le_div_iff₀ (by positivity) hxs]
    unfold xstar
    nlinarith
  · rw [div_lt_div_iff₀ hxs hl]
    unfold xstar
    nlinarith

/-! ### (ii) -/

/-- `t − log₂ t < 1` for `1 < t < 2`, by strict concavity of `log`. -/
lemma sub_logb_lt_one {t : ℝ} (h1 : 1 < t) (h2 : t < 2) : t - Real.logb 2 t < 1 := by
  have hc := strictConcaveOn_log_Ioi.2 (show (1 : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr one_pos)
    (show (2 : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr two_pos) (by norm_num : (1 : ℝ) ≠ 2)
    (show 0 < 2 - t by linarith) (show 0 < t - 1 by linarith) (by ring : (2 - t) + (t - 1) = 1)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.log_one,
    show (2 - t) * (1 : ℝ) + (t - 1) * 2 = t by ring] at hc
  have hl := zero_lt_log_two
  have : t - 1 < Real.log t / Real.log 2 := by
    rw [lt_div_iff₀ hl]; linarith
  unfold Real.logb
  linarith

/-- `t − log₂ t ≤ 1` on `(1, 2]`, with equality iff `t = 2`. -/
lemma sub_logb_le_one {t : ℝ} (h1 : 1 < t) (h2 : t ≤ 2) :
    t - Real.logb 2 t ≤ 1 ∧ (t - Real.logb 2 t = 1 ↔ t = 2) := by
  rcases h2.lt_or_eq with h2 | rfl
  · have := sub_logb_lt_one h1 h2
    exact ⟨this.le, ⟨fun h => absurd h this.ne, fun h => absurd h h2.ne⟩⟩
  · rw [Real.logb_self_eq_one one_lt_two]
    norm_num

/-- **Corollary 1 (ii), identity.** If `r > 1`, then
`c* − f(x*) = h·(t − log₂ t − log₂(e ln 2))` with `t = r / 2^{k*}`. -/
theorem cor_gap_eq (hh : 0 < h) (hhS : h < S) :
    ((cstar S h : ℚ) : ℝ) - frel S h (xstar S h) =
      h * ((S : ℝ) / h / 2 ^ kstar S h - Real.logb 2 ((S : ℝ) / h / 2 ^ kstar S h) -
        Real.logb 2 (Real.exp 1 * Real.log 2)) := by
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hSr : (0 : ℝ) < S := by exact_mod_cast (lt_trans hh hhS)
  have hp : (0 : ℝ) < 2 ^ kstar S h := by positivity
  rw [cstar_cast, frel_xstar hSr hhr, logb_r_eq hh hhS]
  have e : (S : ℝ) / 2 ^ kstar S h = h * ((S : ℝ) / h / 2 ^ kstar S h) := by
    field_simp
  rw [e]
  ring

/-- **Corollary 1 (ii), lower bound.** `0 ≤ c* − f(x*)` (for any `S, h > 0`). -/
theorem cor_gap_nonneg (hh : 0 < h) (hS : 0 < S) :
    0 ≤ ((cstar S h : ℚ) : ℝ) - frel S h (xstar S h) := by
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have := frel_xstar_le hSr hhr (x := 2 ^ kstar S h) (by positivity)
  rw [frel_two_pow_kstar] at this
  linarith

/-- **Corollary 1 (ii), upper bound.** If `r > 1`, then
`c* − f(x*) ≤ (1 − log₂(e ln 2))·h`, with equality iff `t = 2`. -/
theorem cor_gap_le (hh : 0 < h) (hhS : h < S) :
    ((cstar S h : ℚ) : ℝ) - frel S h (xstar S h) ≤
        (1 - Real.logb 2 (Real.exp 1 * Real.log 2)) * h ∧
      (((cstar S h : ℚ) : ℝ) - frel S h (xstar S h) =
          (1 - Real.logb 2 (Real.exp 1 * Real.log 2)) * h ↔
        (S : ℝ) / h / 2 ^ kstar S h = 2) := by
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  obtain ⟨ht1, ht2⟩ := t_mem_Ioc hh hhS
  obtain ⟨hle, hiff⟩ := sub_logb_le_one ht1 ht2
  rw [cor_gap_eq hh hhS]
  set t := (S : ℝ) / h / 2 ^ kstar S h
  set B := Real.logb 2 (Real.exp 1 * Real.log 2)
  refine ⟨by nlinarith, ?_⟩
  rw [← hiff]
  constructor
  · intro heq
    have : (h : ℝ) * (t - Real.logb 2 t - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hhr.ne'
    · linarith
  · intro heq
    rw [show t - Real.logb 2 t - B = (t - Real.logb 2 t) - B by ring, heq]
    ring

/-- The equality case `t = 2` of `cor_gap_le` is the tie case of Theorem 1, i.e.
`r` is a power of two. -/
theorem cor_gap_eq_iff_tie (hh : 0 < h) (hhS : h < S) :
    ((cstar S h : ℚ) : ℝ) - frel S h (xstar S h) =
        (1 - Real.logb 2 (Real.exp 1 * Real.log 2)) * h ↔
      S = 2 ^ (kstar S h + 1) * h := by
  rw [(cor_gap_le hh hhS).2, t_eq_two_iff hh]

/-- **Corollary 1 (ii), consequence.** If `r > 1`, then
`h(log₂ r + log₂(e ln 2)) ≤ c* ≤ h(log₂ r + 1)`. -/
theorem cstar_bounds (hh : 0 < h) (hhS : h < S) :
    h * (Real.logb 2 ((S : ℝ) / h) + Real.logb 2 (Real.exp 1 * Real.log 2)) ≤
        ((cstar S h : ℚ) : ℝ) ∧
      ((cstar S h : ℚ) : ℝ) ≤ h * (Real.logb 2 ((S : ℝ) / h) + 1) := by
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hSr : (0 : ℝ) < S := by exact_mod_cast (lt_trans hh hhS)
  constructor
  · have := cor_gap_nonneg hh (lt_trans hh hhS)
    rw [frel_xstar hSr hhr] at this
    linarith
  · obtain ⟨ht1, ht2⟩ := t_mem_Ioc hh hhS
    obtain ⟨hle, -⟩ := sub_logb_le_one ht1 ht2
    have e := cor_gap_eq hh hhS
    rw [frel_xstar hSr hhr, logb_r_eq hh hhS] at e
    rw [logb_r_eq hh hhS]
    nlinarith

/-- **Corollary 1 (ii), equality case.** If `r > 1`, then `c* = h(log₂ r + 1)` iff
`r` is a power of two. -/
theorem cstar_eq_upper_iff (hh : 0 < h) (hhS : h < S) :
    ((cstar S h : ℚ) : ℝ) = h * (Real.logb 2 ((S : ℝ) / h) + 1) ↔
      ∃ j : ℤ, (S : ℝ) / h = 2 ^ j := by
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hSr : (0 : ℝ) < S := by exact_mod_cast (lt_trans hh hhS)
  rw [pow_two_iff_tie hh hhS, ← cor_gap_eq_iff_tie hh hhS, frel_xstar hSr hhr]
  constructor
  · intro h1; rw [h1]; ring
  · intro h1; linarith

/-- **Corollary 1 (ii), numerical constant.** `1 − log₂(e ln 2) < 0.0861`. -/
theorem one_sub_logb_lt : 1 - Real.logb 2 (Real.exp 1 * Real.log 2) < 0.0861 := by
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hl := zero_lt_log_two
  -- exp(0.36653) > 1.4427 from the degree-5 Taylor polynomial
  have hexp : (1.4427 : ℝ) < Real.exp 0.36653 := by
    have := Real.sum_le_exp_of_nonneg (x := 0.36653) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  -- hence log(0.6931471803) > -0.36653
  have hlog : (-0.36653 : ℝ) < Real.log 0.6931471803 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num), Real.exp_neg,
      inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have : (0.6931471803 : ℝ)⁻¹ < 1.4427 := by norm_num
    linarith
  have hloglog : (-0.36653 : ℝ) < Real.log (Real.log 2) :=
    hlog.trans (Real.log_lt_log (by norm_num) hl1)
  unfold Real.logb
  rw [Real.log_mul (Real.exp_pos 1).ne' hl.ne', Real.log_exp]
  have : (0.9139 : ℝ) < (1 + Real.log (Real.log 2)) / Real.log 2 := by
    rw [lt_div_iff₀ hl]
    nlinarith
  linarith

/-! ### (iii) -/

lemma cost_one (S h : ℕ) : cost S h 1 = S := by
  unfold cost
  simp

/-- **Corollary 1 (iii), batching gain.** If `r > 1`, then
`c(1) / c* ≥ r / (log₂ r + 1)`. -/
theorem cor_gain (hh : 0 < h) (hhS : h < S) :
    (S : ℝ) / h / (Real.logb 2 ((S : ℝ) / h) + 1) ≤
      ((cost S h 1 : ℚ) : ℝ) / ((cstar S h : ℚ) : ℝ) := by
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hSr : (0 : ℝ) < S := by exact_mod_cast (lt_trans hh hhS)
  have hr1 : (1 : ℝ) < (S : ℝ) / h := by
    rw [one_lt_div hhr]; exact_mod_cast hhS
  have hL : 0 < Real.logb 2 ((S : ℝ) / h) := Real.logb_pos one_lt_two hr1
  have hcpos : (0 : ℝ) < ((cstar S h : ℚ) : ℝ) := by
    rw [cstar_cast]; positivity
  obtain ⟨-, hup⟩ := cstar_bounds hh hhS
  rw [cost_one, Rat.cast_natCast, div_div]
  exact div_le_div_of_nonneg_left hSr.le hcpos hup

end

end LeanBatching
