/-
  Proposition `prop:smooth` of the paper (continuous relaxation) and the location clause of
  Theorem `thm:batch`, over ℝ.

  f(x) = S/x + h·log₂ x on (0, ∞), with S, h > 0 and r = S/h, has the unique
  global minimiser x* = r·ln 2, with f(x*) = h(log₂ r + log₂(e·ln 2)); over the
  integers n ≥ 1 it is minimised at ⌊x*⌋ or ⌈x*⌉ (at n = 1 if x* < 1).
  For natural S, h with r > 1, 2^{k*} ∈ {2^⌊log₂ x*⌋, 2^⌈log₂ x*⌉}.
-/
import LeanBatching.Optimum

namespace LeanBatching

open Real

/-- The continuous relaxation `f(x) = S/x + h·log₂ x`. -/
noncomputable def frel (S h x : ℝ) : ℝ := S / x + h * Real.logb 2 x

/-- The continuous minimiser `x* = r·ln 2`, `r = S/h`. -/
noncomputable def xstar (S h : ℝ) : ℝ := S / h * Real.log 2

lemma zero_lt_log_two : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two

lemma xstar_pos {S h : ℝ} (hS : 0 < S) (hh : 0 < h) : 0 < xstar S h := by
  unfold xstar
  have := zero_lt_log_two
  positivity

/-- `f(x) = (h / ln 2)·(x*/x + ln x)`. -/
lemma frel_eq {S h : ℝ} (hh : 0 < h) (x : ℝ) :
    frel S h x = h / Real.log 2 * (xstar S h / x + Real.log x) := by
  have hl := zero_lt_log_two
  unfold frel xstar Real.logb
  field_simp

/-- `f(x) − f(x*) = (h / ln 2)·(u − 1 − ln u)` with `u = x*/x`. -/
lemma frel_sub_frel_xstar {S h x : ℝ} (hS : 0 < S) (hh : 0 < h) (hx : 0 < x) :
    frel S h x - frel S h (xstar S h) =
      h / Real.log 2 * (xstar S h / x - 1 - Real.log (xstar S h / x)) := by
  have hxs := xstar_pos hS hh
  rw [frel_eq hh, frel_eq hh, div_self hxs.ne', Real.log_div hxs.ne' hx.ne']
  ring

/-- **Proposition `prop:smooth` (strict minimum).** For `S, h > 0` and `x > 0`, `x ≠ x*`,
we have `f(x*) < f(x)`. -/
theorem frel_xstar_lt {S h x : ℝ} (hS : 0 < S) (hh : 0 < h) (hx : 0 < x)
    (hne : x ≠ xstar S h) : frel S h (xstar S h) < frel S h x := by
  have hxs := xstar_pos hS hh
  have hu : 0 < xstar S h / x := div_pos hxs hx
  have hu1 : xstar S h / x ≠ 1 := by
    intro h1
    rw [div_eq_one_iff_eq hx.ne'] at h1
    exact hne h1.symm
  have hlog := Real.log_lt_sub_one_of_pos hu hu1
  have hc : 0 < h / Real.log 2 := div_pos hh zero_lt_log_two
  have := frel_sub_frel_xstar hS hh hx
  have : 0 < h / Real.log 2 * (xstar S h / x - 1 - Real.log (xstar S h / x)) :=
    mul_pos hc (by linarith)
  linarith

/-- `f(x*) ≤ f(x)` for every `x > 0`. -/
theorem frel_xstar_le {S h x : ℝ} (hS : 0 < S) (hh : 0 < h) (hx : 0 < x) :
    frel S h (xstar S h) ≤ frel S h x := by
  rcases eq_or_ne x (xstar S h) with rfl | hne
  · exact le_rfl
  · exact (frel_xstar_lt hS hh hx hne).le

/-- **Proposition `prop:smooth` (unique global minimiser).** For `S, h > 0`, `x* = r·ln 2`
lies in `(0, ∞)`, minimises `f` on `(0, ∞)`, and is the only point of `(0, ∞)`
that does. -/
theorem frel_unique_minimiser {S h : ℝ} (hS : 0 < S) (hh : 0 < h) :
    0 < xstar S h ∧ (∀ x, 0 < x → frel S h (xstar S h) ≤ frel S h x) ∧
      ∀ y, 0 < y → (∀ x, 0 < x → frel S h y ≤ frel S h x) → y = xstar S h := by
  refine ⟨xstar_pos hS hh, fun x hx => frel_xstar_le hS hh hx, fun y hy hmin => ?_⟩
  by_contra hne
  have h1 := frel_xstar_lt hS hh hy hne
  have h2 := hmin _ (xstar_pos hS hh)
  exact absurd h2 (not_le.mpr h1)

/-- **Proposition `prop:smooth` (minimum value).** `f(x*) = h·(log₂ r + log₂(e·ln 2))`. -/
theorem frel_xstar {S h : ℝ} (hS : 0 < S) (hh : 0 < h) :
    frel S h (xstar S h) = h * (Real.logb 2 (S / h) + Real.logb 2 (Real.exp 1 * Real.log 2)) := by
  have hl := zero_lt_log_two
  have hr : 0 < S / h := div_pos hS hh
  unfold frel xstar Real.logb
  rw [Real.log_mul hr.ne' hl.ne', Real.log_mul (Real.exp_pos 1).ne' hl.ne', Real.log_exp]
  field_simp
  ring

/-- `f` is strictly decreasing on `(0, x*]`. -/
theorem frel_strictAntiOn {S h : ℝ} (hS : 0 < S) (hh : 0 < h) :
    StrictAntiOn (frel S h) (Set.Ioc 0 (xstar S h)) := by
  intro x hx y hy hxy
  obtain ⟨hx0, -⟩ := hx
  obtain ⟨hy0, hyxs⟩ := hy
  have hxs := xstar_pos hS hh
  rw [frel_eq hh, frel_eq hh]
  have hc : 0 < h / Real.log 2 := div_pos hh zero_lt_log_two
  apply mul_lt_mul_of_pos_left _ hc
  -- ln(y/x) < y/x - 1 ≤ x*/x - x*/y
  have hq : 0 < y / x := div_pos hy0 hx0
  have hq1 : y / x ≠ 1 := by
    intro h1; rw [div_eq_one_iff_eq hx0.ne'] at h1; linarith
  have hlog := Real.log_lt_sub_one_of_pos hq hq1
  rw [Real.log_div hy0.ne' hx0.ne'] at hlog
  have h1 : 1 ≤ xstar S h / y := (one_le_div hy0).mpr hyxs
  have h2 : 0 < y / x - 1 := by
    rw [sub_pos, one_lt_div hx0]; exact hxy
  have h3 : xstar S h / x - xstar S h / y = (y / x - 1) * (xstar S h / y) := by
    field_simp
  have h4 : y / x - 1 ≤ (y / x - 1) * (xstar S h / y) := le_mul_of_one_le_right h2.le h1
  linarith

/-- `f` is strictly increasing on `[x*, ∞)`. -/
theorem frel_strictMonoOn {S h : ℝ} (hS : 0 < S) (hh : 0 < h) :
    StrictMonoOn (frel S h) (Set.Ici (xstar S h)) := by
  intro x hx y hy hxy
  have hxs := xstar_pos hS hh
  have hx0 : 0 < x := lt_of_lt_of_le hxs hx
  have hy0 : 0 < y := hx0.trans hxy
  rw [frel_eq hh, frel_eq hh]
  have hc : 0 < h / Real.log 2 := div_pos hh zero_lt_log_two
  apply mul_lt_mul_of_pos_left _ hc
  -- ln(x/y) < x/y - 1, so ln y - ln x > 1 - x/y ≥ x*/x - x*/y
  have hq : 0 < x / y := div_pos hx0 hy0
  have hq1 : x / y ≠ 1 := by
    intro h1; rw [div_eq_one_iff_eq hy0.ne'] at h1; linarith
  have hlog := Real.log_lt_sub_one_of_pos hq hq1
  rw [Real.log_div hx0.ne' hy0.ne'] at hlog
  have h1 : xstar S h / x ≤ 1 := (div_le_one hx0).mpr hx
  have h2 : 0 < 1 - x / y := by
    rw [sub_pos, div_lt_one hy0]; exact hxy
  have h3 : xstar S h / x - xstar S h / y = (1 - x / y) * (xstar S h / x) := by
    field_simp
  have h4 : (1 - x / y) * (xstar S h / x) ≤ 1 - x / y := mul_le_of_le_one_right h2.le h1
  have h5 : xstar S h / x - xstar S h / y ≤ 1 - x / y := by linarith
  have h6 : xstar S h / x + Real.log x < xstar S h / y + Real.log y := by
    have : Real.log x - Real.log y < x / y - 1 := hlog
    linarith
  exact h6

/-- **Proposition `prop:smooth` (integers).** Over the integers `n ≥ 1`, `f` is minimised at
`⌊x*⌋` or at `⌈x*⌉`. (If `x* < 1` then `⌊x*⌋ = 0` is excluded by `1 ≤ m`, so the
minimiser is `⌈x*⌉ = 1`; see `ceil_xstar_eq_one`.) -/
theorem frel_nat_minimiser {S h : ℝ} (hS : 0 < S) (hh : 0 < h) :
    ∃ m : ℕ, (m = ⌊xstar S h⌋₊ ∨ m = ⌈xstar S h⌉₊) ∧ 1 ≤ m ∧
      ∀ n : ℕ, 1 ≤ n → frel S h m ≤ frel S h n := by
  set xs := xstar S h with hxs_def
  have hxs : 0 < xs := xstar_pos hS hh
  set a := ⌊xs⌋₊
  set b := ⌈xs⌉₊
  have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hxs).ne'
  -- below x*: f(a) ≤ f(n); above x*: f(b) ≤ f(n)
  have hbelow : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ xs → 1 ≤ a ∧ frel S h a ≤ frel S h n := by
    intro n hn hnx
    have hna : n ≤ a := Nat.le_floor hnx
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    refine ⟨by omega, ?_⟩
    exact (frel_strictAntiOn hS hh).antitoneOn ⟨hn0, hnx⟩ ⟨ha0, Nat.floor_le hxs.le⟩
      (by exact_mod_cast hna)
  have habove : ∀ n : ℕ, xs ≤ (n : ℝ) → frel S h b ≤ frel S h n := by
    intro n hnx
    have hbn : b ≤ n := Nat.ceil_le.mpr hnx
    exact (frel_strictMonoOn hS hh).monotoneOn (Nat.le_ceil xs) hnx (by exact_mod_cast hbn)
  by_cases hc : 1 ≤ a ∧ frel S h a ≤ frel S h b
  · refine ⟨a, Or.inl rfl, hc.1, fun n hn => ?_⟩
    rcases le_total (n : ℝ) xs with hnx | hnx
    · exact (hbelow n hn hnx).2
    · exact hc.2.trans (habove n hnx)
  · refine ⟨b, Or.inr rfl, hb1, fun n hn => ?_⟩
    rcases le_total (n : ℝ) xs with hnx | hnx
    · obtain ⟨ha1, hfa⟩ := hbelow n hn hnx
      have : frel S h b < frel S h a := by
        by_contra hlt
        exact hc ⟨ha1, not_lt.mp hlt⟩
      linarith
    · exact habove n hnx

/-- If `0 < x* < 1` then `⌈x*⌉ = 1`. -/
lemma ceil_xstar_eq_one {S h : ℝ} (hS : 0 < S) (hh : 0 < h) (hlt : xstar S h < 1) :
    ⌈xstar S h⌉₊ = 1 := by
  rw [Nat.ceil_eq_iff one_ne_zero]
  exact ⟨by norm_num [xstar_pos hS hh], by norm_num [hlt.le]⟩

/-! ### Location of `2^{k*}` relative to `x*` (clause (ii) of Theorem `thm:batch`) -/

lemma one_half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have := Real.log_two_gt_d9; norm_num at this ⊢; linarith

lemma log_two_lt_one : Real.log 2 < 1 := by
  have := Real.log_two_lt_d9; norm_num at this ⊢; linarith

/-- `k* - 1 < log₂ x* < k* + 1` when `r > 1`. -/
lemma logb_xstar_bounds {S h : ℕ} (hh : 0 < h) (hhS : h < S) :
    (kstar S h : ℝ) - 1 < Real.logb 2 (xstar S h) ∧
      Real.logb 2 (xstar S h) < (kstar S h : ℝ) + 1 := by
  obtain ⟨hlo, hhi⟩ := kstar_bounds hh hhS
  set k := kstar S h
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hSr : (0 : ℝ) < S := by exact_mod_cast (lt_trans hh hhS)
  have hlo' : (2 : ℝ) ^ k < (S : ℝ) / h := by
    rw [lt_div_iff₀ hhr]; exact_mod_cast hlo
  have hhi' : (S : ℝ) / h ≤ 2 ^ (k + 1) := by
    rw [div_le_iff₀ hhr]; exact_mod_cast hhi
  have hxs := xstar_pos hSr hhr
  have hl1 := one_half_lt_log_two
  have hl2 := log_two_lt_one
  have hr : 0 < (S : ℝ) / h := div_pos hSr hhr
  constructor
  · rw [Real.lt_logb_iff_rpow_lt one_lt_two hxs, Real.rpow_sub two_pos, Real.rpow_natCast,
      Real.rpow_one]
    unfold xstar
    nlinarith
  · rw [Real.logb_lt_iff_lt_rpow one_lt_two hxs]
    have e : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e, Real.rpow_natCast]
    unfold xstar
    nlinarith

/-- **Theorem `thm:batch` (location).** If `r > 1`, then `k* = ⌊log₂ x*⌋` or `k* = ⌈log₂ x*⌉`. -/
theorem kstar_eq_floor_or_ceil {S h : ℕ} (hh : 0 < h) (hhS : h < S) :
    (kstar S h : ℤ) = ⌊Real.logb 2 (xstar S h)⌋ ∨
      (kstar S h : ℤ) = ⌈Real.logb 2 (xstar S h)⌉ := by
  obtain ⟨h1, h2⟩ := logb_xstar_bounds hh hhS
  rcases le_or_gt (kstar S h : ℝ) (Real.logb 2 (xstar S h)) with hle | hlt
  · left
    symm
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨hle, h2⟩
  · right
    symm
    rw [Int.ceil_eq_iff]
    push_cast
    exact ⟨h1, hlt.le⟩

/-- **Theorem `thm:batch` (location), as in the paper.** If `r > 1`, then
`2^{k*} ∈ {2^⌊log₂ x*⌋, 2^⌈log₂ x*⌉}`. -/
theorem two_pow_kstar_mem {S h : ℕ} (hh : 0 < h) (hhS : h < S) :
    (2 : ℝ) ^ kstar S h ∈
      ({(2 : ℝ) ^ ⌊Real.logb 2 (xstar S h)⌋, (2 : ℝ) ^ ⌈Real.logb 2 (xstar S h)⌉} : Set ℝ) := by
  rw [← zpow_natCast]
  rcases kstar_eq_floor_or_ceil hh hhS with h1 | h1
  · rw [h1]; exact Set.mem_insert _ _
  · rw [h1]; exact Set.mem_insert_of_mem _ rfl

end LeanBatching
