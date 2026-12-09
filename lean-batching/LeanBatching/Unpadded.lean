/-
  Paper 1, Theorem `thm:unpadded` parts (b), (c), (d) and Theorem `thm:latency` parts (a), (b),
  for real `S > 0`, `h > 0`, `r = S/h`.

  Notation: `c(n) = costR S h n` (= `BTree.cpad S h n`, see `cpad_eq_costR`),
  `b(n) = BTree.bcomplete S h n`, `b_CT(n) = BTree.bct S h n`, `k* = kstarR S h`,
  `n_opt = nopt S h = 2^{k*}`, `c(n_opt) = Fopt S h`.

  * `IsGlobalMin f n` : `n ≥ 1` minimises `f` over all `m ≥ 1`
    (`IsGlobalMin (costR S h) n ↔ IsMinimiserR S h n` is `isGlobalMin_costR_iff`).
  * `IsMinUpTo f N n` : `n ∈ {1, …, N}` minimises `f` over `{1, …, N}`.

  Main results.
  * Bridge: `cpad_eq_costR`.
  * `thm:unpadded`(b): `unpadded_b` (three `IsLeast` facts with common value `Fopt S h`,
    attained at `n_opt`), `unpadded_b_attained`.
  * `thm:unpadded`(c): `isGlobalMin_bcomplete_iff`, `minimisersB_eq` (`k*` form),
    `minimisersB_of_pow`, `minimisersB_of_not_pow`, `minimiserB_unique_iff` (paper wording),
    `minimisersB_of_le_one` (`r ≤ 1`); block facts `bcomplete_block_strictAntiOn`,
    `bcomplete_block_const`, `bcomplete_block_strictMonoOn`; `bcomplete_strictAntiOn_Icc_nopt`.
  * `thm:unpadded`(d): `unpadded_d`.
  * `thm:latency`(a): `latency_a_ge`, `latency_a_pow`, `latency_a_subset`,
    `latency_a_N_unique_iff`, `latency_a_pow_unique_iff`, `latency_a_both_iff`.
  * `thm:latency`(b): `latency_b_lt`, `latency_b_ge`, `latency_b_ge_explicit`.
  * Paper example (`N = 5`, LC-H1): `latency_example_padded`, `latency_example_complete`.

  Only `h > 0` is needed for (c), (d), `thm:latency`(b) and the block facts; `S > 0` is used
  for (b) and `thm:latency`(a).

  Proof strategy: on the closed block `2^e ≤ n ≤ 2^(e+1)`,
  `b(n) = (S − h·2^(e+1))/n + h(e+2)` (`bcomplete_block`), so
  `b(n+1) − b(n) = (h·2^⌈log₂(n+1)⌉ − S)(1/n − 1/(n+1))` (`bcomplete_succ_sub`), whose sign
  is the sign of `2^⌈log₂(n+1)⌉ − r`.
-/
import LeanBatching.RealOptimum
import LeanBatching.Trees

namespace LeanBatching

open BTree

/-! ### Minimiser predicates and generic chain lemmas -/

/-- `n ≥ 1` minimises `f` over all `m ≥ 1`. -/
def IsGlobalMin (f : ℕ → ℝ) (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ m, 1 ≤ m → f n ≤ f m

/-- `n ∈ {1, …, N}` minimises `f` over `{1, …, N}`. -/
def IsMinUpTo (f : ℕ → ℝ) (N n : ℕ) : Prop :=
  1 ≤ n ∧ n ≤ N ∧ ∀ m, 1 ≤ m → m ≤ N → f n ≤ f m

theorem isGlobalMin_costR_iff (S h : ℝ) (n : ℕ) :
    IsGlobalMin (costR S h) n ↔ IsMinimiserR S h n := Iff.rfl

lemma chain_lt_of_anti {f : ℕ → ℝ} {a b : ℕ} (hab : a < b)
    (hstep : ∀ n, a ≤ n → n < b → f (n + 1) < f n) : f b < f a := by
  induction b, hab using Nat.le_induction with
  | base => exact hstep a le_rfl (Nat.lt_succ_self a)
  | succ b hb ih =>
    exact (hstep b (by omega) (Nat.lt_succ_self b)).trans
      (ih (fun n h1 h2 => hstep n h1 (by omega)))

lemma chain_lt_of_mono {f : ℕ → ℝ} {a b : ℕ} (hab : a < b)
    (hstep : ∀ n, a ≤ n → n < b → f n < f (n + 1)) : f a < f b := by
  induction b, hab using Nat.le_induction with
  | base => exact hstep a le_rfl (Nat.lt_succ_self a)
  | succ b hb ih =>
    exact (ih (fun n h1 h2 => hstep n h1 (by omega))).trans
      (hstep b (by omega) (Nat.lt_succ_self b))

lemma chain_le_of_mono {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ n, a ≤ n → n < b → f n ≤ f (n + 1)) : f a ≤ f b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    exact (ih (fun n h1 h2 => hstep n h1 (by omega))).trans
      (hstep b (by omega) (Nat.lt_succ_self b))

lemma chain_eq_of_const {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ n, a ≤ n → n < b → f (n + 1) = f n) : f b = f a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    rw [hstep b (by omega) (Nat.lt_succ_self b)]
    exact ih (fun n h1 h2 => hstep n h1 (by omega))

/-- If a global minimiser `n₀ ≤ N` exists, the minimisers over `{1, …, N}` are exactly the
global minimisers that do not exceed `N`. -/
theorem isMinUpTo_iff_of_global {f : ℕ → ℝ} {N n₀ : ℕ} (h0 : IsGlobalMin f n₀) (hN : n₀ ≤ N)
    (n : ℕ) : IsMinUpTo f N n ↔ IsGlobalMin f n ∧ n ≤ N := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, fun m hm => (h3 n₀ h0.1 hN).trans (h0.2 m hm)⟩, h2⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩
    exact ⟨h1, h2, fun m hm _ => h3 m hm⟩

/-! ### Bridge `cpad = costR` -/

/-- The padded cost of `Trees.lean` is the cost `costR` of `RealOptimum.lean`. -/
theorem cpad_eq_costR (S h : ℝ) (n : ℕ) : cpad S h n = costR S h n := rfl

/-! ### Block formula and steps for `b(n)` -/

lemma clog_eq_succ {e n : ℕ} (h1 : 2 ^ e < n) (h2 : n ≤ 2 ^ (e + 1)) :
    Nat.clog 2 n = e + 1 := by
  have a := Nat.clog_le_of_le_pow h2
  have b := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).2 h1
  omega

/-- Closed block formula: for `2^e ≤ n ≤ 2^(e+1)`, `b(n) = (S − h·2^(e+1))/n + h(e+2)`
(the left end `n = 2^e` is included: consecutive blocks join continuously). -/
theorem bcomplete_block (S h : ℝ) {e n : ℕ} (h1 : 2 ^ e ≤ n) (h2 : n ≤ 2 ^ (e + 1)) :
    bcomplete S h n = (S - h * 2 ^ (e + 1)) / (n : ℝ) + h * ((e : ℝ) + 2) := by
  rcases h1.eq_or_lt with heq | hlt
  · subst heq
    rw [(bcomplete_bct_cpad_pow S h e).1]
    have hp : (0 : ℝ) < 2 ^ e := by positivity
    push_cast
    field_simp
    ring
  · rw [bcomplete_eq S h n (by have := Nat.one_le_two_pow (n := e); omega), clog_eq_succ hlt h2]
    push_cast
    ring

/-- One step: `b(n+1) − b(n) = (h·2^⌈log₂(n+1)⌉ − S)·(1/n − 1/(n+1))` for `n ≥ 1`. -/
theorem bcomplete_succ_sub (S h : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    bcomplete S h (n + 1) - bcomplete S h n =
      (h * 2 ^ Nat.clog 2 (n + 1) - S) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
  have hc : 1 ≤ Nat.clog 2 (n + 1) :=
    Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).2 (by omega))
  obtain ⟨e, he⟩ : ∃ e, Nat.clog 2 (n + 1) = e + 1 := ⟨Nat.clog 2 (n + 1) - 1, by omega⟩
  have hlo : 2 ^ e < n + 1 := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).1 (by omega)
  have hhi : n + 1 ≤ 2 ^ (e + 1) := he ▸ Nat.le_pow_clog (by norm_num) (n + 1)
  rw [bcomplete_block S h (e := e) (by omega) hhi, bcomplete_block S h (e := e) (by omega)
    (by omega), he]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  field_simp
  ring

lemma inv_sub_inv_succ_pos {n : ℕ} (hn : 1 ≤ n) : 0 < 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : 1 / ((n : ℝ) + 1) < 1 / (n : ℝ) := one_div_lt_one_div_of_lt hn' (by linarith)
  linarith

theorem bcomplete_succ_lt {S h : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hlt : h * 2 ^ Nat.clog 2 (n + 1) < S) : bcomplete S h (n + 1) < bcomplete S h n := by
  have e := bcomplete_succ_sub S h hn
  have p := inv_sub_inv_succ_pos hn
  have : (h * 2 ^ Nat.clog 2 (n + 1) - S) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) p
  linarith

theorem bcomplete_lt_succ {S h : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hlt : S < h * 2 ^ Nat.clog 2 (n + 1)) : bcomplete S h n < bcomplete S h (n + 1) := by
  have e := bcomplete_succ_sub S h hn
  have p := inv_sub_inv_succ_pos hn
  have : 0 < (h * 2 ^ Nat.clog 2 (n + 1) - S) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) :=
    mul_pos (by linarith) p
  linarith

theorem bcomplete_le_succ {S h : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hle : S ≤ h * 2 ^ Nat.clog 2 (n + 1)) : bcomplete S h n ≤ bcomplete S h (n + 1) := by
  have e := bcomplete_succ_sub S h hn
  have p := inv_sub_inv_succ_pos hn
  have : 0 ≤ (h * 2 ^ Nat.clog 2 (n + 1) - S) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) :=
    mul_nonneg (by linarith) p.le
  linarith

theorem bcomplete_succ_eq {S h : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (heq : S = h * 2 ^ Nat.clog 2 (n + 1)) : bcomplete S h (n + 1) = bcomplete S h n := by
  have e := bcomplete_succ_sub S h hn
  rw [← heq, sub_self, zero_mul] at e
  linarith

/-! ### `b` around `n_opt` -/

lemma one_le_nopt (S h : ℝ) : 1 ≤ nopt S h := Nat.one_le_two_pow

/-- `S ≤ 2^(k*+1)·h` (for `h > 0`). -/
lemma S_le_kstar_succ (S : ℝ) {h : ℝ} (hh : 0 < h) : S ≤ 2 ^ (kstarR S h + 1) * h := by
  rw [← div_le_iff₀ hh]; exact kstarR_spec_hi S h

/-- `2^{k*}·h < S` when `k* ≥ 1` (for `h > 0`). -/
lemma kstar_mul_lt_S {S h : ℝ} (hh : 0 < h) (hk : 1 ≤ kstarR S h) :
    2 ^ kstarR S h * h < S := by
  rw [← lt_div_iff₀ hh]; exact kstarR_spec_lo S h (by omega)

/-- The tie condition `r = 2^(k*+1)` written as `S = h·2^(k*+1)`. -/
lemma tie_iff_S {S h : ℝ} (hh : 0 < h) :
    S / h = 2 ^ (kstarR S h + 1) ↔ S = h * 2 ^ (kstarR S h + 1) := by
  rw [div_eq_iff hh.ne', mul_comm]

/-- Steps below `n_opt` strictly decrease `b`. -/
theorem bcomplete_succ_lt_of_le_nopt {S h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n)
    (hn2 : n + 1 ≤ nopt S h) : bcomplete S h (n + 1) < bcomplete S h n := by
  unfold nopt at hn2
  have hk : 1 ≤ kstarR S h := by
    by_contra hk0
    rw [show kstarR S h = 0 by omega, pow_zero] at hn2
    omega
  have hc : Nat.clog 2 (n + 1) ≤ kstarR S h := Nat.clog_le_of_le_pow hn2
  have hp : (2 : ℝ) ^ Nat.clog 2 (n + 1) ≤ 2 ^ kstarR S h :=
    pow_le_pow_right₀ (by norm_num) hc
  have := kstar_mul_lt_S hh hk
  apply bcomplete_succ_lt hn
  nlinarith

/-- **Theorem `thm:unpadded`, proof of (b,c); used by `thm:latency`(b).** `b` is strictly
decreasing on `{1, …, n_opt}` (for `h > 0`; no sign condition on `S`). -/
theorem bcomplete_strictAntiOn_Icc_nopt {S h : ℝ} (hh : 0 < h) :
    StrictAntiOn (bcomplete S h) (Set.Icc 1 (nopt S h)) := by
  intro a ha b hb hab
  exact chain_lt_of_anti hab (fun n h1 h2 =>
    bcomplete_succ_lt_of_le_nopt hh (by have := ha.1; omega) (by have := hb.2; omega))

/-- Steps from `n_opt` on never decrease `b`. -/
theorem bcomplete_le_succ_of_nopt_le {S h : ℝ} (hh : 0 < h) {m : ℕ} (hm : nopt S h ≤ m) :
    bcomplete S h m ≤ bcomplete S h (m + 1) := by
  have h1 := one_le_nopt S h
  unfold nopt at hm
  have hc : kstarR S h + 1 ≤ Nat.clog 2 (m + 1) :=
    Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).2 (by omega))
  have hp : (2 : ℝ) ^ (kstarR S h + 1) ≤ 2 ^ Nat.clog 2 (m + 1) :=
    pow_le_pow_right₀ (by norm_num) hc
  have := S_le_kstar_succ S hh
  apply bcomplete_le_succ (by unfold nopt at h1; omega)
  nlinarith

/-- Steps from `n_opt` on strictly increase `b`, except the steps inside
`[2^{k*}, 2^{k*+1}]` in the tie case `r = 2^{k*+1}`. -/
theorem bcomplete_lt_succ_of_nopt_le {S h : ℝ} (hh : 0 < h) {m : ℕ} (hm : nopt S h ≤ m)
    (hnt : ¬ (S / h = 2 ^ (kstarR S h + 1) ∧ m + 1 ≤ 2 ^ (kstarR S h + 1))) :
    bcomplete S h m < bcomplete S h (m + 1) := by
  have h1 := one_le_nopt S h
  unfold nopt at hm h1
  have hS := S_le_kstar_succ S hh
  apply bcomplete_lt_succ (by omega)
  by_cases hm2 : m + 1 ≤ 2 ^ (kstarR S h + 1)
  · have hne : S / h ≠ 2 ^ (kstarR S h + 1) := fun ht => hnt ⟨ht, hm2⟩
    have hlt : S < 2 ^ (kstarR S h + 1) * h := by
      rcases hS.lt_or_eq with hlt | heq
      · exact hlt
      · exact absurd ((div_eq_iff hh.ne').2 heq) hne
    have hc : kstarR S h + 1 ≤ Nat.clog 2 (m + 1) :=
      Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).2 (by omega))
    have hp : (2 : ℝ) ^ (kstarR S h + 1) ≤ 2 ^ Nat.clog 2 (m + 1) :=
      pow_le_pow_right₀ (by norm_num) hc
    nlinarith
  · have hc : kstarR S h + 2 ≤ Nat.clog 2 (m + 1) :=
      Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).2 (by omega))
    have hp : (2 : ℝ) ^ (kstarR S h + 2) ≤ 2 ^ Nat.clog 2 (m + 1) :=
      pow_le_pow_right₀ (by norm_num) hc
    have hp2 : (2 : ℝ) ^ (kstarR S h + 2) = 2 * 2 ^ (kstarR S h + 1) := by ring
    have hp3 : (0 : ℝ) < 2 ^ (kstarR S h + 1) := by positivity
    nlinarith

/-- In the tie case, `b` is constant on `[2^{k*}, 2^{k*+1}]`. -/
theorem bcomplete_succ_eq_of_tie {S h : ℝ} (hh : 0 < h) {m : ℕ} (hm : nopt S h ≤ m)
    (ht : S / h = 2 ^ (kstarR S h + 1)) (hm2 : m + 1 ≤ 2 ^ (kstarR S h + 1)) :
    bcomplete S h (m + 1) = bcomplete S h m := by
  have h1 := one_le_nopt S h
  unfold nopt at hm h1
  apply bcomplete_succ_eq (by omega)
  rw [clog_eq_succ (by omega) hm2]
  exact (tie_iff_S hh).1 ht

/-- `b(n_opt) ≤ b(m)` for every `m ≥ 1` (for `h > 0`). -/
theorem bcomplete_nopt_le {S h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 1 ≤ m) :
    bcomplete S h (nopt S h) ≤ bcomplete S h m := by
  rcases le_or_gt m (nopt S h) with hle | hgt
  · rcases hle.eq_or_lt with heq | hlt
    · rw [heq]
    · exact (chain_lt_of_anti hlt (fun n h1 h2 =>
        bcomplete_succ_lt_of_le_nopt hh (by omega) (by omega))).le
  · exact chain_le_of_mono hgt.le (fun n h1 _ => bcomplete_le_succ_of_nopt_le hh h1)

/-- `b(n_opt) = c(n_opt) = F`. -/
theorem bcomplete_nopt {S h : ℝ} : bcomplete S h (nopt S h) = Fopt S h := by
  unfold Fopt nopt
  rw [(bcomplete_bct_cpad_pow S h _).1, costR_pow]

/-- `b_CT(n_opt) = c(n_opt) = F`. -/
theorem bct_nopt {S h : ℝ} : bct S h (nopt S h) = Fopt S h := by
  unfold Fopt nopt
  rw [(bcomplete_bct_cpad_pow S h _).2.1, costR_pow]

/-! ### Theorem `thm:unpadded` (b) -/

/-- **Paper 1, Theorem `thm:unpadded`(b).** For `S > 0`, `h > 0`:
`min_{n≥1} b(n) = min_{n≥1} b_CT(n) = min_{n≥1} c(n) = c(n_opt)`, each attained at
`n = n_opt` (stated as `IsLeast` of the three value sets, plus the three values at `n_opt`). -/
theorem unpadded_b {S h : ℝ} (hS : 0 < S) (hh : 0 < h) :
    IsLeast {v | ∃ n : ℕ, 1 ≤ n ∧ v = bcomplete S h n} (Fopt S h) ∧
    IsLeast {v | ∃ n : ℕ, 1 ≤ n ∧ v = bct S h n} (Fopt S h) ∧
    IsLeast {v | ∃ n : ℕ, 1 ≤ n ∧ v = costR S h n} (Fopt S h) ∧
    bcomplete S h (nopt S h) = Fopt S h ∧ bct S h (nopt S h) = Fopt S h ∧
    costR S h (nopt S h) = Fopt S h := by
  refine ⟨⟨⟨nopt S h, one_le_nopt S h, bcomplete_nopt.symm⟩, ?_⟩,
    ⟨⟨nopt S h, one_le_nopt S h, bct_nopt.symm⟩, ?_⟩, Fopt_isLeast hS.le hh,
    bcomplete_nopt, bct_nopt, rfl⟩
  · rintro v ⟨n, hn, rfl⟩
    rw [← bcomplete_nopt]
    exact bcomplete_nopt_le hh hn
  · rintro v ⟨n, hn, rfl⟩
    rw [← bcomplete_nopt]
    exact (bcomplete_nopt_le hh hn).trans (bcomplete_le_bct S h hh.le n hn)

/-- **Paper 1, Theorem `thm:unpadded`(b), attainment.** `n_opt` is a minimiser of `b`, of
`b_CT` and of `c` over `n ≥ 1`. -/
theorem unpadded_b_attained {S h : ℝ} (hS : 0 < S) (hh : 0 < h) :
    IsGlobalMin (bcomplete S h) (nopt S h) ∧ IsGlobalMin (bct S h) (nopt S h) ∧
      IsGlobalMin (costR S h) (nopt S h) := by
  refine ⟨⟨one_le_nopt S h, fun m hm => bcomplete_nopt_le hh hm⟩,
    ⟨one_le_nopt S h, fun m hm => ?_⟩, nopt_isMinimiserR hS.le hh⟩
  rw [bct_nopt, ← bcomplete_nopt]
  exact (bcomplete_nopt_le hh hm).trans (bcomplete_le_bct S h hh.le m hm)

/-! ### Theorem `thm:unpadded` (c) -/

/-- **Paper 1, Theorem `thm:unpadded`(c), exact minimisers (`k*` form).** For `h > 0`
(no sign condition on `S`): `n ≥ 1` minimises `b` iff `n = n_opt`, or `r = 2^{k*+1}` and
`2^{k*} ≤ n ≤ 2^{k*+1}`. -/
theorem isGlobalMin_bcomplete_iff {S h : ℝ} (hh : 0 < h) (n : ℕ) :
    IsGlobalMin (bcomplete S h) n ↔
      n = nopt S h ∨
        (S / h = 2 ^ (kstarR S h + 1) ∧ nopt S h ≤ n ∧ n ≤ 2 ^ (kstarR S h + 1)) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hle := h2 _ (one_le_nopt S h)
    rcases lt_trichotomy n (nopt S h) with hlt | heq | hgt
    · exfalso
      have := chain_lt_of_anti (f := bcomplete S h) hlt (fun j hj1 hj2 =>
        bcomplete_succ_lt_of_le_nopt hh (by omega) (by omega))
      linarith
    · exact Or.inl heq
    · right
      by_contra hc
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have a1 : bcomplete S h (nopt S h) ≤ bcomplete S h m :=
        chain_le_of_mono (by omega) (fun j hj1 _ => bcomplete_le_succ_of_nopt_le hh hj1)
      have a2 : bcomplete S h m < bcomplete S h (m + 1) :=
        bcomplete_lt_succ_of_nopt_le hh (by omega) (fun ⟨ht, hm⟩ => hc ⟨ht, by omega, hm⟩)
      linarith
  · rintro (rfl | ⟨ht, h1, h2⟩)
    · exact ⟨one_le_nopt S h, fun m hm => bcomplete_nopt_le hh hm⟩
    · refine ⟨(one_le_nopt S h).trans h1, fun m hm => ?_⟩
      have : bcomplete S h n = bcomplete S h (nopt S h) :=
        chain_eq_of_const h1 (fun j hj1 hj2 => bcomplete_succ_eq_of_tie hh hj1 ht (by omega))
      rw [this]
      exact bcomplete_nopt_le hh hm

/-- **Paper 1, Theorem `thm:unpadded`(c), set form (`k*` form).** The set of minimisers of
`b` over `n ≥ 1` is `{n_opt}`, except in the tie case `r = 2^{k*+1}`, where it is the
integer interval `[2^{k*}, 2^{k*+1}]`. -/
theorem minimisersB_eq {S h : ℝ} (hh : 0 < h) :
    {n | IsGlobalMin (bcomplete S h) n} =
      if S / h = 2 ^ (kstarR S h + 1) then Set.Icc (nopt S h) (2 ^ (kstarR S h + 1))
      else {nopt S h} := by
  ext n
  change IsGlobalMin (bcomplete S h) n ↔ _
  rw [isGlobalMin_bcomplete_iff hh]
  have hle : nopt S h ≤ 2 ^ (kstarR S h + 1) := by
    unfold nopt; exact Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
  split_ifs with ht
  · simp only [Set.mem_Icc]
    constructor
    · rintro (rfl | ⟨_, h1, h2⟩)
      · exact ⟨le_rfl, hle⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨ht, h1, h2⟩
  · simp only [Set.mem_singleton_iff]
    exact ⟨fun h1 => h1.resolve_right (fun h2 => ht h2.1), Or.inl⟩

/-- **Paper 1, Theorem `thm:unpadded`(c), exceptional case, paper wording.** If `r = 2^j`
with `j ≥ 1`, the minimisers of `b` are exactly the integers in `[2^(j−1), 2^j]`. -/
theorem minimisersB_of_pow {S h : ℝ} (hh : 0 < h) {j : ℕ} (hj : 1 ≤ j)
    (hr : S / h = 2 ^ j) :
    {n | IsGlobalMin (bcomplete S h) n} = Set.Icc (2 ^ (j - 1)) (2 ^ j) := by
  have hr1 : 1 < S / h := by
    rw [hr]; exact one_lt_pow₀ (by norm_num) (by omega)
  have hk : j - 1 = kstarR S h := by
    rw [eq_kstarR_iff hr1, Nat.sub_add_cancel hj, hr]
    exact ⟨pow_lt_pow_right₀ (by norm_num) (by omega), le_rfl⟩
  have ht : S / h = 2 ^ (kstarR S h + 1) := by rw [← hk, Nat.sub_add_cancel hj]; exact hr
  have hn : nopt S h = 2 ^ (j - 1) := by unfold nopt; rw [← hk]
  rw [minimisersB_eq hh]
  split_ifs
  rw [hn, ← hk, Nat.sub_add_cancel hj]

/-- **Paper 1, Theorem `thm:unpadded`(c), generic case, paper wording.** If `r` is not of
the form `2^j` with `j ≥ 1`, then `n_opt` is the unique minimiser of `b`. -/
theorem minimisersB_of_not_pow {S h : ℝ} (hh : 0 < h)
    (hr : ∀ j : ℕ, 1 ≤ j → S / h ≠ 2 ^ j) :
    {n | IsGlobalMin (bcomplete S h) n} = {nopt S h} := by
  rw [minimisersB_eq hh]
  split_ifs with ht
  · exact absurd ht (hr _ (Nat.le_add_left 1 _))
  · rfl

/-- **Paper 1, Theorem `thm:unpadded`(c), case `r ≤ 1`.** Then `n = 1` is the unique
minimiser of `b`. -/
theorem minimisersB_of_le_one {S h : ℝ} (hh : 0 < h) (hr : S / h ≤ 1) :
    {n | IsGlobalMin (bcomplete S h) n} = {1} := by
  have hnp : ∀ j : ℕ, 1 ≤ j → S / h ≠ 2 ^ j := by
    intro j hj heq
    have : (1 : ℝ) < 2 ^ j := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  rw [minimisersB_of_not_pow hh hnp]
  unfold nopt
  rw [kstarR_eq_zero_of_le hr, pow_zero]

/-- **Paper 1, Theorem `thm:unpadded`(c), uniqueness.** `n_opt` is the unique minimiser of
`b` iff `r` is not `2^j` for any `j ≥ 1`. -/
theorem minimiserB_unique_iff {S h : ℝ} (hh : 0 < h) :
    {n | IsGlobalMin (bcomplete S h) n} = {nopt S h} ↔
      ∀ j : ℕ, 1 ≤ j → S / h ≠ 2 ^ j := by
  constructor
  · intro hset j hj hr
    rw [minimisersB_of_pow hh hj hr] at hset
    have h1 : 2 ^ j ∈ Set.Icc (2 ^ (j - 1)) (2 ^ j) :=
      ⟨Nat.pow_le_pow_right (by norm_num) (Nat.sub_le j 1), le_rfl⟩
    have h2 : 2 ^ (j - 1) ∈ Set.Icc (2 ^ (j - 1)) (2 ^ j) :=
      ⟨le_rfl, Nat.pow_le_pow_right (by norm_num) (Nat.sub_le j 1)⟩
    rw [hset, Set.mem_singleton_iff] at h1 h2
    have : 2 ^ (j - 1) < 2 ^ j := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  · exact minimisersB_of_not_pow hh

/-! ### Block facts (proof of `thm:unpadded`(b,c)) and Theorem `thm:unpadded` (d) -/

/-- **Theorem `thm:unpadded`, proof of (b,c), block fact 1.** On the block
`2^(d−1) ≤ n ≤ 2^d`, `b` is strictly decreasing if `2^d < r` (closed block; the paper uses
`2^(d−1) < n ≤ 2^d`). -/
theorem bcomplete_block_strictAntiOn {S h : ℝ} (hh : 0 < h) (d : ℕ) (hr : (2 : ℝ) ^ d < S / h) :
    StrictAntiOn (bcomplete S h) (Set.Icc (2 ^ (d - 1)) (2 ^ d)) := by
  intro a ha b hb hab
  rcases d with _ | e
  · simp only [pow_zero, Set.mem_Icc] at ha hb; omega
  · simp only [Nat.add_sub_cancel] at ha hb
    rw [bcomplete_block S h ha.1 ha.2, bcomplete_block S h hb.1 hb.2]
    have hA : 0 < S - h * 2 ^ (e + 1) := by
      rw [lt_div_iff₀ hh] at hr; linarith
    have ha' : (0 : ℝ) < a := by exact_mod_cast lt_of_lt_of_le (Nat.two_pow_pos e) ha.1
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have := div_lt_div_of_pos_left hA ha' hab'
    linarith

/-- **Theorem `thm:unpadded`, proof of (b,c), block fact 2.** On the block
`2^(d−1) ≤ n ≤ 2^d`, `b` is constant if `2^d = r`. -/
theorem bcomplete_block_const {S h : ℝ} (hh : 0 < h) (d : ℕ) (hr : (2 : ℝ) ^ d = S / h) :
    ∀ n ∈ Set.Icc (2 ^ (d - 1)) (2 ^ d), bcomplete S h n = bcomplete S h (2 ^ d) := by
  intro n hn
  rcases d with _ | e
  · simp only [pow_zero, Set.mem_Icc] at hn ⊢; rw [show n = 1 by omega]
  · simp only [Nat.add_sub_cancel] at hn
    rw [bcomplete_block S h hn.1 hn.2,
      bcomplete_block S h (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ e)) le_rfl]
    have hA : S - h * 2 ^ (e + 1) = 0 := by
      rw [eq_div_iff hh.ne'] at hr; linarith
    rw [hA, zero_div, zero_div]

/-- **Theorem `thm:unpadded`, proof of (b,c), block fact 3.** On the block
`2^(d−1) ≤ n ≤ 2^d`, `b` is strictly increasing if `2^d > r`. -/
theorem bcomplete_block_strictMonoOn {S h : ℝ} (hh : 0 < h) (d : ℕ) (hr : S / h < (2 : ℝ) ^ d) :
    StrictMonoOn (bcomplete S h) (Set.Icc (2 ^ (d - 1)) (2 ^ d)) := by
  intro a ha b hb hab
  rcases d with _ | e
  · simp only [pow_zero, Set.mem_Icc] at ha hb; omega
  · simp only [Nat.add_sub_cancel] at ha hb
    rw [bcomplete_block S h ha.1 ha.2, bcomplete_block S h hb.1 hb.2]
    have hA : 0 < h * 2 ^ (e + 1) - S := by
      rw [div_lt_iff₀ hh] at hr; linarith
    have ha' : (0 : ℝ) < a := by exact_mod_cast lt_of_lt_of_le (Nat.two_pow_pos e) ha.1
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have := div_lt_div_of_pos_left hA ha' hab'
    have e1 : (S - h * 2 ^ (e + 1)) / (a : ℝ) = -((h * 2 ^ (e + 1) - S) / a) := by ring
    have e2 : (S - h * 2 ^ (e + 1)) / (b : ℝ) = -((h * 2 ^ (e + 1) - S) / b) := by ring
    rw [e1, e2]
    linarith

/-- **Paper 1, Theorem `thm:unpadded`(d).** If `2^d > r` and `2^(d−1) < n < 2^d`, then
`b(n) < b(2^d) = c(2^d)` (for `h > 0`; `S > 0` is not needed). -/
theorem unpadded_d {S h : ℝ} (hh : 0 < h) {d n : ℕ} (hr : S / h < (2 : ℝ) ^ d)
    (h1 : 2 ^ (d - 1) < n) (h2 : n < 2 ^ d) :
    bcomplete S h n < bcomplete S h (2 ^ d) ∧ bcomplete S h (2 ^ d) = costR S h (2 ^ d) := by
  refine ⟨bcomplete_block_strictMonoOn hh d hr ⟨h1.le, h2.le⟩
    ⟨Nat.pow_le_pow_right (by norm_num) (Nat.sub_le d 1), le_rfl⟩ h2, ?_⟩
  rw [(bcomplete_bct_cpad_pow S h d).1, costR_pow]

/-! ### Theorem `thm:latency` (b): complete unpadded trees -/

/-- **Paper 1, Theorem `thm:latency`(b), first claim.** If `1 ≤ N < n_opt`, then `N` is the
unique minimiser of `b` over `{1, …, N}` (for `h > 0`). -/
theorem latency_b_lt {S h : ℝ} (hh : 0 < h) {N : ℕ} (hN1 : 1 ≤ N) (hN : N < nopt S h) :
    {n | IsMinUpTo (bcomplete S h) N n} = {N} := by
  have hanti := bcomplete_strictAntiOn_Icc_nopt (S := S) hh
  have key : ∀ m, 1 ≤ m → m < N → bcomplete S h N < bcomplete S h m := fun m hm1 hm2 =>
    hanti ⟨hm1, by omega⟩ ⟨hN1, hN.le⟩ hm2
  ext n
  change IsMinUpTo (bcomplete S h) N n ↔ n = N
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_contra hne
    have := key n h1 (by omega)
    have := h3 N hN1 le_rfl
    linarith
  · rintro rfl
    refine ⟨hN1, le_rfl, fun m hm1 hm2 => ?_⟩
    rcases hm2.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (key m hm1 hlt).le

/-- **Paper 1, Theorem `thm:latency`(b), second claim.** If `N ≥ n_opt`, the minimisers of
`b` over `{1, …, N}` are the minimisers of Theorem `thm:unpadded`(c) that do not exceed `N`
(for `h > 0`). -/
theorem latency_b_ge {S h : ℝ} (hh : 0 < h) {N : ℕ} (hN : nopt S h ≤ N) :
    {n | IsMinUpTo (bcomplete S h) N n} = {n | IsGlobalMin (bcomplete S h) n ∧ n ≤ N} := by
  ext n
  exact isMinUpTo_iff_of_global ⟨one_le_nopt S h, fun m hm => bcomplete_nopt_le hh hm⟩ hN n

/-- **Paper 1, Theorem `thm:latency`(b), second claim, explicit.** If `N ≥ n_opt`, the
minimisers of `b` over `{1, …, N}` are `{n_opt}`, or `[2^{k*}, 2^{k*+1}] ∩ [1, N]` in the
tie case `r = 2^{k*+1}`. -/
theorem latency_b_ge_explicit {S h : ℝ} (hh : 0 < h) {N : ℕ} (hN : nopt S h ≤ N) :
    {n | IsMinUpTo (bcomplete S h) N n} =
      (if S / h = 2 ^ (kstarR S h + 1) then Set.Icc (nopt S h) (2 ^ (kstarR S h + 1))
        else {nopt S h}) ∩ Set.Iic N := by
  rw [latency_b_ge hh hN, ← minimisersB_eq hh]
  rfl

/-! ### Theorem `thm:latency` (a): padded trees -/

/-- If `m ≥ 1` is not `2^⌈log₂ m⌉`, then `c(2^⌈log₂ m⌉) < c(m)` (for `S > 0`). -/
lemma costR_pow_clog_lt_of_ne {S : ℝ} (h : ℝ) (hS : 0 < S) {m : ℕ} (hm : 1 ≤ m)
    (hne : m ≠ 2 ^ Nat.clog 2 m) : costR S h (2 ^ Nat.clog 2 m) < costR S h m := by
  rw [costR_pow]
  unfold costR
  have hlt : m < 2 ^ Nat.clog 2 m := lt_of_le_of_ne (Nat.le_pow_clog (by norm_num) m) hne
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hlt' : (m : ℝ) < (2 : ℝ) ^ Nat.clog 2 m := by exact_mod_cast hlt
  have hdiv : S / 2 ^ Nat.clog 2 m < S / m := div_lt_div_of_pos_left hS hmr hlt'
  linarith

/-- If `2^a·h < S`, then `2^a` is the unique minimiser of `c` over `{1, …, 2^a}`:
`c(2^a) < c(m)` for `1 ≤ m ≤ 2^a`, `m ≠ 2^a`. -/
lemma costR_pow_lt_of_le_pow {S h : ℝ} (hS : 0 < S) (hh : 0 < h) {a m : ℕ}
    (hr : 2 ^ a * h < S) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 ^ a) (hne : m ≠ 2 ^ a) :
    costR S h (2 ^ a) < costR S h m := by
  have hj : Nat.clog 2 m ≤ a := Nat.clog_le_of_le_pow hm2
  by_cases hmj : m = 2 ^ Nat.clog 2 m
  · have hja : Nat.clog 2 m < a := by
      rcases hj.lt_or_eq with h1 | h1
      · exact h1
      · exact absurd (h1 ▸ hmj) hne
    rw [hmj]
    exact costR_pow_lt_of_lt hh.le hr hja
  · have h2 := costR_pow_clog_lt_of_ne h hS hm1 hmj
    have h1 : costR S h (2 ^ a) ≤ costR S h (2 ^ Nat.clog 2 m) := by
      rcases hj.lt_or_eq with h1 | h1
      · exact (costR_pow_lt_of_lt hh.le hr h1).le
      · rw [h1]
    linarith

/-- `2^a < n_opt` forces `2^a·h < S` (for `h > 0`). -/
lemma pow_mul_lt_S_of_lt_nopt {S h : ℝ} (hh : 0 < h) {a : ℕ} (ha : 2 ^ a < nopt S h) :
    2 ^ a * h < S := by
  unfold nopt at ha
  have hak : a < kstarR S h := by
    by_contra hc
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hc)
    omega
  have h1 := kstar_mul_lt_S hh (by omega : 1 ≤ kstarR S h)
  have h2 : (2 : ℝ) ^ a < 2 ^ kstarR S h := pow_lt_pow_right₀ (by norm_num) hak
  nlinarith

/-- **Paper 1, Theorem `thm:latency`(a), first claim.** If `N ≥ n_opt`, the minimisers of
`c` over `{1, …, N}` are the minimisers of Theorem `thm:batch` that do not exceed `N`. -/
theorem latency_a_ge {S h : ℝ} (hS : 0 < S) (hh : 0 < h) {N : ℕ} (hN : nopt S h ≤ N) :
    {n | IsMinUpTo (costR S h) N n} = {n | IsMinimiserR S h n ∧ n ≤ N} := by
  ext n
  exact isMinUpTo_iff_of_global (nopt_isMinimiserR hS.le hh) hN n

/-- **Paper 1, Theorem `thm:latency`(a), second claim.** If `N < n_opt` and `N = 2^a`, then
`N` is the unique minimiser of `c` over `{1, …, N}`. -/
theorem latency_a_pow {S h : ℝ} (hS : 0 < S) (hh : 0 < h) {N a : ℕ} (hNa : N = 2 ^ a)
    (hN : N < nopt S h) : {n | IsMinUpTo (costR S h) N n} = {N} := by
  subst hNa
  have hr := pow_mul_lt_S_of_lt_nopt hh hN
  ext n
  change IsMinUpTo (costR S h) (2 ^ a) n ↔ n = 2 ^ a
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_contra hne
    have := costR_pow_lt_of_le_pow hS hh hr h1 h2 hne
    have := h3 (2 ^ a) Nat.one_le_two_pow le_rfl
    linarith
  · rintro rfl
    refine ⟨Nat.one_le_two_pow, le_rfl, fun m hm1 hm2 => ?_⟩
    rcases eq_or_ne m (2 ^ a) with rfl | hne
    · exact le_rfl
    · exact (costR_pow_lt_of_le_pow hS hh hr hm1 hm2 hne).le

section NotPow

variable {S h : ℝ} {N : ℕ}

/-- Setting of `thm:latency`(a), third case: `a = ⌊log₂ N⌋` gives `2^a < N < 2^(a+1)`. -/
lemma log_bounds_of_not_pow (hN1 : 1 ≤ N) (hnp : ∀ k, N ≠ 2 ^ k) :
    2 ^ Nat.log 2 N < N ∧ N < 2 ^ (Nat.log 2 N + 1) :=
  ⟨lt_of_le_of_ne (Nat.pow_log_le_self 2 (by omega)) (fun h => hnp _ h.symm),
    Nat.lt_pow_succ_log_self (by norm_num) N⟩

/-- On `(2^a, N]`, `c(N) ≤ c(m)`, strictly if `m < N` (`S > 0`). -/
lemma costR_N_le (hS : 0 < S) (hN1 : 1 ≤ N) (hnp : ∀ k, N ≠ 2 ^ k) {m : ℕ}
    (hm1 : 2 ^ Nat.log 2 N < m) (hm2 : m ≤ N) :
    costR S h N ≤ costR S h m ∧ (m < N → costR S h N < costR S h m) := by
  obtain ⟨hlo, hhi⟩ := log_bounds_of_not_pow hN1 hnp
  have hcN : Nat.clog 2 N = Nat.log 2 N + 1 := clog_eq_succ hlo hhi.le
  have hcm : Nat.clog 2 m = Nat.log 2 N + 1 := clog_eq_succ hm1 (by omega)
  unfold costR
  rw [hcN, hcm]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmN : (m : ℝ) ≤ N := by exact_mod_cast hm2
  refine ⟨by have := div_le_div_of_nonneg_left hS.le hm0 hmN; linarith, fun hlt => ?_⟩
  have hmN' : (m : ℝ) < N := by exact_mod_cast hlt
  have := div_lt_div_of_pos_left hS hm0 hmN'
  linarith

/-- `c(N) − c(2^a) = h − S(2^(−a) − 1/N)` with `a = ⌊log₂ N⌋`. -/
lemma costR_N_sub_pow (hN1 : 1 ≤ N) (hnp : ∀ k, N ≠ 2 ^ k) :
    costR S h N - costR S h (2 ^ Nat.log 2 N) =
      h - S * (((2 : ℝ) ^ Nat.log 2 N)⁻¹ - (N : ℝ)⁻¹) := by
  obtain ⟨hlo, hhi⟩ := log_bounds_of_not_pow hN1 hnp
  rw [costR_pow]
  unfold costR
  rw [clog_eq_succ hlo hhi.le]
  push_cast
  ring

lemma pow_log_ne (hnp : ∀ k, N ≠ 2 ^ k) : 2 ^ Nat.log 2 N ≠ N := fun h => hnp _ h.symm

variable (hS : 0 < S) (hh : 0 < h) (hN1 : 1 ≤ N) (hN : N < nopt S h) (hnp : ∀ k, N ≠ 2 ^ k)
include hS hh hN1 hN hnp

/-- **Paper 1, Theorem `thm:latency`(a), third case, first claim.** If `1 ≤ N < n_opt` is
not a power of two and `a = ⌊log₂ N⌋`, every minimiser of `c` over `{1, …, N}` lies in
`{2^a, N}`. -/
theorem latency_a_subset :
    {n | IsMinUpTo (costR S h) N n} ⊆ {2 ^ Nat.log 2 N, N} := by
  obtain ⟨hlo, hhi⟩ := log_bounds_of_not_pow hN1 hnp
  have hr := pow_mul_lt_S_of_lt_nopt hh (hlo.trans hN)
  rintro n ⟨h1, h2, h3⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_contra hc
  replace hc := not_or.mp hc
  rcases le_or_gt n (2 ^ Nat.log 2 N) with hle | hgt
  · have := costR_pow_lt_of_le_pow hS hh hr h1 hle hc.1
    have := h3 _ Nat.one_le_two_pow hlo.le
    linarith
  · have := (costR_N_le (h := h) hS hN1 hnp hgt h2).2 (by omega)
    have := h3 N hN1 le_rfl
    linarith

lemma latency_a_lower {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ N) :
    costR S h (2 ^ Nat.log 2 N) ≤ costR S h m ∨ costR S h N ≤ costR S h m := by
  obtain ⟨hlo, hhi⟩ := log_bounds_of_not_pow hN1 hnp
  have hr := pow_mul_lt_S_of_lt_nopt hh (hlo.trans hN)
  rcases le_or_gt m (2 ^ Nat.log 2 N) with hle | hgt
  · left
    rcases eq_or_ne m (2 ^ Nat.log 2 N) with rfl | hne
    · exact le_rfl
    · exact (costR_pow_lt_of_le_pow hS hh hr hm1 hle hne).le
  · exact Or.inr (costR_N_le hS hN1 hnp hgt hm2).1

lemma latency_a_mem_pow :
    2 ^ Nat.log 2 N ∈ {n | IsMinUpTo (costR S h) N n} ↔
      costR S h (2 ^ Nat.log 2 N) ≤ costR S h N := by
  obtain ⟨hlo, hhi⟩ := log_bounds_of_not_pow hN1 hnp
  constructor
  · rintro ⟨_, _, h3⟩
    exact h3 N hN1 le_rfl
  · intro hle
    refine ⟨Nat.one_le_two_pow, hlo.le, fun m hm1 hm2 => ?_⟩
    rcases latency_a_lower hS hh hN1 hN hnp hm1 hm2 with h1 | h1
    · exact h1
    · exact hle.trans h1

lemma latency_a_mem_N :
    N ∈ {n | IsMinUpTo (costR S h) N n} ↔ costR S h N ≤ costR S h (2 ^ Nat.log 2 N) := by
  constructor
  · rintro ⟨_, _, h3⟩
    exact h3 _ Nat.one_le_two_pow (log_bounds_of_not_pow hN1 hnp).1.le
  · intro hle
    refine ⟨hN1, le_rfl, fun m hm1 hm2 => ?_⟩
    rcases latency_a_lower hS hh hN1 hN hnp hm1 hm2 with h1 | h1
    · exact hle.trans h1
    · exact h1

/-- **Paper 1, Theorem `thm:latency`(a), third case: `N` alone.** `N` is the unique
minimiser of `c` over `{1, …, N}` iff `S(2^(−a) − 1/N) > h`, `a = ⌊log₂ N⌋`. -/
theorem latency_a_N_unique_iff :
    {n | IsMinUpTo (costR S h) N n} = {N} ↔
      h < S * (((2 : ℝ) ^ Nat.log 2 N)⁻¹ - (N : ℝ)⁻¹) := by
  have hsub := latency_a_subset hS hh hN1 hN hnp
  have hne := pow_log_ne hnp
  have hd := costR_N_sub_pow (S := S) (h := h) hN1 hnp
  have hpow := latency_a_mem_pow hS hh hN1 hN hnp
  have hNm := latency_a_mem_N hS hh hN1 hN hnp
  constructor
  · intro hset
    have h1 : N ∈ {n | IsMinUpTo (costR S h) N n} := by rw [hset]; rfl
    have h2 : 2 ^ Nat.log 2 N ∉ {n | IsMinUpTo (costR S h) N n} := by
      rw [hset, Set.mem_singleton_iff]; exact hne
    rw [hpow] at h2
    linarith [not_le.mp h2]
  · intro hlt
    have hNin : N ∈ {n | IsMinUpTo (costR S h) N n} := hNm.2 (by linarith)
    have hpout : 2 ^ Nat.log 2 N ∉ {n | IsMinUpTo (costR S h) N n} := by
      rw [hpow]; intro hle; linarith
    apply Set.Subset.antisymm
    · intro n hn
      rcases hsub hn with h1 | h1
      · exact absurd (h1 ▸ hn) hpout
      · exact h1
    · rintro n rfl; exact hNin

/-- **Paper 1, Theorem `thm:latency`(a), third case: `2^a` alone.** `2^a` is the unique
minimiser of `c` over `{1, …, N}` iff `S(2^(−a) − 1/N) < h`, `a = ⌊log₂ N⌋`. -/
theorem latency_a_pow_unique_iff :
    {n | IsMinUpTo (costR S h) N n} = {2 ^ Nat.log 2 N} ↔
      S * (((2 : ℝ) ^ Nat.log 2 N)⁻¹ - (N : ℝ)⁻¹) < h := by
  have hsub := latency_a_subset hS hh hN1 hN hnp
  have hne := pow_log_ne hnp
  have hd := costR_N_sub_pow (S := S) (h := h) hN1 hnp
  have hpow := latency_a_mem_pow hS hh hN1 hN hnp
  have hNm := latency_a_mem_N hS hh hN1 hN hnp
  constructor
  · intro hset
    have h1 : N ∉ {n | IsMinUpTo (costR S h) N n} := by
      rw [hset, Set.mem_singleton_iff]; exact hne.symm
    rw [hNm] at h1
    linarith [not_le.mp h1]
  · intro hlt
    have hpin : 2 ^ Nat.log 2 N ∈ {n | IsMinUpTo (costR S h) N n} := hpow.2 (by linarith)
    have hNout : N ∉ {n | IsMinUpTo (costR S h) N n} := by
      rw [hNm]; intro hle; linarith
    apply Set.Subset.antisymm
    · intro n hn
      rcases hsub hn with h1 | h1
      · exact h1
      · rw [Set.mem_singleton_iff] at h1; exact absurd (h1 ▸ hn) hNout
    · rintro n rfl; exact hpin

/-- **Paper 1, Theorem `thm:latency`(a), third case: tie.** Both `2^a` and `N` are
minimisers (and they are the only ones) iff `S(2^(−a) − 1/N) = h`, `a = ⌊log₂ N⌋`. -/
theorem latency_a_both_iff :
    {n | IsMinUpTo (costR S h) N n} = {2 ^ Nat.log 2 N, N} ↔
      S * (((2 : ℝ) ^ Nat.log 2 N)⁻¹ - (N : ℝ)⁻¹) = h := by
  have hsub := latency_a_subset hS hh hN1 hN hnp
  have hd := costR_N_sub_pow (S := S) (h := h) hN1 hnp
  have hpow := latency_a_mem_pow hS hh hN1 hN hnp
  have hNm := latency_a_mem_N hS hh hN1 hN hnp
  constructor
  · intro hset
    have h1 : N ∈ {n | IsMinUpTo (costR S h) N n} := by
      rw [hset]; exact Set.mem_insert_of_mem _ rfl
    have h2 : 2 ^ Nat.log 2 N ∈ {n | IsMinUpTo (costR S h) N n} := by
      rw [hset]; exact Set.mem_insert _ _
    rw [hNm] at h1
    rw [hpow] at h2
    linarith
  · intro heq
    apply Set.Subset.antisymm hsub
    intro n hn
    rcases hn with rfl | hn
    · exact hpow.2 (by linarith)
    · rw [Set.mem_singleton_iff] at hn; subst hn; exact hNm.2 (by linarith)

end NotPow

/-! ### Non-vacuity: the paper's example (LC-H1, `S = 3373`, `h = 32`, `N = 5`) -/

lemma five_lt_nopt_lch1 : 5 < nopt (3373 : ℝ) 32 := by
  have hk : 3 ≤ kstarR (3373 : ℝ) 32 := (le_kstarR_iff 3373 32 (by norm_num)).2 (by norm_num)
  unfold nopt
  calc 5 < 2 ^ 3 := by norm_num
    _ ≤ 2 ^ kstarR (3373 : ℝ) 32 := Nat.pow_le_pow_right (by norm_num) hk

/-- Paper 1, Example after Theorem `thm:latency` (padded trees): for LC-H1 (`S = 3373`,
`h = 32`) and `N = 5`, `S(2^(−2) − 1/5) > h`, so `n = 5` is the unique constrained
minimiser of `c`. (Shows the hypotheses of `latency_a_N_unique_iff` are satisfiable.) -/
theorem latency_example_padded : {n | IsMinUpTo (costR 3373 32) 5 n} = {5} := by
  have hnp : ∀ k, (5 : ℕ) ≠ 2 ^ k := by
    intro k hk5
    rcases lt_or_ge k 3 with hk3 | hk3
    · interval_cases k <;> norm_num at hk5
    · have : (8 : ℕ) ≤ 2 ^ k := by
        calc (8 : ℕ) = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
      omega
  have hlog : Nat.log 2 5 = 2 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  refine (latency_a_N_unique_iff (by norm_num) (by norm_num) (by norm_num)
    five_lt_nopt_lch1 hnp).2 ?_
  rw [hlog]
  norm_num

/-- Paper 1, Example after Theorem `thm:latency` (complete unpadded trees): for LC-H1 and
`N = 5`, `n = 5` is the unique constrained minimiser of `b`. -/
theorem latency_example_complete : {n | IsMinUpTo (bcomplete 3373 32) 5 n} = {5} :=
  latency_b_lt (by norm_num) (by norm_num) five_lt_nopt_lch1

end LeanBatching
