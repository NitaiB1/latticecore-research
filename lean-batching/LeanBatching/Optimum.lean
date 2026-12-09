/-
  Theorem 1 of the paper (exact discrete optimum, padded trees), in full,
  over ℕ and ℚ.

  With `S h : ℕ`, `S > 0`, `h > 0` and `r = S / h`:
  (a) every minimiser of `c` over `n ≥ 1` is a power of two, because
      `c(2^⌈log₂ n⌉) < c(n)` whenever `n` is not a power of two;
  (b) `2^{k*}` is a minimiser, where `k* = max{0, ⌈log₂ r⌉ − 1}`;
  (c) the set of minimisers is exactly `{2^{k*}}`, or `{2^{k*}, 2^{k*+1}}`
      when `r = 2^{k*+1}` (i.e. when `r ≥ 2` is a power of two);
  (d) if `r > 1`, `2^{k*}` is the unique power of two in `[r/2, r)`.
  The location clause `2^{k*} ∈ {2^⌊log₂ x*⌋, 2^⌈log₂ x*⌉}` is in
  `LeanBatching/Relaxation.lean`.
-/
import LeanBatching.Batching

namespace LeanBatching

/-! ### Definitions -/

/-- `n` is a minimiser of the per-record cost over all batch sizes `n ≥ 1`. -/
def IsMinimiser (S h n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → cost S h n ≤ cost S h m

/-- The paper's `k* = max{0, ⌈log₂ r⌉ − 1}` with `r = S / h ∈ ℚ`.
Mathlib's `Int.clog 2 r` is the least integer `k` with `r ≤ 2^k`, which is
`⌈log₂ r⌉` for `r > 0` (see `kstar_eq_max_ceil_logb` for the statement with
the real logarithm), and `Int.toNat z = max 0 z`. -/
def kstar (S h : ℕ) : ℕ := (Int.clog 2 ((S : ℚ) / h) - 1).toNat

/-! ### Relating `k*` to the hypothesis form `2^k·h < S ≤ 2^(k+1)·h` -/

lemma div_le_two_pow_iff {S h : ℕ} (hh : 0 < h) (k : ℕ) :
    (S : ℚ) / h ≤ 2 ^ k ↔ S ≤ 2 ^ k * h := by
  rw [div_le_iff₀ (by exact_mod_cast hh)]
  norm_cast

lemma two_pow_lt_div_iff {S h : ℕ} (hh : 0 < h) (k : ℕ) :
    (2 : ℚ) ^ k < (S : ℚ) / h ↔ 2 ^ k * h < S := by
  rw [lt_div_iff₀ (by exact_mod_cast hh)]
  norm_cast

/-- Defining property of `k*`: it is the least `k ≥ 0` with `S ≤ 2^(k+1)·h`.
That is, `S ≤ 2^(k*+1)·h`, and `2^{k*}·h < S` whenever `k* > 0`. -/
theorem kstar_spec {S h : ℕ} (hh : 0 < h) :
    S ≤ 2 ^ (kstar S h + 1) * h ∧ (0 < kstar S h → 2 ^ kstar S h * h < S) := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp [kstar]
  have hr : (0 : ℚ) < (S : ℚ) / h := by
    have : (0 : ℚ) < S := by exact_mod_cast hS
    have : (0 : ℚ) < h := by exact_mod_cast hh
    positivity
  have hle : ∀ k : ℕ, (S : ℚ) / h ≤ 2 ^ k ↔ Int.clog 2 ((S : ℚ) / h) ≤ k := by
    intro k
    have := Int.le_zpow_iff_clog_le (R := ℚ) (b := 2) one_lt_two (x := (k : ℤ)) hr
    simpa [zpow_natCast] using this
  have hlt : ∀ k : ℕ, (2 : ℚ) ^ k < (S : ℚ) / h ↔ (k : ℤ) < Int.clog 2 ((S : ℚ) / h) := by
    intro k
    have := Int.zpow_lt_iff_lt_clog (R := ℚ) (b := 2) one_lt_two (x := (k : ℤ)) hr
    simpa [zpow_natCast] using this
  refine ⟨?_, fun hk => ?_⟩
  · rw [← div_le_two_pow_iff hh, hle]
    unfold kstar
    omega
  · rw [← two_pow_lt_div_iff hh, hlt]
    unfold kstar at hk ⊢
    omega

/-- If `r ≤ 1` then `k* = 0`. -/
theorem kstar_eq_zero_of_le {S h : ℕ} (hh : 0 < h) (hSh : S ≤ h) : kstar S h = 0 := by
  by_contra hne
  have h1 := (kstar_spec (S := S) hh).2 (Nat.pos_of_ne_zero hne)
  have h2 : h ≤ 2 ^ kstar S h * h := Nat.le_mul_of_pos_left h (Nat.two_pow_pos _)
  omega

/-- If `r > 1` then `2^{k*}·h < S ≤ 2^(k*+1)·h`. -/
theorem kstar_bounds {S h : ℕ} (hh : 0 < h) (hhS : h < S) :
    2 ^ kstar S h * h < S ∧ S ≤ 2 ^ (kstar S h + 1) * h := by
  refine ⟨?_, (kstar_spec hh).1⟩
  rcases Nat.eq_zero_or_pos (kstar S h) with h0 | hpos
  · rw [h0]; simpa using hhS
  · exact (kstar_spec hh).2 hpos

/-- For `r > 1`, the hypothesis of `batching_optimum` determines `k` uniquely,
and it is the paper's `k*`. -/
theorem eq_kstar_iff {S h : ℕ} (hh : 0 < h) (hhS : h < S) (k : ℕ) :
    k = kstar S h ↔ 2 ^ k * h < S ∧ S ≤ 2 ^ (k + 1) * h := by
  constructor
  · rintro rfl; exact kstar_bounds hh hhS
  · rintro ⟨hlo, hhi⟩
    obtain ⟨hlo', hhi'⟩ := kstar_bounds hh hhS
    have a1 : 2 ^ k < 2 ^ (kstar S h + 1) :=
      Nat.lt_of_mul_lt_mul_right (a := h) (lt_of_lt_of_le hlo hhi')
    have a2 : 2 ^ kstar S h < 2 ^ (k + 1) :=
      Nat.lt_of_mul_lt_mul_right (a := h) (lt_of_lt_of_le hlo' hhi)
    rw [Nat.pow_lt_pow_iff_right (by norm_num)] at a1 a2
    omega

/-- `k*` written with the real base-2 logarithm, exactly as in the paper:
`k* = max{0, ⌈log₂ r⌉ − 1}`. -/
theorem kstar_eq_max_ceil_logb (S h : ℕ) (hh : 0 < h) :
    (kstar S h : ℤ) = max 0 (⌈Real.logb 2 ((S : ℝ) / h)⌉ - 1) := by
  have hceil : ⌈Real.logb 2 ((S : ℝ) / h)⌉ = Int.clog 2 ((S : ℝ) / h) := by
    have := Real.ceil_logb_natCast (b := 2) (r := (S : ℝ) / h) (by positivity)
    simpa using this
  have hcl : Int.clog 2 ((S : ℝ) / h) = Int.clog 2 ((S : ℚ) / h) := by
    rcases Nat.eq_zero_or_pos S with rfl | hS
    · simp
    have hrq : (0 : ℚ) < (S : ℚ) / h := by
      have : (0 : ℚ) < S := by exact_mod_cast hS
      have : (0 : ℚ) < h := by exact_mod_cast hh
      positivity
    have hrr : (0 : ℝ) < (S : ℝ) / h := by
      have : (0 : ℝ) < S := by exact_mod_cast hS
      have : (0 : ℝ) < h := by exact_mod_cast hh
      positivity
    have key : ∀ x : ℤ, ((S : ℝ) / h ≤ (2 : ℝ) ^ x ↔ (S : ℚ) / h ≤ (2 : ℚ) ^ x) := by
      intro x
      have : ((S : ℝ) / h ≤ (2 : ℝ) ^ x) ↔ (((S : ℚ) / h : ℚ) : ℝ) ≤ (((2 : ℚ) ^ x : ℚ) : ℝ) := by
        push_cast; rfl
      rw [this, Rat.cast_le]
    apply le_antisymm
    · rw [← Int.le_zpow_iff_clog_le (b := 2) one_lt_two hrr]
      push_cast
      rw [key]
      have := Int.self_le_zpow_clog (R := ℚ) (b := 2) one_lt_two ((S : ℚ) / h)
      simpa using this
    · rw [← Int.le_zpow_iff_clog_le (b := 2) one_lt_two hrq]
      push_cast
      rw [← key]
      have := Int.self_le_zpow_clog (R := ℝ) (b := 2) one_lt_two ((S : ℝ) / h)
      simpa using this
  rw [hceil, hcl]
  unfold kstar
  omega

/-! ### Forward differences along powers of two -/

lemma cost_pow_succ_sub (S h j : ℕ) :
    cost S h (2 ^ (j + 1)) - cost S h (2 ^ j) = h - (S : ℚ) / 2 ^ (j + 1) := by
  rw [cost_pow, cost_pow]
  push_cast
  field_simp
  ring

lemma cost_pow_succ_lt {S h j : ℕ} (hlt : 2 ^ (j + 1) * h < S) :
    cost S h (2 ^ (j + 1)) < cost S h (2 ^ j) := by
  have hd := cost_pow_succ_sub S h j
  have h1 : (2 : ℚ) ^ (j + 1) * h < S := by exact_mod_cast hlt
  have h2 : (h : ℚ) < (S : ℚ) / 2 ^ (j + 1) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  linarith

lemma cost_pow_lt_succ {S h j : ℕ} (hlt : S < 2 ^ (j + 1) * h) :
    cost S h (2 ^ j) < cost S h (2 ^ (j + 1)) := by
  have hd := cost_pow_succ_sub S h j
  have h1 : (S : ℚ) < 2 ^ (j + 1) * h := by exact_mod_cast hlt
  have h2 : (S : ℚ) / 2 ^ (j + 1) < h := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

lemma cost_pow_le_succ {S h j : ℕ} (hle : S ≤ 2 ^ (j + 1) * h) :
    cost S h (2 ^ j) ≤ cost S h (2 ^ (j + 1)) := by
  have hd := cost_pow_succ_sub S h j
  have h1 : (S : ℚ) ≤ 2 ^ (j + 1) * h := by exact_mod_cast hle
  have h2 : (S : ℚ) / 2 ^ (j + 1) ≤ h := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-- Ties between consecutive powers of two: `c(2^(j+1)) = c(2^j)` iff
`S = 2^(j+1)·h`. -/
lemma cost_pow_succ_eq_iff {S h j : ℕ} :
    cost S h (2 ^ (j + 1)) = cost S h (2 ^ j) ↔ S = 2 ^ (j + 1) * h := by
  have hd := cost_pow_succ_sub S h j
  have hp : (0 : ℚ) < 2 ^ (j + 1) := by positivity
  constructor
  · intro heq
    have h1 : (h : ℚ) = (S : ℚ) / 2 ^ (j + 1) := by linarith
    rw [eq_div_iff hp.ne'] at h1
    have h2 : (S : ℚ) = 2 ^ (j + 1) * h := by linarith
    exact_mod_cast h2
  · intro hS
    have h1 : (S : ℚ) = 2 ^ (j + 1) * h := by exact_mod_cast hS
    have h2 : (S : ℚ) / 2 ^ (j + 1) = h := by
      rw [div_eq_iff hp.ne']; linarith
    linarith

/-- Below `k`: if `2^k·h < S`, then `c(2^k) < c(2^j)` for every `j < k`. -/
lemma cost_pow_lt_of_lt {S h k j : ℕ} (hlo : 2 ^ k * h < S) (hjk : j < k) :
    cost S h (2 ^ k) < cost S h (2 ^ j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have step := cost_pow_succ_lt (j := k) hlo
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hj | rfl
    · have hlo' : 2 ^ k * h < S :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))) hlo
      exact step.trans (ih hlo' hj)
    · exact step

/-- Above `k + 1`: if `S ≤ 2^(k+1)·h` and `h > 0`, then `c(2^k) < c(2^j)` for every
`j > k + 1`. -/
lemma cost_pow_lt_of_gt {S h k j : ℕ} (hh : 0 < h) (hhi : S ≤ 2 ^ (k + 1) * h)
    (hkj : k + 1 < j) : cost S h (2 ^ k) < cost S h (2 ^ j) := by
  have hmono : ∀ i, k + 1 ≤ i → cost S h (2 ^ i) < cost S h (2 ^ (i + 1)) := by
    intro i hi
    apply cost_pow_lt_succ
    have : 2 ^ (k + 1) < 2 ^ (i + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have : 2 ^ (k + 1) * h < 2 ^ (i + 1) * h := Nat.mul_lt_mul_of_pos_right this hh
    omega
  have hchain : ∀ j, k + 1 < j → cost S h (2 ^ (k + 1)) < cost S h (2 ^ j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hmono (k + 1) le_rfl
    | succ j hj ih => exact ih.trans (hmono j (by omega))
  exact lt_of_le_of_lt (cost_pow_le_succ hhi) (hchain j hkj)

/-! ### Theorem 1 -/

/-- **Theorem 1 (a), strict form.** If `S > 0`, `n ≥ 1` and `n` is not a power
of two, then `c(2^⌈log₂ n⌉) < c(n)`. -/
theorem cost_pow_clog_lt {S h n : ℕ} (hS : 0 < S) (hn : 1 ≤ n) (hnp : ∀ k, n ≠ 2 ^ k) :
    cost S h (2 ^ Nat.clog 2 n) < cost S h n := by
  rw [cost_pow]
  unfold cost
  have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  have hlt : n < 2 ^ Nat.clog 2 n := lt_of_le_of_ne hle (hnp _)
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hlt' : (n : ℚ) < (2 : ℚ) ^ Nat.clog 2 n := by exact_mod_cast hlt
  have hSq : (0 : ℚ) < S := by exact_mod_cast hS
  have hdiv : (S : ℚ) / 2 ^ Nat.clog 2 n < (S : ℚ) / n :=
    div_lt_div_of_pos_left hSq hnq hlt'
  linarith

/-- **Theorem 1 (a).** If `S > 0`, every minimiser of `c` over `n ≥ 1` is a
power of two. -/
theorem minimiser_pow_two {S h n : ℕ} (hS : 0 < S) (hmin : IsMinimiser S h n) :
    ∃ k, n = 2 ^ k := by
  by_contra hne
  simp only [not_exists] at hne
  have h1 := cost_pow_clog_lt (h := h) hS hmin.1 hne
  have h2 := hmin.2 (2 ^ Nat.clog 2 n) Nat.one_le_two_pow
  exact absurd h2 (not_le.mpr h1)

/-- **Theorem 1 (b).** For `h > 0`, `2^{k*}` minimises `c` over `n ≥ 1`. -/
theorem kstar_isMinimiser {S h : ℕ} (hh : 0 < h) : IsMinimiser S h (2 ^ kstar S h) := by
  refine ⟨Nat.one_le_two_pow, fun m hm => ?_⟩
  rcases le_or_gt S h with hSh | hhS
  · rw [kstar_eq_zero_of_le hh hSh, pow_zero]
    exact no_batching_optimal S h (by omega) m hm
  · obtain ⟨hlo, hhi⟩ := kstar_bounds hh hhS
    exact batching_optimum S h _ hlo hhi m hm

/-- **Theorem 1 (c), exact characterisation of the minimisers.** For `S, h > 0`,
`n` is a minimiser iff `n = 2^{k*}`, or `S = 2^(k*+1)·h` (i.e. `r = 2^{k*+1}`) and
`n = 2^{k*+1}`. -/
theorem isMinimiser_iff {S h n : ℕ} (hS : 0 < S) (hh : 0 < h) :
    IsMinimiser S h n ↔
      n = 2 ^ kstar S h ∨ (S = 2 ^ (kstar S h + 1) * h ∧ n = 2 ^ (kstar S h + 1)) := by
  have hk := kstar_isMinimiser (S := S) hh
  constructor
  · intro hmin
    obtain ⟨j, rfl⟩ := minimiser_pow_two hS hmin
    rcases lt_trichotomy j (kstar S h) with hjk | hjk | hkj
    · exfalso
      have hlo := (kstar_spec (S := S) hh).2 (by omega)
      have h1 := cost_pow_lt_of_lt hlo hjk
      have h2 := hmin.2 _ hk.1
      exact absurd h2 (not_le.mpr h1)
    · left; rw [hjk]
    · rcases (show j = kstar S h + 1 ∨ kstar S h + 1 < j by omega) with rfl | hj
      · right
        refine ⟨?_, rfl⟩
        have h1 := hmin.2 _ hk.1
        have h2 := hk.2 _ hmin.1
        exact cost_pow_succ_eq_iff.mp (le_antisymm h1 h2)
      · exfalso
        have h1 := cost_pow_lt_of_gt hh (kstar_spec (S := S) hh).1 hj
        have h2 := hmin.2 _ hk.1
        exact absurd h2 (not_le.mpr h1)
  · rintro (rfl | ⟨hS', rfl⟩)
    · exact hk
    · refine ⟨Nat.one_le_two_pow, fun m hm => ?_⟩
      rw [cost_pow_succ_eq_iff.mpr hS']
      exact hk.2 m hm

/-- **Theorem 1 (c), set form.** The set of minimisers is `{2^{k*}}`, except when
`r = 2^{k*+1}`, in which case it is exactly `{2^{k*}, 2^{k*+1}}`. -/
theorem minimisers_eq {S h : ℕ} (hS : 0 < S) (hh : 0 < h) :
    {n | IsMinimiser S h n} =
      if S = 2 ^ (kstar S h + 1) * h then {2 ^ kstar S h, 2 ^ (kstar S h + 1)}
      else {2 ^ kstar S h} := by
  ext n
  change IsMinimiser S h n ↔ _
  rw [isMinimiser_iff hS hh]
  split_ifs with ht
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h1 => h1.imp id (fun h2 => h2.2), fun h1 => h1.imp id (fun h2 => ⟨ht, h2⟩)⟩
  · simp only [Set.mem_singleton_iff]
    exact ⟨fun h1 => h1.resolve_right (fun h2 => ht h2.1), Or.inl⟩

/-- **Theorem 1 (c), uniqueness.** Outside the tie case the minimiser is unique. -/
theorem minimiser_unique {S h n : ℕ} (hS : 0 < S) (hh : 0 < h)
    (hnt : S ≠ 2 ^ (kstar S h + 1) * h) (hmin : IsMinimiser S h n) :
    n = 2 ^ kstar S h := by
  rcases (isMinimiser_iff hS hh).mp hmin with h1 | ⟨h1, _⟩
  · exact h1
  · exact absurd h1 hnt

/-- The tie case `S = 2^(k*+1)·h` happens exactly when `S = 2^j·h` for some
`j ≥ 1`. -/
theorem tie_iff {S h : ℕ} (hh : 0 < h) :
    S = 2 ^ (kstar S h + 1) * h ↔ ∃ j, 1 ≤ j ∧ S = 2 ^ j * h := by
  constructor
  · intro hS; exact ⟨kstar S h + 1, by omega, hS⟩
  · rintro ⟨j, hj, hS⟩
    have hhS : h < S := by
      rw [hS]
      have : 2 ≤ 2 ^ j := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
      nlinarith
    have hj' : j - 1 + 1 = j := by omega
    have hk := (eq_kstar_iff hh hhS (j - 1)).mpr (by
      rw [hj']
      constructor
      · rw [hS]
        apply Nat.mul_lt_mul_of_pos_right _ hh
        exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      · exact hS.le)
    rw [← hk, hj']
    exact hS

/-- The tie case in the paper's wording: `r = 2^{k*+1}` iff `r ≥ 2` is a
(possibly negative-exponent) power of two. -/
theorem tie_iff_rat {S h : ℕ} (hh : 0 < h) :
    (S : ℚ) / h = 2 ^ (kstar S h + 1) ↔ 2 ≤ (S : ℚ) / h ∧ ∃ j : ℤ, (S : ℚ) / h = 2 ^ j := by
  have hhq : (0 : ℚ) < h := by exact_mod_cast hh
  have hconv : ∀ j : ℕ, (S : ℚ) / h = 2 ^ j ↔ S = 2 ^ j * h := by
    intro j
    rw [div_eq_iff hhq.ne']
    norm_cast
  constructor
  · intro hr
    refine ⟨?_, (kstar S h + 1 : ℕ), by rw [hr, zpow_natCast]⟩
    rw [hr]
    calc (2 : ℚ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (kstar S h + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  · rintro ⟨h2, j, hj⟩
    have hj1 : 1 ≤ j := by
      have : (2 : ℚ) ^ (1 : ℤ) ≤ 2 ^ j := by rw [← hj]; simpa using h2
      exact (zpow_le_zpow_iff_right₀ (by norm_num)).mp this
    have hjn : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
    have hr : (S : ℚ) / h = 2 ^ j.toNat := by rw [hj, ← zpow_natCast, hjn]
    rw [hconv] at hr ⊢
    exact (tie_iff hh).mpr ⟨j.toNat, by omega, hr⟩

/-- **Theorem 1 (d).** If `r > 1`, then `2^{k*} ∈ [r/2, r)`, and it is the only
power of two `2^j` (`j ∈ ℤ`) in `[r/2, r)`. -/
theorem kstar_octave {S h : ℕ} (hh : 0 < h) (hhS : h < S) :
    (S : ℚ) / h / 2 ≤ 2 ^ kstar S h ∧ (2 : ℚ) ^ kstar S h < (S : ℚ) / h ∧
      ∀ j : ℤ, (S : ℚ) / h / 2 ≤ 2 ^ j → (2 : ℚ) ^ j < (S : ℚ) / h → j = kstar S h := by
  obtain ⟨hlo, hhi⟩ := kstar_bounds hh hhS
  have hlo' := (two_pow_lt_div_iff hh _).mpr hlo
  have hhi' := (div_le_two_pow_iff hh _).mpr hhi
  refine ⟨?_, hlo', ?_⟩
  · rw [pow_succ] at hhi'; linarith
  · intro j hj1 hj2
    have a1 : (2 : ℚ) ^ j < 2 ^ ((kstar S h : ℤ) + 1) := by
      have e : ((kstar S h : ℤ) + 1) = ((kstar S h + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e, zpow_natCast]; linarith
    have a2 : (2 : ℚ) ^ (kstar S h : ℤ) < 2 ^ (j + 1) := by
      rw [zpow_natCast, zpow_add_one₀ (by norm_num)]; linarith
    rw [zpow_lt_zpow_iff_right₀ (by norm_num)] at a1 a2
    omega

end LeanBatching
