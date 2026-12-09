/-
  Theorem 1 (`thm:batch`) and Corollary 1 (`cor:bounds`) of paper 1 for REAL
  `S > 0`, `h > 0`, as stated in the paper (the files `Optimum.lean`,
  `Relaxation.lean`, `Corollary.lean` prove them for natural `S`, `h`).

  Per-record cost `c(n) = S/n + h·⌈log₂ n⌉` (`costR`), `r = S/h`,
  `k* = max{0, ⌈log₂ r⌉ − 1}` (`kstarR`), `n_opt = 2^{k*}` (`nopt`) and the
  optimal cost `F(S) = c(n_opt)` (`Fopt`).

  Theorem 1: `kstarR_eq_max_ceil_logb`, `nopt_isMinimiserR`,
  `minimiserR_pow_two`, `isMinimiserR_iff`, `minimisersR_eq`,
  `minimiserR_unique_iff`, `minimiserR_unique_iff'`, `tieR_iff`, `nopt_octave`,
  `nopt_mem_floor_ceil`; last sentence (failure range of (ii) for `0 < r ≤ 1`):
  `nopt_not_mem_floor_ceil_iff`, `nopt_not_mem_floor_ceil_of_le`,
  `nopt_mem_floor_ceil_of_gt`, `nopt_mem_floor_ceil_iff`.
  Corollary 1: `corR_ratio`, `corR_gap_eq`, `corR_gap_nonneg`, `corR_gap_le`,
  `corR_gap_eq_iff_pow`, `FoptR_bounds`, `FoptR_eq_upper_iff`, `corR_gain`,
  and `Fopt_le`, `Fopt_isLeast` (`F` is the minimum value).
  Bridge to the ℕ development: `costR_natCast`, `kstarR_natCast`,
  `isMinimiserR_natCast`, `nopt_natCast`, `Fopt_natCast`.
-/
import LeanBatching.Corollary

namespace LeanBatching

open Real

/-! ### Definitions -/

/-- Per-record padded R2 cost `c(n) = S/n + h·⌈log₂ n⌉` for real `S`, `h`. -/
noncomputable def costR (S h : ℝ) (n : ℕ) : ℝ := S / n + h * (Nat.clog 2 n : ℝ)

/-- `k* = max{0, ⌈log₂ r⌉ − 1}` with `r = S/h` (see `kstarR_eq_max_ceil_logb`).
`Int.clog 2 r` is the least integer `k` with `r ≤ 2^k`, and `Int.toNat z = max 0 z`. -/
noncomputable def kstarR (S h : ℝ) : ℕ := (Int.clog 2 (S / h) - 1).toNat

/-- `n` minimises the real cost over all batch sizes `n ≥ 1`. -/
def IsMinimiserR (S h : ℝ) (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ m, 1 ≤ m → costR S h n ≤ costR S h m

/-- The optimal batch size `n_opt = 2^{k*}`. -/
noncomputable def nopt (S h : ℝ) : ℕ := 2 ^ kstarR S h

/-- The optimal per-record cost `F(S) = c(n_opt)`. -/
noncomputable def Fopt (S h : ℝ) : ℝ := costR S h (nopt S h)

/-! ### Basic facts on `costR` -/

lemma costR_pow (S h : ℝ) (j : ℕ) : costR S h (2 ^ j) = S / 2 ^ j + h * j := by
  unfold costR
  rw [Nat.clog_pow 2 j (by norm_num)]
  push_cast
  ring

lemma costR_one (S h : ℝ) : costR S h 1 = S := by
  unfold costR
  simp

lemma nopt_cast (S h : ℝ) : (nopt S h : ℝ) = 2 ^ kstarR S h := by
  unfold nopt
  push_cast
  ring

lemma Fopt_eq (S h : ℝ) : Fopt S h = S / 2 ^ kstarR S h + h * kstarR S h := by
  unfold Fopt nopt
  exact costR_pow S h _

/-- `F(S) = f(2^{k*})`: on powers of two the relaxation agrees with `c`. -/
lemma Fopt_eq_frel (S h : ℝ) : Fopt S h = frel S h (2 ^ kstarR S h) := by
  rw [Fopt_eq, frel_two_pow]

/-- Step 1: within an octave the right end wins (`S ≥ 0`). -/
lemma costR_pow_clog_le {S : ℝ} (h : ℝ) (hS : 0 ≤ S) {n : ℕ} (hn : 1 ≤ n) :
    costR S h (2 ^ Nat.clog 2 n) ≤ costR S h n := by
  rw [costR_pow]
  unfold costR
  have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hle' : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by exact_mod_cast hle
  have hdiv : S / 2 ^ Nat.clog 2 n ≤ S / n := div_le_div_of_nonneg_left hS hnr hle'
  linarith

/-- Step 1, strict: if `S > 0` and `n` is not a power of two, `c(2^⌈log₂ n⌉) < c(n)`. -/
lemma costR_pow_clog_lt {S : ℝ} (h : ℝ) (hS : 0 < S) {n : ℕ} (hn : 1 ≤ n)
    (hnp : ∀ k, n ≠ 2 ^ k) : costR S h (2 ^ Nat.clog 2 n) < costR S h n := by
  rw [costR_pow]
  unfold costR
  have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  have hlt : n < 2 ^ Nat.clog 2 n := lt_of_le_of_ne hle (hnp _)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt' : (n : ℝ) < (2 : ℝ) ^ Nat.clog 2 n := by exact_mod_cast hlt
  have hdiv : S / 2 ^ Nat.clog 2 n < S / n := div_lt_div_of_pos_left hS hnr hlt'
  linarith

/-! ### Forward differences along powers of two -/

lemma costR_pow_succ_sub (S h : ℝ) (j : ℕ) :
    costR S h (2 ^ (j + 1)) - costR S h (2 ^ j) = h - S / 2 ^ (j + 1) := by
  rw [costR_pow, costR_pow]
  have e : S / 2 ^ j = 2 * (S / 2 ^ (j + 1)) := by
    rw [pow_succ]
    field_simp
  rw [e]
  push_cast
  ring

lemma costR_pow_succ_lt {S h : ℝ} {j : ℕ} (hlt : 2 ^ (j + 1) * h < S) :
    costR S h (2 ^ (j + 1)) < costR S h (2 ^ j) := by
  have hd := costR_pow_succ_sub S h j
  have h2 : h < S / 2 ^ (j + 1) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  linarith

lemma costR_pow_lt_succ {S h : ℝ} {j : ℕ} (hlt : S < 2 ^ (j + 1) * h) :
    costR S h (2 ^ j) < costR S h (2 ^ (j + 1)) := by
  have hd := costR_pow_succ_sub S h j
  have h2 : S / 2 ^ (j + 1) < h := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

lemma costR_pow_le_succ {S h : ℝ} {j : ℕ} (hle : S ≤ 2 ^ (j + 1) * h) :
    costR S h (2 ^ j) ≤ costR S h (2 ^ (j + 1)) := by
  have hd := costR_pow_succ_sub S h j
  have h2 : S / 2 ^ (j + 1) ≤ h := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-- Ties between consecutive powers of two: `c(2^(j+1)) = c(2^j)` iff `S = 2^(j+1)·h`. -/
lemma costR_pow_succ_eq_iff {S h : ℝ} {j : ℕ} :
    costR S h (2 ^ (j + 1)) = costR S h (2 ^ j) ↔ S = 2 ^ (j + 1) * h := by
  have hd := costR_pow_succ_sub S h j
  have hp : (0 : ℝ) < 2 ^ (j + 1) := by positivity
  constructor
  · intro heq
    have h1 : h = S / 2 ^ (j + 1) := by linarith
    rw [eq_div_iff hp.ne'] at h1
    linarith
  · intro hS
    have h2 : S / 2 ^ (j + 1) = h := by
      rw [div_eq_iff hp.ne']; linarith
    linarith

/-- Below `k`: if `2^k·h < S` and `h ≥ 0`, then `c(2^k) < c(2^j)` for `j < k`. -/
lemma costR_pow_lt_of_lt {S h : ℝ} (hh : 0 ≤ h) {k j : ℕ} (hlo : 2 ^ k * h < S)
    (hjk : j < k) : costR S h (2 ^ k) < costR S h (2 ^ j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have step := costR_pow_succ_lt (j := k) hlo
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hj | rfl
    · have hlo' : 2 ^ k * h < S := by
        have h1 : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
        have h2 := mul_le_mul_of_nonneg_right h1 hh
        linarith
      exact step.trans (ih hlo' hj)
    · exact step

/-- Above `k + 1`: if `S ≤ 2^(k+1)·h` and `h > 0`, then `c(2^k) < c(2^j)` for `j > k + 1`. -/
lemma costR_pow_lt_of_gt {S h : ℝ} (hh : 0 < h) {k j : ℕ} (hhi : S ≤ 2 ^ (k + 1) * h)
    (hkj : k + 1 < j) : costR S h (2 ^ k) < costR S h (2 ^ j) := by
  have hmono : ∀ i, k + 1 ≤ i → costR S h (2 ^ i) < costR S h (2 ^ (i + 1)) := by
    intro i hi
    apply costR_pow_lt_succ
    have h1 : (2 : ℝ) ^ (k + 1) < 2 ^ (i + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    have h2 := mul_lt_mul_of_pos_right h1 hh
    linarith
  have hchain : ∀ j, k + 1 < j → costR S h (2 ^ (k + 1)) < costR S h (2 ^ j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hmono (k + 1) le_rfl
    | succ j hj ih => exact ih.trans (hmono j (by omega))
  exact lt_of_le_of_lt (costR_pow_le_succ hhi) (hchain j hkj)

/-! ### `k*` for real `r = S/h` -/

/-- `k* ≤ k ↔ r ≤ 2^(k+1)`: `k*` is the least `k ≥ 0` with `r ≤ 2^(k+1)`
(for every real `S`, `h`). -/
theorem kstarR_le_iff (S h : ℝ) (k : ℕ) : kstarR S h ≤ k ↔ S / h ≤ 2 ^ (k + 1) := by
  rcases le_or_gt (S / h) 0 with hr | hr
  · have h0 : kstarR S h = 0 := by
      unfold kstarR
      rw [Int.clog_of_right_le_zero _ hr]
      rfl
    rw [h0]
    have : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    exact ⟨fun _ => by linarith, fun _ => Nat.zero_le _⟩
  · have key := Int.le_zpow_iff_clog_le (R := ℝ) (b := 2) one_lt_two
      (x := ((k + 1 : ℕ) : ℤ)) hr
    rw [zpow_natCast, Nat.cast_ofNat] at key
    rw [key]
    unfold kstarR
    omega

/-- For `k ≥ 1`: `k ≤ k* ↔ 2^k < r`. -/
theorem le_kstarR_iff (S h : ℝ) {k : ℕ} (hk : 1 ≤ k) : k ≤ kstarR S h ↔ 2 ^ k < S / h := by
  have key := kstarR_le_iff S h (k - 1)
  rw [Nat.sub_add_cancel hk] at key
  constructor
  · intro h1
    by_contra h2
    have := key.mpr (not_lt.mp h2)
    omega
  · intro h1
    by_contra h2
    have := key.mp (by omega)
    linarith

theorem kstarR_spec_hi (S h : ℝ) : S / h ≤ 2 ^ (kstarR S h + 1) :=
  (kstarR_le_iff S h _).mp le_rfl

theorem kstarR_spec_lo (S h : ℝ) (hk : 0 < kstarR S h) : 2 ^ kstarR S h < S / h :=
  (le_kstarR_iff S h hk).mp le_rfl

/-- If `r ≤ 1` then `k* = 0`. -/
theorem kstarR_eq_zero_of_le {S h : ℝ} (hr : S / h ≤ 1) : kstarR S h = 0 := by
  by_contra hne
  have h1 := kstarR_spec_lo S h (Nat.pos_of_ne_zero hne)
  have h2 : (1 : ℝ) ≤ 2 ^ kstarR S h := one_le_pow₀ (by norm_num)
  linarith

/-- If `r > 1` then `2^{k*} < r ≤ 2^{k*+1}`. -/
theorem kstarR_bounds {S h : ℝ} (hr : 1 < S / h) :
    2 ^ kstarR S h < S / h ∧ S / h ≤ 2 ^ (kstarR S h + 1) := by
  refine ⟨?_, kstarR_spec_hi S h⟩
  rcases Nat.eq_zero_or_pos (kstarR S h) with h0 | hpos
  · rw [h0, pow_zero]; exact hr
  · exact kstarR_spec_lo S h hpos

/-- If `r > 1`, `k*` is the unique `k` with `2^k < r ≤ 2^(k+1)`. -/
theorem eq_kstarR_iff {S h : ℝ} (hr : 1 < S / h) (k : ℕ) :
    k = kstarR S h ↔ 2 ^ k < S / h ∧ S / h ≤ 2 ^ (k + 1) := by
  constructor
  · rintro rfl; exact kstarR_bounds hr
  · rintro ⟨hlo, hhi⟩
    have a1 : kstarR S h ≤ k := (kstarR_le_iff S h k).mpr hhi
    have a2 : k ≤ kstarR S h := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · omega
      · exact (le_kstarR_iff S h hpos).mpr hlo
    omega

/-- **Theorem 1, definition of `k*`.** For `r = S/h ≥ 0` (in particular for `S, h > 0`),
`k* = max{0, ⌈log₂ r⌉ − 1}` with the real base-2 logarithm. -/
theorem kstarR_eq_max_ceil_logb {S h : ℝ} (hr : 0 ≤ S / h) :
    (kstarR S h : ℤ) = max 0 (⌈Real.logb 2 (S / h)⌉ - 1) := by
  have hceil : ⌈Real.logb 2 (S / h)⌉ = Int.clog 2 (S / h) := by
    have := Real.ceil_logb_natCast (b := 2) (r := S / h) hr
    simpa using this
  rw [hceil]
  unfold kstarR
  omega

/-! ### Theorem 1 -/

/-- `c(2^{k*}) ≤ c(2^j)` for every `j` (`h > 0`). -/
lemma costR_kstarR_le_pow {S h : ℝ} (hh : 0 < h) (j : ℕ) :
    costR S h (2 ^ kstarR S h) ≤ costR S h (2 ^ j) := by
  have hhi : S ≤ 2 ^ (kstarR S h + 1) * h := by
    rw [← div_le_iff₀ hh]; exact kstarR_spec_hi S h
  rcases lt_trichotomy j (kstarR S h) with hjk | hjk | hkj
  · have hlo : 2 ^ kstarR S h * h < S := by
      rw [← lt_div_iff₀ hh]; exact kstarR_spec_lo S h (by omega)
    exact (costR_pow_lt_of_lt hh.le hlo hjk).le
  · rw [hjk]
  · rcases (show j = kstarR S h + 1 ∨ kstarR S h + 1 < j by omega) with rfl | hj
    · exact costR_pow_le_succ hhi
    · exact (costR_pow_lt_of_gt hh hhi hj).le

/-- **Theorem 1 (`thm:batch`), first claim.** For `S > 0`, `h > 0` (indeed `S ≥ 0`
suffices), `c` attains its minimum over `ℤ_{≥1}` at `n_opt = 2^{k*}`. -/
theorem nopt_isMinimiserR {S h : ℝ} (hS : 0 ≤ S) (hh : 0 < h) :
    IsMinimiserR S h (nopt S h) := by
  unfold nopt
  refine ⟨Nat.one_le_two_pow, fun m hm => ?_⟩
  exact (costR_kstarR_le_pow hh _).trans (costR_pow_clog_le h hS hm)

/-- **Theorem 1 (`thm:batch`), proof step 1.** For `S > 0`, every minimiser is a
power of two. -/
theorem minimiserR_pow_two {S h : ℝ} (hS : 0 < S) {n : ℕ} (hmin : IsMinimiserR S h n) :
    ∃ k, n = 2 ^ k := by
  by_contra hne
  simp only [not_exists] at hne
  have h1 := costR_pow_clog_lt h hS hmin.1 hne
  have h2 := hmin.2 (2 ^ Nat.clog 2 n) Nat.one_le_two_pow
  exact absurd h2 (not_le.mpr h1)

/-- **Theorem 1 (`thm:batch`), exact set of minimisers.** For `S, h > 0`, `n` is a
minimiser iff `n = 2^{k*}`, or `r = 2^{k*+1}` and `n = 2^{k*+1}`. -/
theorem isMinimiserR_iff {S h : ℝ} (hS : 0 < S) (hh : 0 < h) {n : ℕ} :
    IsMinimiserR S h n ↔
      n = nopt S h ∨ (S / h = 2 ^ (kstarR S h + 1) ∧ n = 2 ^ (kstarR S h + 1)) := by
  have hk : IsMinimiserR S h (2 ^ kstarR S h) := nopt_isMinimiserR hS.le hh
  have hhi : S ≤ 2 ^ (kstarR S h + 1) * h := by
    rw [← div_le_iff₀ hh]; exact kstarR_spec_hi S h
  have htie : S / h = 2 ^ (kstarR S h + 1) ↔ S = 2 ^ (kstarR S h + 1) * h :=
    div_eq_iff hh.ne'
  constructor
  · intro hmin
    obtain ⟨j, rfl⟩ := minimiserR_pow_two hS hmin
    rcases lt_trichotomy j (kstarR S h) with hjk | hjk | hkj
    · exfalso
      have hlo : 2 ^ kstarR S h * h < S := by
        rw [← lt_div_iff₀ hh]; exact kstarR_spec_lo S h (by omega)
      have h1 := costR_pow_lt_of_lt hh.le hlo hjk
      have h2 := hmin.2 _ hk.1
      exact absurd h2 (not_le.mpr h1)
    · left; rw [hjk]; rfl
    · rcases (show j = kstarR S h + 1 ∨ kstarR S h + 1 < j by omega) with rfl | hj
      · right
        refine ⟨?_, rfl⟩
        rw [htie]
        have h1 := hmin.2 _ hk.1
        have h2 := hk.2 _ hmin.1
        exact costR_pow_succ_eq_iff.mp (le_antisymm h1 h2)
      · exfalso
        have h1 := costR_pow_lt_of_gt hh hhi hj
        have h2 := hmin.2 _ hk.1
        exact absurd h2 (not_le.mpr h1)
  · rintro (rfl | ⟨hS', rfl⟩)
    · exact hk
    · refine ⟨Nat.one_le_two_pow, fun m hm => ?_⟩
      rw [costR_pow_succ_eq_iff.mpr (htie.mp hS')]
      exact hk.2 m hm

/-- **Theorem 1 (`thm:batch`), set form.** The set of minimisers is `{2^{k*}}`, except
when `r = 2^{k*+1}`, in which case it is exactly `{2^{k*}, 2^{k*+1}}`. -/
theorem minimisersR_eq {S h : ℝ} (hS : 0 < S) (hh : 0 < h) :
    {n | IsMinimiserR S h n} =
      if S / h = 2 ^ (kstarR S h + 1) then {nopt S h, 2 ^ (kstarR S h + 1)}
      else {nopt S h} := by
  ext n
  change IsMinimiserR S h n ↔ _
  rw [isMinimiserR_iff hS hh]
  split_ifs with ht
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h1 => h1.imp id (fun h2 => h2.2), fun h1 => h1.imp id (fun h2 => ⟨ht, h2⟩)⟩
  · simp only [Set.mem_singleton_iff]
    exact ⟨fun h1 => h1.resolve_right (fun h2 => ht h2.1), Or.inl⟩

/-- **Theorem 1 (`thm:batch`), uniqueness.** The minimiser is unique iff
`r ≠ 2^{k*+1}`. -/
theorem minimiserR_unique_iff {S h : ℝ} (hS : 0 < S) (hh : 0 < h) :
    (∀ n, IsMinimiserR S h n → n = nopt S h) ↔ S / h ≠ 2 ^ (kstarR S h + 1) := by
  constructor
  · intro huniq ht
    have hmin : IsMinimiserR S h (2 ^ (kstarR S h + 1)) :=
      (isMinimiserR_iff hS hh).mpr (Or.inr ⟨ht, rfl⟩)
    have h1 := huniq _ hmin
    unfold nopt at h1
    rw [pow_succ] at h1
    have := Nat.two_pow_pos (kstarR S h)
    omega
  · intro hnt n hmin
    rcases (isMinimiserR_iff hS hh).mp hmin with h1 | ⟨h1, _⟩
    · exact h1
    · exact absurd h1 hnt

/-- **Theorem 1 (`thm:batch`), tie case.** `r = 2^{k*+1}` iff `r ≥ 2` is a power of two
(with an integer exponent). Holds for every real `S`, `h`. -/
theorem tieR_iff {S h : ℝ} :
    S / h = 2 ^ (kstarR S h + 1) ↔ 2 ≤ S / h ∧ ∃ j : ℤ, S / h = 2 ^ j := by
  constructor
  · intro hr
    refine ⟨?_, ((kstarR S h + 1 : ℕ) : ℤ), by rw [hr, zpow_natCast]⟩
    rw [hr]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (kstarR S h + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  · rintro ⟨h2, j, hj⟩
    have hj1 : 1 ≤ j := by
      have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ j := by rw [← hj]; simpa using h2
      exact (zpow_le_zpow_iff_right₀ (by norm_num)).mp this
    have hjn : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg (by omega)
    have hr : S / h = 2 ^ j.toNat := by rw [hj, ← zpow_natCast, hjn]
    have hr1 : 1 < S / h := by linarith
    have hm1 : 1 ≤ j.toNat := by omega
    have hk : j.toNat - 1 = kstarR S h := by
      rw [eq_kstarR_iff hr1, Nat.sub_add_cancel hm1, hr]
      exact ⟨pow_lt_pow_right₀ (by norm_num) (by omega), le_rfl⟩
    rw [← hk, Nat.sub_add_cancel hm1]
    exact hr

/-- **Theorem 1 (`thm:batch`), uniqueness, paper wording.** The minimiser is unique
except exactly when `r ≥ 2` is a power of two. -/
theorem minimiserR_unique_iff' {S h : ℝ} (hS : 0 < S) (hh : 0 < h) :
    (∀ n, IsMinimiserR S h n → n = nopt S h) ↔ ¬ (2 ≤ S / h ∧ ∃ j : ℤ, S / h = 2 ^ j) := by
  rw [minimiserR_unique_iff hS hh, ← tieR_iff]

/-- **Theorem 1 (`thm:batch`), octave clause.** If `r > 1`, then `n_opt ∈ [r/2, r)`,
and `n_opt` is the only power of two `2^j` (`j ∈ ℤ`) in `[r/2, r)`. -/
theorem nopt_octave {S h : ℝ} (hr : 1 < S / h) :
    S / h / 2 ≤ (nopt S h : ℝ) ∧ (nopt S h : ℝ) < S / h ∧
      ∀ j : ℤ, S / h / 2 ≤ (2 : ℝ) ^ j → (2 : ℝ) ^ j < S / h →
        j = kstarR S h ∧ (2 : ℝ) ^ j = nopt S h := by
  obtain ⟨hlo, hhi⟩ := kstarR_bounds hr
  have hhi' : S / h ≤ 2 ^ kstarR S h * 2 := by rw [← pow_succ]; exact hhi
  rw [nopt_cast]
  refine ⟨by linarith, hlo, ?_⟩
  intro j hj1 hj2
  have a1 : (2 : ℝ) ^ j < 2 ^ ((kstarR S h : ℤ) + 1) := by
    rw [zpow_add_one₀ (by norm_num), zpow_natCast]; linarith
  have a2 : (2 : ℝ) ^ (kstarR S h : ℤ) < 2 ^ (j + 1) := by
    rw [zpow_natCast, zpow_add_one₀ (by norm_num)]; linarith
  rw [zpow_lt_zpow_iff_right₀ (by norm_num)] at a1 a2
  have hj : j = kstarR S h := by omega
  exact ⟨hj, by rw [hj, zpow_natCast]⟩

/-! ### Location of `n_opt` relative to `x*` -/

lemma pos_of_one_lt_div {S h : ℝ} (hh : 0 < h) (hr : 1 < S / h) : 0 < S := by
  have := (one_lt_div hh).mp hr
  linarith

/-- `k* − 1 < log₂ x* < k* + 1` when `r > 1`. -/
lemma logb_xstarR_bounds {S h : ℝ} (hh : 0 < h) (hr : 1 < S / h) :
    (kstarR S h : ℝ) - 1 < Real.logb 2 (xstar S h) ∧
      Real.logb 2 (xstar S h) < (kstarR S h : ℝ) + 1 := by
  obtain ⟨hlo, hhi⟩ := kstarR_bounds hr
  have hS := pos_of_one_lt_div hh hr
  set k := kstarR S h
  have hxs := xstar_pos hS hh
  have hl1 := one_half_lt_log_two
  have hl2 := log_two_lt_one
  have hrp : 0 < S / h := div_pos hS hh
  have hp : (0 : ℝ) < 2 ^ k := by positivity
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

/-- **Theorem 1 (`thm:batch`), location clause.** If `r > 1`, then
`n_opt ∈ {2^⌊log₂ x*⌋, 2^⌈log₂ x*⌉}` with `x* = r ln 2`. -/
theorem nopt_mem_floor_ceil {S h : ℝ} (hh : 0 < h) (hr : 1 < S / h) :
    (nopt S h : ℝ) ∈
      ({(2 : ℝ) ^ ⌊Real.logb 2 (xstar S h)⌋, (2 : ℝ) ^ ⌈Real.logb 2 (xstar S h)⌉} : Set ℝ) := by
  obtain ⟨h1, h2⟩ := logb_xstarR_bounds hh hr
  rw [nopt_cast, ← zpow_natCast]
  rcases le_or_gt (kstarR S h : ℝ) (Real.logb 2 (xstar S h)) with hle | hlt
  · have hf : ⌊Real.logb 2 (xstar S h)⌋ = (kstarR S h : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨hle, h2⟩
    rw [hf]; exact Set.mem_insert _ _
  · have hc : ⌈Real.logb 2 (xstar S h)⌉ = (kstarR S h : ℤ) := by
      rw [Int.ceil_eq_iff]; push_cast; exact ⟨h1, hlt.le⟩
    rw [hc]; exact Set.mem_insert_of_mem _ rfl

/-- The hypothesis `r > 1` of the location clause cannot be dropped: if `0 < r ≤ 1/2`,
then `n_opt = 1 ∉ {2^⌊log₂ x*⌋, 2^⌈log₂ x*⌉}` (both are `≤ 1/2`). -/
theorem nopt_not_mem_floor_ceil {S h : ℝ} (hS : 0 < S) (hh : 0 < h) (hr : S / h ≤ 1 / 2) :
    (nopt S h : ℝ) ∉
      ({(2 : ℝ) ^ ⌊Real.logb 2 (xstar S h)⌋, (2 : ℝ) ^ ⌈Real.logb 2 (xstar S h)⌉} : Set ℝ) := by
  have hk : kstarR S h = 0 := kstarR_eq_zero_of_le (by linarith)
  rw [nopt_cast, hk, pow_zero]
  have hxs := xstar_pos hS hh
  have hl2 := log_two_lt_one
  have hl := zero_lt_log_two
  have hrp : 0 < S / h := div_pos hS hh
  have hx : xstar S h < 1 / 2 := by
    unfold xstar
    nlinarith
  have hlog : Real.logb 2 (xstar S h) < -1 := by
    rw [Real.logb_lt_iff_lt_rpow one_lt_two hxs, Real.rpow_neg_one]
    linarith
  have hc : ⌈Real.logb 2 (xstar S h)⌉ ≤ -1 := by
    rw [Int.ceil_le]; push_cast; linarith
  have hf : ⌊Real.logb 2 (xstar S h)⌋ ≤ -1 := (Int.floor_le_ceil _).trans hc
  have hpow : ∀ z : ℤ, z ≤ -1 → (2 : ℝ) ^ z < 1 := by
    intro z hz
    have h1 : (2 : ℝ) ^ z ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hz
    rw [zpow_neg_one] at h1
    have h2 : (2 : ℝ)⁻¹ < 1 := by norm_num
    linarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨(hpow _ hf).ne', (hpow _ hc).ne'⟩

/-- **Theorem 1 (`thm:batch`), last sentence.** For `0 < r ≤ 1`, (ii) fails exactly when
`r ≤ 1/(2 ln 2)`: `n_opt = 1 ∉ {2^⌊log₂ x*⌋, 2^⌈log₂ x*⌉}` iff `r ≤ 1/(2 ln 2)`.
(Here `x* = r ln 2 < 1`, so `⌊log₂ x*⌋ ≤ -1`, and `1` is in the set iff `⌈log₂ x*⌉ = 0`,
i.e. iff `x* > 1/2`. At the boundary `x* = 1/2` the ceiling is `-1`, so (ii) fails.) -/
theorem nopt_not_mem_floor_ceil_iff {S h : ℝ} (hS : 0 < S) (hh : 0 < h) (hr : S / h ≤ 1) :
    (nopt S h : ℝ) ∉
      ({(2 : ℝ) ^ ⌊Real.logb 2 (xstar S h)⌋, (2 : ℝ) ^ ⌈Real.logb 2 (xstar S h)⌉} : Set ℝ) ↔
      S / h ≤ 1 / (2 * Real.log 2) := by
  have hk : kstarR S h = 0 := kstarR_eq_zero_of_le hr
  rw [nopt_cast, hk, pow_zero]
  have hxs := xstar_pos hS hh
  have hl2 := log_two_lt_one
  have hl := zero_lt_log_two
  have hrp : 0 < S / h := div_pos hS hh
  -- `x* = r ln 2 ≤ ln 2 < 1`, so `log₂ x* < 0`
  have hx1 : xstar S h < 1 := by
    unfold xstar
    nlinarith
  have hlog0 : Real.logb 2 (xstar S h) < 0 := Real.logb_neg one_lt_two hxs hx1
  have hf : ⌊Real.logb 2 (xstar S h)⌋ ≤ -1 := by
    have : ⌊Real.logb 2 (xstar S h)⌋ < 0 := Int.floor_lt.mpr (by exact_mod_cast hlog0)
    omega
  have hpow : ∀ z : ℤ, z ≤ -1 → (2 : ℝ) ^ z < 1 := by
    intro z hz
    have h1 : (2 : ℝ) ^ z ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hz
    rw [zpow_neg_one] at h1
    have h2 : (2 : ℝ)⁻¹ < 1 := by norm_num
    linarith
  -- `r ≤ 1/(2 ln 2) ↔ x* ≤ 1/2`
  have hkey : S / h ≤ 1 / (2 * Real.log 2) ↔ xstar S h ≤ 1 / 2 := by
    unfold xstar
    rw [le_div_iff₀ (by positivity)]
    constructor <;> intro <;> linarith
  rw [hkey]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  constructor
  · -- `x* > 1/2` gives `⌈log₂ x*⌉ = 0`, so `1 = 2^⌈log₂ x*⌉` is in the set
    rintro ⟨-, hne⟩
    by_contra hgt
    push Not at hgt
    apply hne
    have hc : ⌈Real.logb 2 (xstar S h)⌉ = 0 := by
      rw [Int.ceil_eq_iff]
      refine ⟨?_, by exact_mod_cast hlog0.le⟩
      rw [Real.lt_logb_iff_rpow_lt one_lt_two hxs]
      norm_num
      linarith
    rw [hc, zpow_zero]
  · -- `x* ≤ 1/2` gives `log₂ x* ≤ -1`, so both elements of the set are `≤ 1/2`
    intro hx
    have hlog : Real.logb 2 (xstar S h) ≤ -1 := by
      rw [Real.logb_le_iff_le_rpow one_lt_two hxs, Real.rpow_neg_one]
      norm_num
      linarith
    have hc : ⌈Real.logb 2 (xstar S h)⌉ ≤ -1 := by
      rw [Int.ceil_le]; push_cast; linarith
    exact ⟨(hpow _ hf).ne', (hpow _ hc).ne'⟩

/-- `1/(2 ln 2) < 1`, since `ln 2 > 1/2`. -/
lemma one_div_two_log_two_lt_one : 1 / (2 * Real.log 2) < 1 := by
  have hl1 := one_half_lt_log_two
  rw [div_lt_one (by linarith)]
  linarith

/-- **Theorem 1 (`thm:batch`), last sentence, failure direction.** If `0 < r ≤ 1/(2 ln 2)`,
then `n_opt ∉ {2^⌊log₂ x*⌋, 2^⌈log₂ x*⌉}`. -/
theorem nopt_not_mem_floor_ceil_of_le {S h : ℝ} (hS : 0 < S) (hh : 0 < h)
    (hr : S / h ≤ 1 / (2 * Real.log 2)) :
    (nopt S h : ℝ) ∉
      ({(2 : ℝ) ^ ⌊Real.logb 2 (xstar S h)⌋, (2 : ℝ) ^ ⌈Real.logb 2 (xstar S h)⌉} : Set ℝ) :=
  (nopt_not_mem_floor_ceil_iff hS hh (hr.trans one_div_two_log_two_lt_one.le)).mpr hr

/-- **Theorem 1 (`thm:batch`), last sentence, converse direction.** If `r > 1/(2 ln 2)`,
then `n_opt ∈ {2^⌊log₂ x*⌋, 2^⌈log₂ x*⌉}` (for `r ≤ 1` by `nopt_not_mem_floor_ceil_iff`,
for `r > 1` by `nopt_mem_floor_ceil`). -/
theorem nopt_mem_floor_ceil_of_gt {S h : ℝ} (hS : 0 < S) (hh : 0 < h)
    (hr : 1 / (2 * Real.log 2) < S / h) :
    (nopt S h : ℝ) ∈
      ({(2 : ℝ) ^ ⌊Real.logb 2 (xstar S h)⌋, (2 : ℝ) ^ ⌈Real.logb 2 (xstar S h)⌉} : Set ℝ) := by
  rcases le_or_gt (S / h) 1 with h1 | h1
  · by_contra hn
    exact absurd ((nopt_not_mem_floor_ceil_iff hS hh h1).mp hn) (not_le.mpr hr)
  · exact nopt_mem_floor_ceil hh h1

/-- **Theorem 1 (`thm:batch`), clause (ii) for all `r > 0`.** Combining (ii) for `r > 1`
with the last sentence: `n_opt ∈ {2^⌊log₂ x*⌋, 2^⌈log₂ x*⌉}` iff `r > 1/(2 ln 2)`. -/
theorem nopt_mem_floor_ceil_iff {S h : ℝ} (hS : 0 < S) (hh : 0 < h) :
    (nopt S h : ℝ) ∈
      ({(2 : ℝ) ^ ⌊Real.logb 2 (xstar S h)⌋, (2 : ℝ) ^ ⌈Real.logb 2 (xstar S h)⌉} : Set ℝ) ↔
      1 / (2 * Real.log 2) < S / h := by
  constructor
  · intro hm
    by_contra hle
    push Not at hle
    exact nopt_not_mem_floor_ceil_of_le hS hh hle hm
  · exact nopt_mem_floor_ceil_of_gt hS hh

/-! ### `F(S)` is the minimum value -/

/-- `F(S) ≤ c(n)` for every `n ≥ 1`. -/
theorem Fopt_le {S h : ℝ} (hS : 0 ≤ S) (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n) :
    Fopt S h ≤ costR S h n :=
  (nopt_isMinimiserR hS hh).2 n hn

/-- `F(S) = min_{n ≥ 1} c(n)`: it is the least element of the set of costs. -/
theorem Fopt_isLeast {S h : ℝ} (hS : 0 ≤ S) (hh : 0 < h) :
    IsLeast {c | ∃ n : ℕ, 1 ≤ n ∧ c = costR S h n} (Fopt S h) := by
  refine ⟨⟨nopt S h, (nopt_isMinimiserR hS hh).1, rfl⟩, ?_⟩
  rintro c ⟨n, hn, rfl⟩
  exact Fopt_le hS hh hn

/-! ### Corollary 1 for real `S`, `h` -/

section Cor
variable {S h : ℝ}

/-- `t = r / 2^{k*} ∈ (1, 2]` when `r > 1`. -/
theorem tR_mem_Ioc (hr : 1 < S / h) :
    1 < S / h / 2 ^ kstarR S h ∧ S / h / 2 ^ kstarR S h ≤ 2 := by
  obtain ⟨h1, h2⟩ := kstarR_bounds hr
  have hp : (0 : ℝ) < 2 ^ kstarR S h := by positivity
  constructor
  · rw [one_lt_div hp]; exact h1
  · rw [div_le_iff₀ hp, ← pow_succ']; exact h2

/-- `t = 2` iff `r = 2^{k*+1}` (the tie case). -/
lemma tR_eq_two_iff : S / h / 2 ^ kstarR S h = 2 ↔ S / h = 2 ^ (kstarR S h + 1) := by
  have hp : (0 : ℝ) < 2 ^ kstarR S h := by positivity
  rw [div_eq_iff hp.ne', ← pow_succ']

/-- For `r > 1`: `r` is a power of two iff `r = 2^{k*+1}`. -/
lemma powR_iff_tie (hr : 1 < S / h) :
    (∃ j : ℤ, S / h = 2 ^ j) ↔ S / h = 2 ^ (kstarR S h + 1) := by
  rw [tieR_iff]
  constructor
  · intro h1
    refine ⟨?_, h1⟩
    obtain ⟨j, hj⟩ := h1
    have hj0 : 0 < j := by
      have : (2 : ℝ) ^ (0 : ℤ) < 2 ^ j := by rw [← hj]; simpa using hr
      exact (zpow_lt_zpow_iff_right₀ (by norm_num)).mp this
    have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ j := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [hj]; simpa using this
  · exact fun h1 => h1.2

/-- `log₂ r = log₂ t + k*` for `r > 0`. -/
lemma logb_rR_eq (hrp : 0 < S / h) :
    Real.logb 2 (S / h) = Real.logb 2 (S / h / 2 ^ kstarR S h) + kstarR S h := by
  have hp : (0 : ℝ) < 2 ^ kstarR S h := by positivity
  rw [Real.logb_div hrp.ne' hp.ne', Real.logb_pow, Real.logb_self_eq_one one_lt_two]
  ring

/-- **Corollary 1 (`cor:bounds`) (i).** If `r > 1`, then
`n_opt / x* ∈ [1/(2 ln 2), 1/ln 2)`. -/
theorem corR_ratio (hh : 0 < h) (hr : 1 < S / h) :
    1 / (2 * Real.log 2) ≤ (nopt S h : ℝ) / xstar S h ∧
      (nopt S h : ℝ) / xstar S h < 1 / Real.log 2 := by
  obtain ⟨h1, h2⟩ := kstarR_bounds hr
  have hS := pos_of_one_lt_div hh hr
  have hxs := xstar_pos hS hh
  have hl := zero_lt_log_two
  have hp : (0 : ℝ) < 2 ^ kstarR S h := by positivity
  rw [nopt_cast]
  constructor
  · rw [div_le_div_iff₀ (by positivity) hxs]
    unfold xstar
    rw [pow_succ] at h2
    nlinarith
  · rw [div_lt_div_iff₀ hxs hl]
    unfold xstar
    nlinarith

/-- **Corollary 1 (`cor:bounds`) (ii), identity.** If `r > 1`, then
`c* − f(x*) = h·(t − log₂ t − log₂(e ln 2))` with `c* = F(S)` and `t = r / 2^{k*}`. -/
theorem corR_gap_eq (hh : 0 < h) (hr : 1 < S / h) :
    Fopt S h - frel S h (xstar S h) =
      h * (S / h / 2 ^ kstarR S h - Real.logb 2 (S / h / 2 ^ kstarR S h) -
        Real.logb 2 (Real.exp 1 * Real.log 2)) := by
  have hS := pos_of_one_lt_div hh hr
  have hrp : 0 < S / h := div_pos hS hh
  have hp : (0 : ℝ) < 2 ^ kstarR S h := by positivity
  rw [Fopt_eq, frel_xstar hS hh, logb_rR_eq hrp]
  have e : S / 2 ^ kstarR S h = h * (S / h / 2 ^ kstarR S h) := by
    field_simp
  rw [e]
  ring

/-- **Corollary 1 (`cor:bounds`) (ii), lower bound.** `0 ≤ c* − f(x*)`
for every `S, h > 0` (no condition on `r`). -/
theorem corR_gap_nonneg (hS : 0 < S) (hh : 0 < h) :
    0 ≤ Fopt S h - frel S h (xstar S h) := by
  have := frel_xstar_le hS hh (x := 2 ^ kstarR S h) (by positivity)
  rw [← Fopt_eq_frel] at this
  linarith

/-- **Corollary 1 (`cor:bounds`) (ii), upper bound.** If `r > 1`, then
`c* − f(x*) ≤ (1 − log₂(e ln 2))·h`, with equality iff `t = 2`. -/
theorem corR_gap_le (hh : 0 < h) (hr : 1 < S / h) :
    Fopt S h - frel S h (xstar S h) ≤ (1 - Real.logb 2 (Real.exp 1 * Real.log 2)) * h ∧
      (Fopt S h - frel S h (xstar S h) = (1 - Real.logb 2 (Real.exp 1 * Real.log 2)) * h ↔
        S / h / 2 ^ kstarR S h = 2) := by
  obtain ⟨ht1, ht2⟩ := tR_mem_Ioc hr
  obtain ⟨hle, hiff⟩ := sub_logb_le_one ht1 ht2
  rw [corR_gap_eq hh hr]
  set t := S / h / 2 ^ kstarR S h
  set B := Real.logb 2 (Real.exp 1 * Real.log 2)
  refine ⟨by nlinarith, ?_⟩
  rw [← hiff]
  constructor
  · intro heq
    have : h * (t - Real.logb 2 t - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hh.ne'
    · linarith
  · intro heq
    rw [show t - Real.logb 2 t - B = (t - Real.logb 2 t) - B by ring, heq]
    ring

/-- **Corollary 1 (`cor:bounds`) (ii), equality case of the gap bound.** For `r > 1`,
`c* − f(x*) = (1 − log₂(e ln 2))·h` iff `r` is a power of two. -/
theorem corR_gap_eq_iff_pow (hh : 0 < h) (hr : 1 < S / h) :
    Fopt S h - frel S h (xstar S h) = (1 - Real.logb 2 (Real.exp 1 * Real.log 2)) * h ↔
      ∃ j : ℤ, S / h = 2 ^ j := by
  rw [(corR_gap_le hh hr).2, tR_eq_two_iff, powR_iff_tie hr]

/-- **Corollary 1 (`cor:bounds`) (ii), consequence.** If `r > 1`, then
`h(log₂ r + log₂(e ln 2)) ≤ c* ≤ h(log₂ r + 1)`. -/
theorem FoptR_bounds (hh : 0 < h) (hr : 1 < S / h) :
    h * (Real.logb 2 (S / h) + Real.logb 2 (Real.exp 1 * Real.log 2)) ≤ Fopt S h ∧
      Fopt S h ≤ h * (Real.logb 2 (S / h) + 1) := by
  have hS := pos_of_one_lt_div hh hr
  have hrp : 0 < S / h := div_pos hS hh
  constructor
  · have := corR_gap_nonneg hS hh
    rw [frel_xstar hS hh] at this
    linarith
  · obtain ⟨ht1, ht2⟩ := tR_mem_Ioc hr
    obtain ⟨hle, -⟩ := sub_logb_le_one ht1 ht2
    have e := corR_gap_eq hh hr
    rw [frel_xstar hS hh, logb_rR_eq hrp] at e
    rw [logb_rR_eq hrp]
    nlinarith

/-- **Corollary 1 (`cor:bounds`) (ii), equality case.** If `r > 1`, then
`c* = h(log₂ r + 1)` iff `r` is a power of two. -/
theorem FoptR_eq_upper_iff (hh : 0 < h) (hr : 1 < S / h) :
    Fopt S h = h * (Real.logb 2 (S / h) + 1) ↔ ∃ j : ℤ, S / h = 2 ^ j := by
  have hS := pos_of_one_lt_div hh hr
  rw [← corR_gap_eq_iff_pow hh hr, frel_xstar hS hh]
  constructor
  · intro h1; rw [h1]; ring
  · intro h1; linarith

/-- **Corollary 1 (`cor:bounds`) (iii), batching gain.** If `r > 1`, then
`c(1) / c* ≥ r / (log₂ r + 1)`. -/
theorem corR_gain (hh : 0 < h) (hr : 1 < S / h) :
    S / h / (Real.logb 2 (S / h) + 1) ≤ costR S h 1 / Fopt S h := by
  have hS := pos_of_one_lt_div hh hr
  have hL : 0 < Real.logb 2 (S / h) := Real.logb_pos one_lt_two hr
  have hcpos : 0 < Fopt S h := by rw [Fopt_eq]; positivity
  obtain ⟨-, hup⟩ := FoptR_bounds hh hr
  rw [costR_one, div_div]
  exact div_le_div_of_nonneg_left hS.le hcpos hup

end Cor

/-! ### Bridge to the ℕ development -/

/-- For natural `S`, `h`, `n`, the real cost is the cast of the rational cost. -/
theorem costR_natCast (S h n : ℕ) : costR S h n = ((cost S h n : ℚ) : ℝ) := by
  unfold costR
  rw [cost_cast]

/-- For natural `S`, `h` with `h > 0`, `kstarR S h = kstar S h`. -/
theorem kstarR_natCast {S h : ℕ} (hh : 0 < h) : kstarR S h = kstar S h := by
  have hr : (0 : ℝ) ≤ (S : ℝ) / h := by positivity
  have h1 := kstarR_eq_max_ceil_logb hr
  have h2 := kstar_eq_max_ceil_logb S h hh
  have : (kstarR S h : ℤ) = (kstar S h : ℤ) := by rw [h1, h2]
  exact_mod_cast this

theorem isMinimiserR_natCast {S h n : ℕ} : IsMinimiserR S h n ↔ IsMinimiser S h n := by
  unfold IsMinimiserR IsMinimiser
  simp only [costR_natCast, Rat.cast_le]

theorem nopt_natCast {S h : ℕ} (hh : 0 < h) : nopt S h = 2 ^ kstar S h := by
  unfold nopt
  rw [kstarR_natCast hh]

theorem Fopt_natCast {S h : ℕ} (hh : 0 < h) : Fopt S h = ((cstar S h : ℚ) : ℝ) := by
  unfold Fopt cstar
  rw [nopt_natCast hh, costR_natCast]

end LeanBatching
