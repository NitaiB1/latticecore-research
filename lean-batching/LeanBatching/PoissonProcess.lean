/-
  Paper 1, Proposition `prop:timer` (timer-closed batches) for the SAME arrival process as
  Lemma `lem:delay`: arrivals `T_j = X_0 + ⋯ + X_j` with `X` i.i.d. `Exp(λ)` (`Delay.lean`).

  `Timer.lean` proves `prop:timer` under the assumed window representation `PoissonWindows`.
  Here nothing is assumed beyond the hypotheses of `lem:delay` (`hmeas`, `hind`, `hX`). Window
  `k` is `[kτ, (k+1)τ)`; its batch size is `windowCount X τ k = #{j : kτ ≤ T_j < (k+1)τ}` and its
  total delay is `windowDelay X τ k = ∑_{j : kτ ≤ T_j < (k+1)τ} ((k+1)τ - T_j)`.

  Route. The timer proofs only need the interface `TimerWindows`: per-window pairs
  (count, total wait) that are pairwise independent and identically distributed, with
  count `~ Poisson(λτ)` and `E[total wait] = λτ·τ/2`. (`PoissonWindows` implies it,
  `PoissonWindows.toTimerWindows`.) We prove the interface for the exponential-arrival process,
  working on the path space `(ℕ → ℝ, expSeq λ = Exp(λ)^⊗ℕ)`:
  * `passEvent_indep`: memorylessness at a fixed time `t`, by induction on the number of
    arrivals before `t` (splitting off the first gap, `measure_infinitePi_consSeq`, and the
    integrated memoryless property `lintegral_expMeasure_shift`);
  * `measure_passEvent`: the Erlang–Poisson identity `P(N_t = n) = e^{-λt}(λt)^n/n!`
    (by the same induction; no Gamma convolution needed);
  * `lintegral_waitN`: `E[1{N_t = n} ∑_{j<n} (t - T_j)] = n (t/2) P(N_t = n)` (a Campbell /
    Palm-type identity; it replaces the order-statistics property);
  * `map_winData_winShift`: regeneration at the window boundary `τ` (the residual gap sequence
    is i.i.d. `Exp(λ)` and independent of the first window's data), hence the windows
    `[kτ,(k+1)τ)` are identically distributed and pairwise independent (`identDistrib_winSeq`,
    `indepFun_winSeq`);
  * `winSeq_eq`, `setOf_window_eq`: the deterministic link between the restarted sequences and
    the arrival times `T_j`.
  * `iIndepFun_winSeq`: the windows are even mutually independent.
  Then `ae_windowData_eq` and `exists_timerWindows_exp` transfer everything to any `(Ω, P, X)`
  satisfying the hypotheses of `lem:delay` (such a space exists: `exists_iid_exp`), and the strong law (as in `Timer.lean`) gives the
  main results:
  * `timer_cost_longrun_exp` (general path cost `g`), `timer_cost_padded_exp`,
    `timer_cost_complete_exp`: a.s. `(∑_{k<m} cost_k)/(∑_{k<m} Z_k) → c_τ`;
  * `timer_delay_longrun_exp`: a.s. `(∑_{k<m} D_k)/(∑_{k<m} Z_k) → τ/2` (`D_k` = total delay of
    window `k`), and `timer_delay_longrun_records_exp`: a.s. the average delay of the first `N`
    records, record `j` waiting `(⌊T_j/τ⌋ + 1)τ - T_j`, tends to `τ/2` (as `delay_longrun`).
  The ingredients of the paper's proof also hold for this process: `iIndepFun_windowData_exp`
  (windows independent), `identDistrib_windowData_exp` (identically distributed),
  `hasLaw_windowCount_exp` (`Z_k ~ Poisson(λτ)`), `integral_windowDelay_exp`
  (`E[D_k] = λτ·τ/2`). Not proved (and not needed): the conditional order-statistics
  (uniform offsets) property itself.

  Junk values: `windowCount` (`Set.ncard`) and `windowDelay` (`finsum`) are `0` if the window held
  infinitely many arrivals, an event of probability `0`; the theorems are a.s. statements.

  This is route (a) of referee finding D1: no extension of the probability space and no
  random relabelling of the offsets is needed, because the statements are about the counts and
  total waits of the given process.
-/
import Mathlib
import LeanBatching.Delay
import LeanBatching.Timer

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal ENNReal

namespace LeanBatching

namespace PoissonProc

/-! ### Sequences of inter-arrival times -/

/-- `psum y j = y 0 + ⋯ + y j`: the time of arrival `j` when `y` lists the inter-arrival times. -/
def psum (y : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.range (j + 1), y i

/-- Prepend `x` to the sequence `z`. -/
def consSeq (x : ℝ) (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | i + 1 => z i

@[simp] lemma consSeq_zero (x : ℝ) (z : ℕ → ℝ) : consSeq x z 0 = x := rfl
@[simp] lemma consSeq_succ (x : ℝ) (z : ℕ → ℝ) (i : ℕ) : consSeq x z (i + 1) = z i := rfl

@[simp] lemma psum_zero (y : ℕ → ℝ) : psum y 0 = y 0 := by simp [psum]

lemma psum_consSeq_succ (x : ℝ) (z : ℕ → ℝ) (j : ℕ) :
    psum (consSeq x z) (j + 1) = x + psum z j := by
  unfold psum
  rw [Finset.sum_range_succ']
  simp [add_comm]

lemma measurable_psum (j : ℕ) : Measurable fun y : ℕ → ℝ => psum y j := by
  unfold psum
  fun_prop

lemma measurable_consSeq : Measurable fun p : ℝ × (ℕ → ℝ) => consSeq p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i => ?_
  cases i with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

lemma measurable_consSeq_right (x : ℝ) : Measurable (consSeq x) :=
  measurable_consSeq.comp (measurable_const.prodMk measurable_id)

/-- The arrival-index event: `y ∈ passEvent n t` iff arrivals `0, …, n-1` happen before time `t`
and arrival `n` does not, i.e. exactly `n` arrivals fall in `[0, t)` (first passage of level `t`
at index `n`). -/
def passEvent (n : ℕ) (t : ℝ) : Set (ℕ → ℝ) := {y | (∀ j < n, psum y j < t) ∧ t ≤ psum y n}

/-- Total waiting time until `t` of the first `n` arrivals. -/
def waitN (n : ℕ) (t : ℝ) (y : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range n, (t - psum y j)

/-- The inter-arrival sequence seen from time `t`, when arrival `n` is the first one at or after
`t`: the residual time `psum y n - t`, then `y (n+1), y (n+2), …`. -/
def shiftN (n : ℕ) (t : ℝ) (y : ℕ → ℝ) : ℕ → ℝ := consSeq (psum y n - t) (fun i => y (n + 1 + i))

lemma measurableSet_passEvent (n : ℕ) (t : ℝ) : MeasurableSet (passEvent n t) := by
  have : passEvent n t = (⋂ j ∈ Finset.range n, {y | psum y j < t}) ∩ {y | t ≤ psum y n} := by
    ext y; simp [passEvent]
  rw [this]
  refine MeasurableSet.inter (MeasurableSet.biInter (Finset.countable_toSet _) fun j _ => ?_) ?_
  · exact measurableSet_lt (measurable_psum j) measurable_const
  · exact measurableSet_le measurable_const (measurable_psum n)

lemma measurable_waitN (n : ℕ) (t : ℝ) : Measurable (waitN n t) := by
  unfold waitN
  exact Finset.measurable_sum _ fun j _ => measurable_const.sub (measurable_psum j)

lemma measurable_shiftN (n : ℕ) (t : ℝ) : Measurable (shiftN n t) := by
  unfold shiftN
  refine measurable_consSeq.comp (((measurable_psum n).sub measurable_const).prodMk ?_)
  exact measurable_pi_iff.mpr fun i => measurable_pi_apply _

lemma consSeq_mem_passEvent_zero {x t : ℝ} {z : ℕ → ℝ} :
    consSeq x z ∈ passEvent 0 t ↔ t ≤ x := by
  simp [passEvent]

lemma consSeq_mem_passEvent_succ {n : ℕ} {x t : ℝ} {z : ℕ → ℝ} :
    consSeq x z ∈ passEvent (n + 1) t ↔ x < t ∧ z ∈ passEvent n (t - x) := by
  simp only [passEvent, Set.mem_ofPred_eq, Nat.forall_lt_succ_left, psum_zero, consSeq_zero,
    psum_consSeq_succ]
  constructor
  · rintro ⟨⟨h0, h⟩, h1⟩
    exact ⟨h0, fun j hj => by linarith [h j hj], by linarith⟩
  · rintro ⟨h0, h, h1⟩
    exact ⟨⟨h0, fun j hj => by linarith [h j hj]⟩, by linarith⟩

@[simp] lemma waitN_zero (t : ℝ) (y : ℕ → ℝ) : waitN 0 t y = 0 := by simp [waitN]

lemma waitN_succ_consSeq (n : ℕ) (t x : ℝ) (z : ℕ → ℝ) :
    waitN (n + 1) t (consSeq x z) = (t - x) + waitN n (t - x) z := by
  unfold waitN
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [psum_consSeq_succ]
    ring

lemma shiftN_zero_consSeq (t x : ℝ) (z : ℕ → ℝ) : shiftN 0 t (consSeq x z) = consSeq (x - t) z := by
  funext i
  cases i with
  | zero => simp [shiftN]
  | succ i => simp [shiftN, add_comm]

lemma shiftN_succ_consSeq (n : ℕ) (t x : ℝ) (z : ℕ → ℝ) :
    shiftN (n + 1) t (consSeq x z) = shiftN n (t - x) z := by
  funext i
  cases i with
  | zero => simp [shiftN, psum_consSeq_succ]; ring
  | succ i =>
    simp only [shiftN, consSeq_succ]
    rw [show n + 1 + 1 + i = (n + 1 + i) + 1 by ring, consSeq_succ]

lemma waitN_nonneg {n : ℕ} {t : ℝ} {y : ℕ → ℝ} (hy : y ∈ passEvent n t) : 0 ≤ waitN n t y :=
  Finset.sum_nonneg fun j hj => by linarith [hy.1 j (Finset.mem_range.mp hj)]

/-! ### Splitting off the first coordinate of an i.i.d. sequence -/

section Cons

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

lemma map_consSeq_prod :
    (ν.prod (Measure.infinitePi fun _ : ℕ => ν)).map (fun p => consSeq p.1 p.2) =
      Measure.infinitePi fun _ : ℕ => ν := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply measurable_consSeq (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have hinj : Set.InjOn Nat.succ (Nat.succ ⁻¹' (s : Set ℕ)) := fun a _ b _ h => Nat.succ_injective h
  have hpre : (fun p : ℝ × (ℕ → ℝ) => consSeq p.1 p.2) ⁻¹' (Set.pi (s : Set ℕ) t) =
      (if 0 ∈ s then t 0 else univ) ×ˢ
        Set.pi ((s.preimage Nat.succ hinj : Finset ℕ) : Set ℕ) (fun i => t (i + 1)) := by
    ext ⟨x, z⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun i hi => h (i + 1) hi⟩
      split_ifs with h0
      · exact h 0 h0
      · trivial
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => rw [ite_eq_left hi] at h0; exact h0
      | succ i => exact h i hi
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht (i + 1))]
  rw [show (∏ i ∈ s.preimage Nat.succ hinj, ν (t (i + 1))) =
      ∏ x ∈ s with x ∈ Set.range Nat.succ, ν (t x) from
    Finset.prod_preimage' Nat.succ s hinj (fun j => ν (t j))]
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun x => x ∈ Set.range Nat.succ)]
  have hfilt : s.filter (fun x => x ∉ Set.range Nat.succ) = if 0 ∈ s then {0} else ∅ := by
    ext x
    simp only [Finset.mem_filter, Set.mem_range, not_exists]
    split_ifs with h0
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨_, hx⟩
        cases x with
        | zero => rfl
        | succ x => exact absurd rfl (hx x)
      · rintro rfl; exact ⟨h0, fun y => Nat.succ_ne_zero y⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      intro hx
      cases x with
      | zero => exact absurd hx h0
      | succ x => exact fun h => h x rfl
  rw [hfilt, mul_comm]
  split_ifs with h0 <;> simp

lemma lintegral_infinitePi_consSeq {H : (ℕ → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ y, H y ∂(Measure.infinitePi fun _ : ℕ => ν) =
      ∫⁻ x, ∫⁻ z, H (consSeq x z) ∂(Measure.infinitePi fun _ : ℕ => ν) ∂ν := by
  conv_lhs => rw [← map_consSeq_prod (ν := ν)]
  rw [lintegral_map hH measurable_consSeq,
    lintegral_prod (fun p : ℝ × (ℕ → ℝ) => H (consSeq p.1 p.2))
      (hH.comp measurable_consSeq).aemeasurable]

lemma measure_infinitePi_consSeq {S : Set (ℕ → ℝ)} (hS : MeasurableSet S) :
    (Measure.infinitePi fun _ : ℕ => ν) S =
      ∫⁻ x, (Measure.infinitePi fun _ : ℕ => ν) {z | consSeq x z ∈ S} ∂ν := by
  conv_lhs => rw [← map_consSeq_prod (ν := ν)]
  rw [Measure.map_apply measurable_consSeq hS, Measure.prod_apply (measurable_consSeq hS)]
  rfl

end Cons

/-! ### Memorylessness of the exponential law -/

lemma expMeasure_eq_withDensity (lam : ℝ) :
    expMeasure lam = volume.withDensity (exponentialPDF lam) := rfl

lemma measurable_exponentialPDF (lam : ℝ) : Measurable (exponentialPDF lam) :=
  (measurable_exponentialPDFReal lam).ennreal_ofReal

/-- Memorylessness of `Exp(λ)`, integrated form: for `t ≥ 0`,
`∫ 1{x ≥ t} g(x - t) dExp(λ) = e^{-λt} ∫ g dExp(λ)`. -/
lemma lintegral_expMeasure_shift {lam t : ℝ} (ht : 0 ≤ t) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, (Ici t).indicator (fun x => g (x - t)) x ∂(expMeasure lam) =
      ENNReal.ofReal (exp (-(lam * t))) * ∫⁻ x, g x ∂(expMeasure lam) := by
  have hmeas : Measurable fun x => (Ici t).indicator (fun x => g (x - t)) x :=
    (hg.comp (measurable_id.sub_const t)).indicator measurableSet_Ici
  rw [expMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_exponentialPDF lam) hmeas,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_exponentialPDF lam) hg,
    ← lintegral_const_mul _ ((measurable_exponentialPDF lam).mul hg),
    ← lintegral_add_right_eq_self
      (fun x => (exponentialPDF lam * fun x => (Ici t).indicator (fun x => g (x - t)) x) x) t]
  refine lintegral_congr fun u => ?_
  simp only [Pi.mul_apply, indicator, mem_Ici]
  by_cases hu : 0 ≤ u
  · rw [ite_eq_left (by linarith), add_sub_cancel_right, exponentialPDF_of_nonneg hu,
      exponentialPDF_of_nonneg (by linarith), ← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le]
    congr 2
    rw [show -(lam * (u + t)) = -(lam * t) + -(lam * u) by ring, exp_add]
    ring
  · push Not at hu
    rw [ite_eq_right (by linarith), exponentialPDF_of_neg hu]
    simp

/-! ### One window: induction on the number of arrivals -/

section Exp

variable {lam : ℝ}

instance isProbabilityMeasure_expMeasure_of_fact [h : Fact (0 < lam)] :
    IsProbabilityMeasure (expMeasure lam) :=
  isProbabilityMeasure_expMeasure h.out

/-- The law of an i.i.d. `Exp(λ)` sequence (of inter-arrival times). -/
noncomputable abbrev expSeq (lam : ℝ) [Fact (0 < lam)] : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => expMeasure lam

variable [Fact (0 < lam)]

lemma measure_passEvent_zero_inter_shift {t : ℝ} (ht : 0 ≤ t) {B : Set (ℕ → ℝ)}
    (hB : MeasurableSet B) :
    expSeq lam (passEvent 0 t ∩ shiftN 0 t ⁻¹' B) =
      ENNReal.ofReal (exp (-(lam * t))) * expSeq lam B := by
  rw [measure_infinitePi_consSeq ((measurableSet_passEvent 0 t).inter (measurable_shiftN 0 t hB))]
  have h : ∀ x, expSeq lam {z | consSeq x z ∈ passEvent 0 t ∩ shiftN 0 t ⁻¹' B} =
      (Ici t).indicator (fun x => expSeq lam {z | consSeq (x - t) z ∈ B}) x := by
    intro x
    by_cases hx : t ≤ x
    · rw [indicator_of_mem (mem_Ici.mpr hx)]
      congr 1
      ext z
      simp [consSeq_mem_passEvent_zero, shiftN_zero_consSeq, hx]
    · rw [indicator_of_notMem (by simpa using hx)]
      have : {z | consSeq x z ∈ passEvent 0 t ∩ shiftN 0 t ⁻¹' B} = ∅ := by
        ext z
        simp [consSeq_mem_passEvent_zero, hx]
      rw [this, measure_empty]
  simp_rw [h]
  rw [lintegral_expMeasure_shift ht (g := fun u => expSeq lam {z | consSeq u z ∈ B})
    (measurable_measure_prodMk_left (measurable_consSeq hB)), ← measure_infinitePi_consSeq hB]

lemma measure_passEvent_succ_inter (n : ℕ) (t : ℝ) {A : Set ℝ} {B : Set (ℕ → ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    expSeq lam (passEvent (n + 1) t ∩ waitN (n + 1) t ⁻¹' A ∩ shiftN (n + 1) t ⁻¹' B) =
      ∫⁻ x, (Iio t).indicator (fun x => expSeq lam (passEvent n (t - x) ∩
        waitN n (t - x) ⁻¹' ((fun w => (t - x) + w) ⁻¹' A) ∩ shiftN n (t - x) ⁻¹' B)) x
        ∂(expMeasure lam) := by
  rw [measure_infinitePi_consSeq (((measurableSet_passEvent _ _).inter
    (measurable_waitN _ _ hA)).inter (measurable_shiftN _ _ hB))]
  refine lintegral_congr fun x => ?_
  by_cases hx : x < t
  · rw [indicator_of_mem (mem_Iio.mpr hx)]
    congr 1
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, consSeq_mem_passEvent_succ,
      waitN_succ_consSeq, shiftN_succ_consSeq]
    tauto
  · rw [indicator_of_notMem (fun h => hx (mem_Iio.mp h))]
    have : {z | consSeq x z ∈ passEvent (n + 1) t ∩ waitN (n + 1) t ⁻¹' A ∩
        shiftN (n + 1) t ⁻¹' B} = ∅ := by
      ext z
      simp [consSeq_mem_passEvent_succ, hx]
    rw [this, measure_empty]

/-- Memorylessness at a fixed time, by induction on the number `n` of arrivals before `t`: on the
event that exactly `n` arrivals happen before `t`, the residual inter-arrival sequence after `t`
is independent of the (count, total wait) and is again i.i.d. `Exp(λ)`. -/
theorem passEvent_indep (n : ℕ) : ∀ t, 0 ≤ t → ∀ {A : Set ℝ} {B : Set (ℕ → ℝ)},
    MeasurableSet A → MeasurableSet B →
    expSeq lam (passEvent n t ∩ waitN n t ⁻¹' A ∩ shiftN n t ⁻¹' B) =
      expSeq lam (passEvent n t ∩ waitN n t ⁻¹' A) * expSeq lam B := by
  induction n with
  | zero =>
    intro t ht A B hA hB
    by_cases h0 : (0 : ℝ) ∈ A
    · have hw : waitN 0 t ⁻¹' A = univ := by ext y; simp [h0]
      have h2 := measure_passEvent_zero_inter_shift (lam := lam) ht MeasurableSet.univ
      rw [preimage_univ, inter_univ, measure_univ, mul_one] at h2
      rw [hw, inter_univ, measure_passEvent_zero_inter_shift ht hB, h2]
    · have hw : waitN 0 t ⁻¹' A = ∅ := by ext y; simp [h0]
      simp [hw]
  | succ n ih =>
    intro t ht A B hA hB
    have h2 := measure_passEvent_succ_inter (lam := lam) n t hA MeasurableSet.univ
    simp only [preimage_univ, inter_univ] at h2
    rw [measure_passEvent_succ_inter n t hA hB, h2,
      ← lintegral_mul_const' _ _ (measure_ne_top _ _)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x < t
    · simp only [indicator_of_mem (mem_Iio.mpr hx)]
      exact ih (t - x) (by linarith) (measurable_const_add (t - x) hA) hB
    · simp [indicator_of_notMem (fun h => hx (mem_Iio.mp h))]

/-- The elementary integral behind the Erlang–Poisson identity:
`∫_0^t λe^{-λx} c e^{-λ(t-x)} (t-x)^m dx = c λ e^{-λt} t^{m+1}/(m+1)`. -/
lemma lintegral_expMeasure_Iio {t : ℝ} (ht : 0 ≤ t) (m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ x, (Iio t).indicator (fun x => ENNReal.ofReal (c * exp (-(lam * (t - x))) * (t - x) ^ m)) x
      ∂(expMeasure lam) =
      ENNReal.ofReal (c * lam * exp (-(lam * t)) * (t ^ (m + 1) / ((m : ℝ) + 1))) := by
  have hlam : 0 < lam := Fact.out
  have hmeas : Measurable fun x => (Iio t).indicator
      (fun x => ENNReal.ofReal (c * exp (-(lam * (t - x))) * (t - x) ^ m)) x :=
    Measurable.indicator (by fun_prop) measurableSet_Iio
  rw [expMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_exponentialPDF lam) hmeas]
  have hpt : ∀ x, (exponentialPDF lam * fun x => (Iio t).indicator
      (fun x => ENNReal.ofReal (c * exp (-(lam * (t - x))) * (t - x) ^ m)) x) x =
      (Ico 0 t).indicator (fun x => ENNReal.ofReal (c * lam * exp (-(lam * t)) * (t - x) ^ m)) x := by
    intro x
    simp only [Pi.mul_apply]
    by_cases hx0 : 0 ≤ x
    · by_cases hxt : x < t
      · rw [indicator_of_mem (mem_Iio.mpr hxt), indicator_of_mem (mem_Ico.mpr ⟨hx0, hxt⟩),
          exponentialPDF_of_nonneg hx0, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show -(lam * t) = -(lam * x) + -(lam * (t - x)) by ring, exp_add]
        ring
      · rw [indicator_of_notMem (fun h => hxt (mem_Iio.mp h)), indicator_of_notMem (fun h => hxt (mem_Ico.mp h).2)]
        simp
    · push Not at hx0
      rw [exponentialPDF_of_neg hx0, indicator_of_notMem (fun h => (not_le.mpr hx0) (mem_Ico.mp h).1)]
      simp
  rw [lintegral_congr hpt, lintegral_indicator measurableSet_Ico]
  have hcont : Continuous fun x : ℝ => c * lam * exp (-(lam * t)) * (t - x) ^ m := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x => x ^ m) t, integral_pow]
    simp
  · exact (hcont.integrableOn_Icc (a := 0) (b := t)).mono_set Ico_subset_Icc_self
  · refine (ae_restrict_iff' measurableSet_Ico).mpr (ae_of_all _ fun x hx => ?_)
    have : 0 ≤ t - x := by linarith [(mem_Ico.mp hx).2]
    positivity

/-- Erlang–Poisson identity, in first-passage form: the number of arrivals in `[0, t)` of a
renewal process with i.i.d. `Exp(λ)` gaps is `Poisson(λt)`. -/
theorem measure_passEvent (n : ℕ) : ∀ t, 0 ≤ t →
    expSeq lam (passEvent n t) =
      ENNReal.ofReal (exp (-(lam * t)) * (lam * t) ^ n / n.factorial) := by
  have hlam : 0 < lam := Fact.out
  induction n with
  | zero =>
    intro t ht
    have h2 := measure_passEvent_zero_inter_shift (lam := lam) ht MeasurableSet.univ
    rw [preimage_univ, inter_univ, measure_univ, mul_one] at h2
    simpa using h2
  | succ n ih =>
    intro t ht
    have h2 := measure_passEvent_succ_inter (lam := lam) n t MeasurableSet.univ MeasurableSet.univ
    simp only [preimage_univ, inter_univ] at h2
    rw [h2]
    have h3 : ∀ x, (Iio t).indicator (fun x => expSeq lam (passEvent n (t - x))) x =
        (Iio t).indicator (fun x => ENNReal.ofReal (lam ^ n / n.factorial *
          exp (-(lam * (t - x))) * (t - x) ^ n)) x := by
      intro x
      by_cases hx : x < t
      · rw [indicator_of_mem (mem_Iio.mpr hx), indicator_of_mem (mem_Iio.mpr hx), ih (t - x) (by linarith)]
        congr 1
        rw [mul_pow]
        ring
      · rw [indicator_of_notMem (fun h => hx (mem_Iio.mp h)),
          indicator_of_notMem (fun h => hx (mem_Iio.mp h))]
    rw [lintegral_congr h3, lintegral_expMeasure_Iio ht n (by positivity)]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- Expected total wait of the arrivals before `t`, split by their number:
`E[1{N_t = n} ∑_{j<n} (t - T_j)] = n (t/2) P(N_t = n)`. -/
theorem lintegral_waitN (n : ℕ) : ∀ t, 0 ≤ t →
    ∫⁻ y in passEvent n t, ENNReal.ofReal (waitN n t y) ∂(expSeq lam) =
      ENNReal.ofReal (n * (t / 2) * (exp (-(lam * t)) * (lam * t) ^ n / n.factorial)) := by
  have hlam : 0 < lam := Fact.out
  induction n with
  | zero => intro t ht; simp
  | succ n ih =>
    intro t ht
    rw [← lintegral_indicator (measurableSet_passEvent _ _),
      lintegral_infinitePi_consSeq (((measurable_waitN _ _).ennreal_ofReal).indicator
        (measurableSet_passEvent _ _))]
    have h3 : ∀ x, ∫⁻ z, (passEvent (n + 1) t).indicator
        (fun y => ENNReal.ofReal (waitN (n + 1) t y)) (consSeq x z) ∂(expSeq lam) =
        (Iio t).indicator (fun x => ENNReal.ofReal ((1 + n / 2) * (lam ^ n / n.factorial) *
          exp (-(lam * (t - x))) * (t - x) ^ (n + 1))) x := by
      intro x
      by_cases hx : x < t
      · rw [indicator_of_mem (mem_Iio.mpr hx)]
        have hpt : ∀ z, (passEvent (n + 1) t).indicator
            (fun y => ENNReal.ofReal (waitN (n + 1) t y)) (consSeq x z) =
            (passEvent n (t - x)).indicator
              (fun z => ENNReal.ofReal (t - x) + ENNReal.ofReal (waitN n (t - x) z)) z := by
          intro z
          by_cases hz : z ∈ passEvent n (t - x)
          · rw [indicator_of_mem (consSeq_mem_passEvent_succ.mpr ⟨hx, hz⟩), indicator_of_mem hz,
              waitN_succ_consSeq, ENNReal.ofReal_add (by linarith) (waitN_nonneg hz)]
          · rw [indicator_of_notMem (fun h => hz (consSeq_mem_passEvent_succ.mp h).2),
              indicator_of_notMem hz]
        rw [lintegral_congr hpt, lintegral_indicator (measurableSet_passEvent _ _),
          lintegral_add_left measurable_const, setLIntegral_const,
          measure_passEvent n (t - x) (by linarith), ih (t - x) (by linarith),
          ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity)
            (by have : 0 ≤ t - x := by linarith
                positivity)]
        congr 1
        rw [mul_pow]
        field_simp
        ring
      · rw [indicator_of_notMem (fun h => hx (mem_Iio.mp h))]
        have : ∀ z, (passEvent (n + 1) t).indicator
            (fun y => ENNReal.ofReal (waitN (n + 1) t y)) (consSeq x z) = 0 := fun z =>
          indicator_of_notMem (fun h => hx (consSeq_mem_passEvent_succ.mp h).1) _
        simp [this]
    rw [lintegral_congr h3, lintegral_expMeasure_Iio ht (n + 1) (by positivity)]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-! ### First passage, the window data and the residual sequence -/

/-- First-passage index of level `t`: the index of the first arrival at or after time `t` (`0` on
the null event that there is none). For nonnegative gaps it is the number of arrivals in `[0,t)`. -/
noncomputable def passage (t : ℝ) (y : ℕ → ℝ) : ℕ := by
  classical exact if h : ∃ j, t ≤ psum y j then Nat.find h else 0

omit [Fact (0 < lam)] in
lemma passage_eq_of_mem {n : ℕ} {t : ℝ} {y : ℕ → ℝ} (hy : y ∈ passEvent n t) :
    passage t y = n := by
  classical
  have h : ∃ j, t ≤ psum y j := ⟨n, hy.2⟩
  simp only [passage, dite_eq_left h]
  rw [Nat.find_eq_iff]
  exact ⟨hy.2, fun m hm => not_le.mpr (hy.1 m hm)⟩

omit [Fact (0 < lam)] in
lemma mem_passEvent_passage {t : ℝ} {y : ℕ → ℝ} (h : ∃ j, t ≤ psum y j) :
    y ∈ passEvent (passage t y) t := by
  classical
  simp only [passage, dite_eq_left h]
  exact ⟨fun j hj => not_le.mp (Nat.find_min h hj), Nat.find_spec h⟩

omit [Fact (0 < lam)] in
lemma mem_passEvent_iff {n : ℕ} {t : ℝ} {y : ℕ → ℝ} (h : ∃ j, t ≤ psum y j) :
    y ∈ passEvent n t ↔ passage t y = n :=
  ⟨passage_eq_of_mem, fun hn => hn ▸ mem_passEvent_passage h⟩

omit [Fact (0 < lam)] in
lemma passEvent_pairwise_disjoint (t : ℝ) :
    Pairwise (Function.onFun Disjoint fun n => passEvent n t) := by
  intro n m hnm
  rw [Function.onFun, Set.disjoint_left]
  intro y hn hm
  exact hnm ((passage_eq_of_mem hn).symm.trans (passage_eq_of_mem hm))

omit [Fact (0 < lam)] in
lemma iUnion_passEvent (t : ℝ) : ⋃ n, passEvent n t = {y | ∃ j, t ≤ psum y j} := by
  ext y
  simp only [mem_iUnion, mem_ofPred_eq]
  exact ⟨fun ⟨n, hn⟩ => ⟨n, hn.2⟩, fun h => ⟨_, mem_passEvent_passage h⟩⟩

omit [Fact (0 < lam)] in
lemma measurableSet_passage_exists (t : ℝ) : MeasurableSet {y : ℕ → ℝ | ∃ j, t ≤ psum y j} := by
  rw [← iUnion_passEvent]
  exact MeasurableSet.iUnion fun n => measurableSet_passEvent n t

/-- A level `t ≥ 0` is a.s. eventually passed (the arrival times are a.s. unbounded):
the Poisson probabilities `P(N_t = n)` sum to one. -/
lemma measure_passage_exists {t : ℝ} (ht : 0 ≤ t) :
    expSeq lam {y | ∃ j, t ≤ psum y j} = 1 := by
  have hlam : 0 < lam := Fact.out
  rw [← iUnion_passEvent, measure_iUnion (passEvent_pairwise_disjoint t)
    (fun n => measurableSet_passEvent n t)]
  simp_rw [fun n => measure_passEvent (lam := lam) n t ht]
  have hr : (((lam * t).toNNReal : ℝ≥0) : ℝ) = lam * t := Real.coe_toNNReal _ (by positivity)
  have hs := hasSum_one_poissonMeasure (lam * t).toNNReal
  rw [hr] at hs
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable, hs.tsum_eq,
    ENNReal.ofReal_one]

lemma ae_passage_exists {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ y ∂(expSeq lam), ∃ j, t ≤ psum y j := by
  have h := (prob_compl_eq_zero_iff (measurableSet_passage_exists t)).mpr
    (measure_passage_exists (lam := lam) ht)
  rw [ae_iff]
  exact h

/-- A.s. every level is eventually passed. -/
lemma ae_passage_exists_all : ∀ᵐ y ∂(expSeq lam), ∀ t : ℝ, ∃ j, t ≤ psum y j := by
  have h : ∀ᵐ y ∂(expSeq lam), ∀ n : ℕ, ∃ j, (n : ℝ) ≤ psum y j :=
    ae_all_iff.mpr fun n => ae_passage_exists (Nat.cast_nonneg n)
  filter_upwards [h] with y hy t
  obtain ⟨j, hj⟩ := hy ⌈t⌉₊
  exact ⟨j, (Nat.le_ceil t).trans hj⟩

omit [Fact (0 < lam)] in
lemma passage_preimage_singleton (t : ℝ) (n : ℕ) :
    passage t ⁻¹' {n} = passEvent n t ∪ ({y | ∃ j, t ≤ psum y j}ᶜ ∩ {_y | n = 0}) := by
  classical
  ext y
  simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_compl_iff,
    mem_ofPred_eq]
  by_cases h : ∃ j, t ≤ psum y j
  · rw [mem_passEvent_iff h]
    simp [h]
  · simp only [passage, h, not_false_eq_true, true_and]
    constructor
    · intro hn; exact Or.inr hn.symm
    · rintro (hn | hn)
      · exact absurd ⟨n, hn.2⟩ h
      · exact hn.symm

omit [Fact (0 < lam)] in
lemma measurable_passage (t : ℝ) : Measurable (passage t) := by
  refine measurable_to_countable' fun n => ?_
  rw [passage_preimage_singleton]
  exact (measurableSet_passEvent n t).union
    ((measurableSet_passage_exists t).compl.inter (MeasurableSet.const _))

/-- Data of the first window `[0, τ)`: the number of arrivals and their total wait until `τ`. -/
noncomputable def winData (τ : ℝ) (y : ℕ → ℝ) : ℕ × ℝ :=
  (passage τ y, waitN (passage τ y) τ y)

/-- The inter-arrival sequence after time `τ` (the process restarted at the window boundary). -/
noncomputable def winShift (τ : ℝ) (y : ℕ → ℝ) : ℕ → ℝ := shiftN (passage τ y) τ y

omit [Fact (0 < lam)] in
lemma measurable_winData (τ : ℝ) : Measurable (winData τ) := by
  refine (measurable_passage τ).prodMk ?_
  exact (measurable_from_prod_countable_right (f := fun p : ℕ × (ℕ → ℝ) => waitN p.1 τ p.2)
    (fun n => measurable_waitN n τ)).comp ((measurable_passage τ).prodMk measurable_id)

omit [Fact (0 < lam)] in
lemma measurable_winShift (τ : ℝ) : Measurable (winShift τ) := by
  exact (measurable_from_prod_countable_right (f := fun p : ℕ × (ℕ → ℝ) => shiftN p.1 τ p.2)
    (fun n => measurable_shiftN n τ)).comp ((measurable_passage τ).prodMk measurable_id)

/-- Splitting a set according to the value of the first-passage index. -/
lemma measure_passage_split {t : ℝ} (ht : 0 ≤ t) {Q : ℕ → Set (ℕ → ℝ)}
    (hQ : ∀ n, MeasurableSet (Q n)) :
    expSeq lam {y | y ∈ Q (passage t y)} = ∑' n, expSeq lam (passEvent n t ∩ Q n) := by
  have hc : expSeq lam {y | ∃ j, t ≤ psum y j}ᶜ = 0 :=
    (prob_compl_eq_zero_iff (measurableSet_passage_exists t)).mpr (measure_passage_exists ht)
  rw [← measure_inter_conull hc, ← iUnion_passEvent, inter_iUnion,
    measure_iUnion]
  · congr 1
    funext n
    congr 1
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, passage_eq_of_mem h2 ▸ h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨(passage_eq_of_mem h2).symm ▸ h1, h2⟩
  · intro n m hnm
    exact ((passEvent_pairwise_disjoint t hnm).mono inter_subset_right inter_subset_right)
  · intro n
    -- measurability of `{y | y ∈ Q (passage t y)} ∩ passEvent n t`
    have : {y | y ∈ Q (passage t y)} ∩ passEvent n t = Q n ∩ passEvent n t := by
      ext y
      simp only [mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨passage_eq_of_mem h2 ▸ h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨(passage_eq_of_mem h2).symm ▸ h1, h2⟩
    rw [this]
    exact (hQ n).inter (measurableSet_passEvent n t)

/-- Splitting a lower integral according to the value of the first-passage index. -/
lemma lintegral_passage_split {t : ℝ} (ht : 0 ≤ t) (G : ℕ → (ℕ → ℝ) → ℝ≥0∞) :
    ∫⁻ y, G (passage t y) y ∂(expSeq lam) = ∑' n, ∫⁻ y in passEvent n t, G n y ∂(expSeq lam) := by
  have hae : ∀ᵐ y ∂(expSeq lam), y ∈ ⋃ n, passEvent n t := by
    rw [iUnion_passEvent]
    exact ae_passage_exists ht
  conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hae]
  rw [lintegral_iUnion
    (fun n => measurableSet_passEvent n t) (passEvent_pairwise_disjoint t)]
  congr 1
  funext n
  exact setLIntegral_congr_fun (measurableSet_passEvent n t)
    (fun y hy => by rw [passage_eq_of_mem hy])

/-- **Regeneration at the window boundary.** Under i.i.d. `Exp(λ)` gaps, the residual sequence
after time `τ` is independent of the first window's (count, total wait) and is again i.i.d.
`Exp(λ)`: the joint law is the product. -/
theorem map_winData_winShift {τ : ℝ} (hτ : 0 ≤ τ) :
    (expSeq lam).map (fun y => (winData τ y, winShift τ y)) =
      ((expSeq lam).map (winData τ)).prod (expSeq lam) := by
  refine (Measure.prod_eq fun C B hC hB => ?_).symm
  rw [Measure.map_apply ((measurable_winData τ).prodMk (measurable_winShift τ)) (hC.prod hB),
    Measure.map_apply (measurable_winData τ) hC]
  have hQ : ∀ n, MeasurableSet (waitN n τ ⁻¹' (Prod.mk n ⁻¹' C)) := fun n =>
    measurable_waitN n τ (measurable_prodMk_left hC)
  have e1 : (fun y => (winData τ y, winShift τ y)) ⁻¹' (C ×ˢ B) =
      {y | y ∈ (fun n => waitN n τ ⁻¹' (Prod.mk n ⁻¹' C) ∩ shiftN n τ ⁻¹' B) (passage τ y)} := by
    ext y; simp [winData, winShift]
  have e2 : winData τ ⁻¹' C = {y | y ∈ (fun n => waitN n τ ⁻¹' (Prod.mk n ⁻¹' C)) (passage τ y)} := by
    ext y; simp [winData]
  rw [e1, e2, measure_passage_split hτ (fun n => (hQ n).inter (measurable_shiftN n τ hB)),
    measure_passage_split hτ hQ, ← ENNReal.tsum_mul_right]
  congr 1
  funext n
  rw [← inter_assoc]
  exact passEvent_indep n τ hτ (measurable_prodMk_left hC) hB

lemma measurePreserving_winShift {τ : ℝ} (hτ : 0 ≤ τ) :
    MeasurePreserving (winShift τ) (expSeq lam) (expSeq lam) := by
  refine ⟨measurable_winShift τ, ?_⟩
  have h := congrArg (Measure.map Prod.snd) (map_winData_winShift (lam := lam) hτ)
  rw [Measure.map_map measurable_snd ((measurable_winData τ).prodMk (measurable_winShift τ)),
    Measure.map_snd_prod, Measure.map_apply (measurable_winData τ) MeasurableSet.univ,
    preimage_univ, measure_univ, one_smul] at h
  exact h

lemma indepFun_winData_winShift {τ : ℝ} (hτ : 0 ≤ τ) :
    IndepFun (winData τ) (winShift τ) (expSeq lam) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_winData τ).aemeasurable
    (measurable_winShift τ).aemeasurable, (measurePreserving_winShift hτ).map_eq]
  exact map_winData_winShift hτ

/-- The count of the first window is `Poisson(λτ)`. -/
lemma hasLaw_passage {τ : ℝ} (hτ : 0 ≤ τ) :
    HasLaw (passage τ) (poissonMeasure (lam * τ).toNNReal) (expSeq lam) := by
  have hlam : 0 < lam := Fact.out
  refine ⟨(measurable_passage τ).aemeasurable, Measure.ext_of_singleton fun n => ?_⟩
  rw [Measure.map_apply (measurable_passage τ) (measurableSet_singleton n), poissonMeasure_singleton,
    Real.coe_toNNReal _ (by positivity), ← measure_passEvent n τ hτ]
  refine measure_congr ?_
  filter_upwards [ae_passage_exists (lam := lam) hτ] with y hy
  exact propext (mem_passEvent_iff hy).symm

lemma waitN_passage_nonneg {τ : ℝ} {y : ℕ → ℝ} (hy : ∃ j, τ ≤ psum y j) :
    0 ≤ waitN (passage τ y) τ y :=
  waitN_nonneg (mem_passEvent_passage hy)

/-- Expected total wait of the first window: `E[∑_{j<N_τ} (τ - T_j)] = λτ · τ/2`. -/
lemma lintegral_winData_snd {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫⁻ y, ENNReal.ofReal (winData τ y).2 ∂(expSeq lam) = ENNReal.ofReal (lam * τ * (τ / 2)) := by
  have hlam : 0 < lam := Fact.out
  have hr : (((lam * τ).toNNReal : ℝ≥0) : ℝ) = lam * τ := Real.coe_toNNReal _ (by positivity)
  refine (lintegral_passage_split (lam := lam) hτ (fun n y => ENNReal.ofReal (waitN n τ y))).trans ?_
  simp_rw [fun n => lintegral_waitN (lam := lam) n τ hτ]
  have hsum := integrable_poissonMeasure_iff.mp
    (integrable_natCast_poissonMeasure (lam * τ).toNNReal)
  have hint := integral_poissonMeasure (lam * τ).toNNReal (fun n : ℕ => (n : ℝ))
  rw [integral_natCast_poissonMeasure, hr] at hint
  simp only [hr, Real.norm_natCast, smul_eq_mul] at hsum hint
  have hs2 : Summable fun n : ℕ => (n : ℝ) * (τ / 2) *
      (exp (-(lam * τ)) * (lam * τ) ^ n / n.factorial) :=
    (hsum.mul_right (τ / 2)).congr fun n => by ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs2]
  congr 1
  rw [show (fun n : ℕ => (n : ℝ) * (τ / 2) * (exp (-(lam * τ)) * (lam * τ) ^ n / n.factorial)) =
      fun n : ℕ => (τ / 2) * ((exp (-(lam * τ)) * (lam * τ) ^ n / n.factorial) * n) from
    funext fun n => by ring, tsum_mul_left, ← hint]
  ring

lemma integrable_winData_snd {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (fun y => (winData τ y).2) (expSeq lam) := by
  have hnn : 0 ≤ᵐ[expSeq lam] fun y => (winData τ y).2 := by
    filter_upwards [ae_passage_exists (lam := lam) hτ] with y hy
    exact waitN_passage_nonneg hy
  refine ⟨(measurable_snd.comp (measurable_winData τ)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn, lintegral_winData_snd hτ]
  exact ENNReal.ofReal_lt_top

lemma integral_winData_snd {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ y, (winData τ y).2 ∂(expSeq lam) = lam * τ * (τ / 2) := by
  have hlam : 0 < lam := Fact.out
  have hnn : 0 ≤ᵐ[expSeq lam] fun y => (winData τ y).2 := by
    filter_upwards [ae_passage_exists (lam := lam) hτ] with y hy
    exact waitN_passage_nonneg hy
  rw [integral_eq_lintegral_of_nonneg_ae hnn
    (measurable_snd.comp (measurable_winData τ)).aestronglyMeasurable, lintegral_winData_snd hτ,
    ENNReal.toReal_ofReal (by positivity)]

/-! ### The windows `[kτ, (k+1)τ)` are i.i.d. -/

/-- Data (count, total wait) of window `k`: the first-window data of the `k`-times restarted
sequence. -/
noncomputable def winSeq (τ : ℝ) (k : ℕ) (y : ℕ → ℝ) : ℕ × ℝ := winData τ ((winShift τ)^[k] y)

omit [Fact (0 < lam)] in
lemma measurable_winSeq (τ : ℝ) (k : ℕ) : Measurable (winSeq τ k) :=
  (measurable_winData τ).comp ((measurable_winShift τ).iterate k)

omit [Fact (0 < lam)] in
lemma indepFun_comp_of_map_eq {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure α} [IsFiniteMeasure μ] {ν : Measure β}
    {φ : α → β} (hφ : Measurable φ) (hmap : μ.map φ = ν) {f : β → γ} {g : β → δ}
    (hf : Measurable f) (hg : Measurable g) (h : IndepFun f g ν) :
    IndepFun (f ∘ φ) (g ∘ φ) μ := by
  subst hmap
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable] at h
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.comp hφ).aemeasurable (hg.comp hφ).aemeasurable,
    ← Measure.map_map hf hφ, ← Measure.map_map hg hφ, ← h,
    Measure.map_map (hf.prodMk hg) hφ]
  rfl

lemma identDistrib_winSeq {τ : ℝ} (hτ : 0 ≤ τ) (k : ℕ) :
    IdentDistrib (winSeq τ k) (winSeq τ 0) (expSeq lam) (expSeq lam) where
  aemeasurable_fst := (measurable_winSeq τ k).aemeasurable
  aemeasurable_snd := (measurable_winSeq τ 0).aemeasurable
  map_eq := by
    rw [show winSeq τ k = winData τ ∘ (winShift τ)^[k] from rfl,
      show winSeq τ 0 = winData τ from rfl,
      ← Measure.map_map (measurable_winData τ) ((measurable_winShift τ).iterate k),
      ((measurePreserving_winShift hτ).iterate k).map_eq]

lemma indepFun_winSeq_of_lt {τ : ℝ} (hτ : 0 ≤ τ) {i j : ℕ} (hij : i < j) :
    IndepFun (winSeq τ i) (winSeq τ j) (expSeq lam) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = (m + 1) + i := ⟨j - i - 1, by omega⟩
  have h1 : IndepFun (winData τ) (winData τ ∘ (winShift τ)^[m] ∘ winShift τ) (expSeq lam) :=
    (indepFun_winData_winShift hτ).comp measurable_id
      ((measurable_winData τ).comp ((measurable_winShift τ).iterate m))
  have h2 := indepFun_comp_of_map_eq ((measurable_winShift τ).iterate i)
    ((measurePreserving_winShift hτ).iterate i).map_eq (measurable_winData τ)
    ((measurable_winData τ).comp (((measurable_winShift τ).iterate m).comp
      (measurable_winShift τ))) h1
  have e1 : winSeq τ i = winData τ ∘ (winShift τ)^[i] := rfl
  have e2 : winSeq τ ((m + 1) + i) =
      (winData τ ∘ (winShift τ)^[m] ∘ winShift τ) ∘ (winShift τ)^[i] := by
    funext y
    simp only [winSeq, Function.comp_apply]
    rw [Function.iterate_add_apply, Function.iterate_succ_apply]
  rw [e1, e2]
  exact h2

lemma indepFun_winSeq {τ : ℝ} (hτ : 0 ≤ τ) :
    Pairwise fun i j => IndepFun (winSeq τ i) (winSeq τ j) (expSeq lam) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact indepFun_winSeq_of_lt hτ h
  · exact (indepFun_winSeq_of_lt hτ h).symm

omit [Fact (0 < lam)] in
lemma winSeq_succ (τ : ℝ) (k : ℕ) (y : ℕ → ℝ) :
    winSeq τ (k + 1) y = winSeq τ k (winShift τ y) := by
  simp only [winSeq]
  rw [Function.iterate_succ_apply]

/-- The first `N` windows are independent with common law that of the first window
(induction on `N`, using the regeneration at `τ`). -/
lemma measure_iInter_winSeq {τ : ℝ} (hτ : 0 ≤ τ) (N : ℕ) : ∀ t : ℕ → Set (ℕ × ℝ),
    (∀ k, MeasurableSet (t k)) →
    expSeq lam (⋂ k ∈ Finset.range N, winSeq τ k ⁻¹' t k) =
      ∏ k ∈ Finset.range N, (expSeq lam).map (winData τ) (t k) := by
  induction N with
  | zero => intro t _; simp
  | succ N ih =>
    intro t ht
    have e : (⋂ k ∈ Finset.range (N + 1), winSeq τ k ⁻¹' t k) =
        (fun y => (winData τ y, winShift τ y)) ⁻¹'
          (t 0 ×ˢ ⋂ k ∈ Finset.range N, winSeq τ k ⁻¹' t (k + 1)) := by
      ext y
      simp only [mem_iInter, mem_preimage, Finset.mem_range, mem_prod]
      constructor
      · intro h
        refine ⟨h 0 (Nat.succ_pos N), fun k hk => ?_⟩
        rw [← winSeq_succ]
        exact h (k + 1) (by omega)
      · rintro ⟨h0, h⟩ k hk
        cases k with
        | zero => exact h0
        | succ k => rw [winSeq_succ]; exact h k (by omega)
    have hB : MeasurableSet (⋂ k ∈ Finset.range N, winSeq τ k ⁻¹' t (k + 1)) :=
      MeasurableSet.biInter (Finset.countable_toSet _) fun k _ =>
        measurable_winSeq τ k (ht (k + 1))
    rw [e, ← Measure.map_apply ((measurable_winData τ).prodMk (measurable_winShift τ))
      ((ht 0).prod hB), map_winData_winShift hτ, Measure.prod_prod,
      ih (fun k => t (k + 1)) (fun k => ht (k + 1)), Finset.prod_range_succ']
    ring

/-- **The windows are mutually independent**: under i.i.d. `Exp(λ)` gaps the window data
`(count, total wait)` of the windows `[kτ, (k+1)τ)`, `k = 0, 1, …`, are mutually independent. -/
theorem iIndepFun_winSeq {τ : ℝ} (hτ : 0 ≤ τ) :
    iIndepFun (fun k => winSeq τ k) (expSeq lam) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hS
  obtain ⟨N, hN⟩ : ∃ N, S ⊆ Finset.range N :=
    ⟨S.sup id + 1, fun k hk => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))⟩
  set t : ℕ → Set (ℕ × ℝ) := fun k => if k ∈ S then sets k else univ with ht_def
  have ht : ∀ k, MeasurableSet (t k) := fun k => by
    simp only [ht_def]
    split_ifs with h
    · exact hS k h
    · exact MeasurableSet.univ
  have e : (⋂ k ∈ S, winSeq τ k ⁻¹' sets k) = ⋂ k ∈ Finset.range N, winSeq τ k ⁻¹' t k := by
    ext y
    simp only [mem_iInter, mem_preimage, ht_def]
    constructor
    · intro h k _
      split_ifs with hk
      · exact h k hk
      · trivial
    · intro h k hk
      have := h k (hN hk)
      rwa [ite_eq_left hk] at this
  have h1 : ∀ k ∈ Finset.range N, k ∉ S → (expSeq lam).map (winData τ) (t k) = 1 := by
    intro k _ hk
    simp only [ht_def, ite_eq_right hk]
    rw [Measure.map_apply (measurable_winData τ) MeasurableSet.univ, preimage_univ, measure_univ]
  rw [e, measure_iInter_winSeq hτ N t ht, ← Finset.prod_subset hN h1]
  refine Finset.prod_congr rfl fun k hk => ?_
  simp only [ht_def, ite_eq_left hk]
  rw [← Measure.map_apply (measurable_winSeq τ k) (hS k hk), (identDistrib_winSeq hτ k).map_eq]
  rfl

end Exp

end PoissonProc

/-! ## The interface used by the timer proofs -/

/-- The part of `PoissonWindows` that the proofs of `prop:timer` actually use: per-window pairs
(number of records `Z k`, total wait `wait k`) that are pairwise independent and identically
distributed, with `Z 0 ~ Poisson(λτ)` and `E[wait 0] = λτ · τ/2`. `PoissonWindows` implies it
(`PoissonWindows.toTimerWindows`), and so does the exponential-arrival process
(`exists_timerWindows_exp`). -/
structure TimerWindows {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (lam τ : ℝ) where
  /-- number of records in window `k` -/
  Z : ℕ → Ω → ℕ
  /-- total wait of the records of window `k` until the window closes -/
  wait : ℕ → Ω → ℝ
  measurable_Z : ∀ k, Measurable (Z k)
  measurable_wait : ∀ k, Measurable (wait k)
  indep : Pairwise fun k l =>
    IndepFun (fun ω => (Z k ω, wait k ω)) (fun ω => (Z l ω, wait l ω)) P
  identDistrib : ∀ k, IdentDistrib (fun ω => (Z k ω, wait k ω)) (fun ω => (Z 0 ω, wait 0 ω)) P P
  hasLaw_Z : HasLaw (Z 0) (poissonMeasure (lam * τ).toNNReal) P
  integrable_wait : Integrable (wait 0) P
  integral_wait : ∫ ω, wait 0 ω ∂P = lam * τ * (τ / 2)

namespace TimerWindows

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam τ : ℝ} (W : TimerWindows P lam τ)

/-- Strong law of large numbers for a functional of the window pairs. -/
lemma slln {f : ℕ × ℝ → ℝ} (hf : Measurable f)
    (hint : Integrable (fun ω => f (W.Z 0 ω, W.wait 0 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ => (∑ k ∈ Finset.range m, f (W.Z k ω, W.wait k ω)) / m) atTop
      (𝓝 (∫ ω, f (W.Z 0 ω, W.wait 0 ω) ∂P)) :=
  strong_law_ae_real (fun k ω => f (W.Z k ω, W.wait k ω)) hint
    (fun _ _ hkl => (W.indep hkl).comp hf hf) (fun k => (W.identDistrib k).comp hf)

lemma slln_count (hτ : 0 < τ) (hlam : 0 < lam) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ => (∑ k ∈ Finset.range m, (W.Z k ω : ℝ)) / m) atTop
      (𝓝 (lam * τ)) := by
  have hr : (((lam * τ).toNNReal : ℝ≥0) : ℝ) = lam * τ := Real.coe_toNNReal _ (by positivity)
  have h := W.slln (f := fun p => (p.1 : ℝ))
    ((Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp measurable_fst)
    (W.hasLaw_Z.integrable_comp (integrable_natCast_poissonMeasure _))
  have e : ∫ ω, (W.Z 0 ω : ℝ) ∂P = ∫ n, (n : ℝ) ∂(poissonMeasure (lam * τ).toNNReal) :=
    W.hasLaw_Z.integral_comp Measurable.of_discrete.aestronglyMeasurable
  simp only at h
  rwa [e, integral_natCast_poissonMeasure, hr] at h

/-- Paper 1, Proposition `prop:timer`, cost clause, against the minimal interface: the long-run
cost per record `(∑_{k<m} cost_k)/(∑_{k<m} Z_k)` tends a.s. to
`(S(1 - e^{-λτ}) + h E[g Z]) / (λτ)`, `Z ~ Poisson(λτ)`. -/
theorem timer_cost_longrun (hlam : 0 < lam) (hτ : 0 < τ) (S h : ℝ) {g : ℕ → ℝ}
    (hg : Integrable g (poissonMeasure (lam * τ).toNNReal)) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ => (∑ k ∈ Finset.range m, windowCost S h g (W.Z k ω)) /
        (∑ k ∈ Finset.range m, (W.Z k ω : ℝ))) atTop
      (𝓝 ((S * (1 - exp (-(lam * τ))) + h * ∫ z, g z ∂(poissonMeasure (lam * τ).toNNReal)) /
        (lam * τ))) := by
  have hr : (((lam * τ).toNNReal : ℝ≥0) : ℝ) = lam * τ := Real.coe_toNNReal _ (by positivity)
  have hc := W.slln (f := fun p => windowCost S h g p.1)
    ((Measurable.of_discrete (f := windowCost S h g)).comp measurable_fst)
    (W.hasLaw_Z.integrable_comp (PoissonWindows.integrable_windowCost _ S h hg))
  have e : ∫ ω, windowCost S h g (W.Z 0 ω) ∂P =
      ∫ z, windowCost S h g z ∂(poissonMeasure (lam * τ).toNNReal) :=
    W.hasLaw_Z.integral_comp (f := windowCost S h g) Measurable.of_discrete.aestronglyMeasurable
  simp only at hc
  rw [e, PoissonWindows.integral_windowCost _ S h hg, hr] at hc
  filter_upwards [hc, W.slln_count hτ hlam] with ω hA hB
  exact tendsto_div_of_tendsto_avg (by positivity) hA hB

/-- Paper 1, Proposition `prop:timer`, delay clause, against the minimal interface: the long-run
mean delay per record `(∑_{k<m} wait_k)/(∑_{k<m} Z_k)` tends a.s. to `τ/2`. -/
theorem timer_delay_longrun (hlam : 0 < lam) (hτ : 0 < τ) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ => (∑ k ∈ Finset.range m, W.wait k ω) /
        (∑ k ∈ Finset.range m, (W.Z k ω : ℝ))) atTop (𝓝 (τ / 2)) := by
  have hw := W.slln (f := fun p => p.2) measurable_snd W.integrable_wait
  simp only at hw
  rw [W.integral_wait] at hw
  filter_upwards [hw, W.slln_count hτ hlam] with ω hA hB
  have := tendsto_div_of_tendsto_avg (by positivity) hA hB
  rwa [show lam * τ * (τ / 2) / (lam * τ) = τ / 2 by field_simp] at this

end TimerWindows

/-- `PoissonWindows` (the window representation of `Timer.lean`) satisfies the minimal interface,
with `wait k = ∑_{j < Z k} (τ - U k j)`. So `TimerWindows` is a weakening of `PoissonWindows`. -/
noncomputable def PoissonWindows.toTimerWindows {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam τ : ℝ} (W : PoissonWindows P lam τ) (hlam : 0 ≤ lam) (hτ : 0 < τ) :
    TimerWindows P lam τ where
  Z := W.Z
  wait k ω := windowWait τ (W.window k ω)
  measurable_Z := W.measurable_Z
  measurable_wait k := (measurable_windowWait τ).comp
    ((W.measurable_Z k).prodMk (measurable_pi_iff.mpr (W.measurable_U k)))
  indep k l hkl := (W.indep.indepFun hkl).comp
    (measurable_fst.prodMk (measurable_windowWait τ)) (measurable_fst.prodMk (measurable_windowWait τ))
  identDistrib k := ((W.hasLaw k).identDistrib (W.hasLaw 0)).comp
    (measurable_fst.prodMk (measurable_windowWait τ))
  hasLaw_Z := W.hasLaw_Z hτ 0
  integrable_wait := (W.hasLaw 0).integrable_comp (integrable_windowWait lam hτ)
  integral_wait := by
    have e : ∫ ω, windowWait τ (W.window 0 ω) ∂P = ∫ y, windowWait τ y ∂(windowLaw lam τ) :=
      (W.hasLaw 0).integral_comp (measurable_windowWait τ).aestronglyMeasurable
    rw [e, integral_windowWait hlam hτ]

/-! ## Windows of the exponential-arrival process -/

namespace PoissonProc

/-- On the path space: the exponential-arrival windows satisfy the interface. -/
noncomputable def expTimerWindows (lam : ℝ) [Fact (0 < lam)] {τ : ℝ} (hτ : 0 ≤ τ) :
    TimerWindows (expSeq lam) lam τ where
  Z k y := (winSeq τ k y).1
  wait k y := (winSeq τ k y).2
  measurable_Z k := measurable_fst.comp (measurable_winSeq τ k)
  measurable_wait k := measurable_snd.comp (measurable_winSeq τ k)
  indep := indepFun_winSeq hτ
  identDistrib k := identDistrib_winSeq hτ k
  hasLaw_Z := hasLaw_passage hτ
  integrable_wait := integrable_winData_snd hτ
  integral_wait := integral_winData_snd hτ

/-! ### Deterministic link: windows of the restarted sequence = windows of the arrivals -/

lemma psum_succ (y : ℕ → ℝ) (j : ℕ) : psum y (j + 1) = psum y j + y (j + 1) := by
  unfold psum
  rw [Finset.sum_range_succ]

lemma psum_shiftN (n : ℕ) (t : ℝ) (z : ℕ → ℝ) (j : ℕ) :
    psum (shiftN n t z) j = psum z (n + j) - t := by
  induction j with
  | zero => simp [shiftN]
  | succ j ih =>
    rw [psum_succ, ih, show n + (j + 1) = (n + j) + 1 by ring, psum_succ]
    simp only [shiftN, consSeq_succ]
    rw [show n + 1 + j = n + j + 1 by ring]
    ring

lemma psum_mono {y : ℕ → ℝ} (hpos : ∀ i, 0 ≤ y i) {i j : ℕ} (hij : i ≤ j) : psum y i ≤ psum y j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ => hpos k

lemma le_psum_passage {t : ℝ} {y : ℕ → ℝ} (h : ∃ j, t ≤ psum y j) : t ≤ psum y (passage t y) :=
  (mem_passEvent_passage h).2

lemma psum_lt_of_lt_passage {t : ℝ} {y : ℕ → ℝ} (h : ∃ j, t ≤ psum y j) {j : ℕ}
    (hj : j < passage t y) : psum y j < t :=
  (mem_passEvent_passage h).1 j hj

lemma passage_le_of_le {t : ℝ} {y : ℕ → ℝ} {j : ℕ} (hj : t ≤ psum y j) : passage t y ≤ j := by
  by_contra hlt
  exact absurd hj (not_le.mpr (psum_lt_of_lt_passage ⟨j, hj⟩ (not_le.mp hlt)))

lemma passage_mono {a b : ℝ} (hab : a ≤ b) {y : ℕ → ℝ} (hb : ∃ j, b ≤ psum y j) :
    passage a y ≤ passage b y :=
  passage_le_of_le (hab.trans (le_psum_passage hb))

/-- After `k` restarts the arrival times are those of the original sequence from index
`passage (kτ) y` on, shifted by `kτ`. -/
lemma psum_iterate_winShift {τ : ℝ} (hτ : 0 ≤ τ) {y : ℕ → ℝ} (hpos : ∀ i, 0 ≤ y i)
    (hpass : ∀ t : ℝ, ∃ j, t ≤ psum y j) (k : ℕ) :
    (∀ j, psum ((winShift τ)^[k] y) j = psum y (passage (k * τ) y + j) - k * τ) ∧
      passage τ ((winShift τ)^[k] y) = passage ((k + 1 : ℕ) * τ) y - passage (k * τ) y := by
  induction k with
  | zero =>
    have h0 : passage 0 y = 0 :=
      passage_eq_of_mem ⟨fun j hj => absurd hj (Nat.not_lt_zero j), by simpa using hpos 0⟩
    refine ⟨fun j => by simp [h0], ?_⟩
    simp [h0]
  | succ k ih =>
    obtain ⟨ih1, -⟩ := ih
    set z := (winShift τ)^[k] y with hz
    set p := passage (k * τ) y
    set q := passage ((k + 1 : ℕ) * τ) y
    have hkk : (k : ℝ) * τ ≤ ((k + 1 : ℕ) : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) hτ
    have hpq : p ≤ q := passage_mono hkk (hpass _)
    have hzq : passage τ z = q - p := by
      refine passage_eq_of_mem ⟨fun j hj => ?_, ?_⟩
      · rw [ih1]
        have := psum_lt_of_lt_passage (hpass (((k + 1 : ℕ) : ℝ) * τ)) (show p + j < q by omega)
        push_cast at this ⊢
        linarith
      · rw [ih1, show p + (q - p) = q by omega]
        have h3 : ((k + 1 : ℕ) : ℝ) * τ ≤ psum y q := le_psum_passage (hpass _)
        push_cast at h3 ⊢
        linarith
    have h1 : ∀ j, psum ((winShift τ)^[k + 1] y) j = psum y (q + j) - ((k + 1 : ℕ) : ℝ) * τ := by
      intro j
      rw [Function.iterate_succ_apply', ← hz, winShift, psum_shiftN, hzq, ih1,
        show p + (q - p + j) = q + j by omega]
      push_cast
      ring
    refine ⟨h1, ?_⟩
    set r := passage ((k + 1 + 1 : ℕ) * τ) y
    have hqr : q ≤ r :=
      passage_mono (mul_le_mul_of_nonneg_right (by push_cast; linarith) hτ) (hpass _)
    refine passage_eq_of_mem ⟨fun j hj => ?_, ?_⟩
    · rw [h1]
      have := psum_lt_of_lt_passage (hpass (((k + 1 + 1 : ℕ) : ℝ) * τ)) (show q + j < r by omega)
      push_cast at this ⊢
      linarith
    · rw [h1, show q + (r - q) = r by omega]
      have h3 : ((k + 1 + 1 : ℕ) : ℝ) * τ ≤ psum y r := le_psum_passage (hpass _)
      push_cast at h3 ⊢
      linarith

/-- The data of window `k` of the restarted sequence are the count and total wait of the arrivals
with index in `[passage (kτ), passage ((k+1)τ))`. -/
lemma winSeq_eq {τ : ℝ} (hτ : 0 ≤ τ) {y : ℕ → ℝ} (hpos : ∀ i, 0 ≤ y i)
    (hpass : ∀ t : ℝ, ∃ j, t ≤ psum y j) (k : ℕ) :
    winSeq τ k y = (passage ((k + 1 : ℕ) * τ) y - passage (k * τ) y,
      ∑ j ∈ Finset.Ico (passage (k * τ) y) (passage ((k + 1 : ℕ) * τ) y),
        (((k + 1 : ℕ) : ℝ) * τ - psum y j)) := by
  obtain ⟨h1, h2⟩ := psum_iterate_winShift hτ hpos hpass k
  simp only [winSeq, winData, h2, Prod.mk.injEq, true_and]
  rw [waitN, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h1]
  push_cast
  ring

/-- With nonnegative gaps, the arrivals in `[kτ, (k+1)τ)` are exactly the indices in
`[passage (kτ), passage ((k+1)τ))`. -/
lemma setOf_window_eq {y : ℕ → ℝ} (hpos : ∀ i, 0 ≤ y i)
    (hpass : ∀ t : ℝ, ∃ j, t ≤ psum y j) (a b : ℝ) :
    {j | a ≤ psum y j ∧ psum y j < b} = ↑(Finset.Ico (passage a y) (passage b y)) := by
  ext j
  simp only [mem_ofPred_eq, Finset.coe_Ico, mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨passage_le_of_le h1, ?_⟩
    by_contra hle
    exact absurd ((le_psum_passage (hpass b)).trans (psum_mono hpos (not_lt.mp hle)))
      (not_le.mpr h2)
  · rintro ⟨h1, h2⟩
    exact ⟨(le_psum_passage (hpass a)).trans (psum_mono hpos h1), psum_lt_of_lt_passage (hpass b) h2⟩

end PoissonProc

/-! ## Timer-closed batches for the exponential-arrival process of `lem:delay` -/

section ExpArrivals

variable {Ω : Type*}

/-- Arrival time of record `j`: `T_j = X_0 + ⋯ + X_j` (the arrival times of `Delay.lean`;
`X_0` is the time of the first arrival). -/
def arrivalTime (X : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range (j + 1), X i ω

/-- The records closed by the `k`-th timer tick: indices `j` with `kτ ≤ T_j < (k+1)τ`. -/
def windowArrivals (X : ℕ → Ω → ℝ) (τ : ℝ) (k : ℕ) (ω : Ω) : Set ℕ :=
  {j | (k : ℝ) * τ ≤ arrivalTime X j ω ∧ arrivalTime X j ω < ((k : ℝ) + 1) * τ}

/-- `Z_k = #{j : kτ ≤ T_j < (k+1)τ}`, the size of batch `k` (`Set.ncard`, which is `0` on the
null event that the set is infinite). -/
noncomputable def windowCount (X : ℕ → Ω → ℝ) (τ : ℝ) (k : ℕ) (ω : Ω) : ℕ :=
  (windowArrivals X τ k ω).ncard

/-- Total delay of batch `k`: record `j` waits `(k+1)τ - T_j` for the timer to close its batch
(`finsum`, which is `0` on the null event that the set is infinite). -/
noncomputable def windowDelay (X : ℕ → Ω → ℝ) (τ : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ᶠ j ∈ windowArrivals X τ k ω, (((k : ℝ) + 1) * τ - arrivalTime X j ω)

open PoissonProc

variable [MeasurableSpace Ω] {P : Measure Ω} {lam τ : ℝ} {X : ℕ → Ω → ℝ}

lemma ae_nonneg_expSeq (lam : ℝ) [Fact (0 < lam)] : ∀ᵐ y ∂(expSeq lam), ∀ i, 0 ≤ y i := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure lam) i).measure_preimage
    measurableSet_Iio.nullMeasurableSet (s := Iio (0 : ℝ))
  rw [expMeasure_Iio_zero] at h
  convert h using 2
  ext y
  simp

/-- The data of timer window `k`: (batch size `Z_k`, total delay of the batch). -/
noncomputable def windowData (X : ℕ → Ω → ℝ) (τ : ℝ) (k : ℕ) (ω : Ω) : ℕ × ℝ :=
  (windowCount X τ k ω, windowDelay X τ k ω)

/-- Almost surely, for every `k`, the data of timer window `k` of the arrival process are those
computed on the path space by restarting the gap sequence at the window boundaries. -/
lemma ae_windowData_eq (hlam : 0 < lam) (hτ : 0 ≤ τ) (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (expMeasure lam) P) :
    ∀ᵐ ω ∂P, ∀ k, windowData X τ k ω = winSeq τ k (fun i => X i ω) := by
  have : Fact (0 < lam) := ⟨hlam⟩
  have hYm : Measurable (fun ω i => X i ω) := measurable_pi_iff.mpr hmeas
  have hY : HasLaw (fun ω i => X i ω) (expSeq lam) P :=
    hind.hasLaw_infinitePi (fun l => hX l) hYm.aemeasurable
  have hgood : ∀ᵐ y ∂(expSeq lam), (∀ i, 0 ≤ y i) ∧ ∀ t : ℝ, ∃ j, t ≤ psum y j := by
    filter_upwards [ae_nonneg_expSeq lam, ae_passage_exists_all] with y h1 h2
    exact ⟨h1, h2⟩
  rw [← hY.map_eq] at hgood
  filter_upwards [ae_of_ae_map hYm.aemeasurable hgood] with ω hω k
  obtain ⟨hpos, hpass⟩ := hω
  have hw := winSeq_eq (y := fun i => X i ω) hτ hpos hpass k
  have hset : windowArrivals X τ k ω = ↑(Finset.Ico (passage (k * τ) (fun i => X i ω))
      (passage ((k + 1 : ℕ) * τ) (fun i => X i ω))) := by
    rw [← setOf_window_eq hpos hpass]
    simp only [windowArrivals, Nat.cast_succ]
    rfl
  rw [hw]
  simp only [windowData, windowCount, windowDelay, hset, Set.ncard_coe_finset, Nat.card_Ico,
    finsum_mem_coe_finset, Prod.mk.injEq, true_and]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rfl

/-- **The exponential-arrival process satisfies the timer interface.** With i.i.d. `Exp(λ)`
inter-arrival times, the batch sizes `windowCount X τ k` and batch delays `windowDelay X τ k` of
the timer windows `[kτ, (k+1)τ)` agree a.s., for all `k` at once, with a `TimerWindows` structure:
pairwise independent, identically distributed pairs with `Z ~ Poisson(λτ)` and
`E[wait] = λτ · τ/2`. (Regeneration at the window boundaries, `map_winData_winShift`, and the
Erlang–Poisson identity, `measure_passEvent`.) -/
theorem exists_timerWindows_exp (hlam : 0 < lam) (hτ : 0 ≤ τ) (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (expMeasure lam) P) :
    ∃ W : TimerWindows P lam τ, ∀ᵐ ω ∂P, ∀ k,
      W.Z k ω = windowCount X τ k ω ∧ W.wait k ω = windowDelay X τ k ω := by
  have : Fact (0 < lam) := ⟨hlam⟩
  have : IsProbabilityMeasure P := (hX 0).isProbabilityMeasure
  have hYm : Measurable (fun ω i => X i ω) := measurable_pi_iff.mpr hmeas
  have hY : HasLaw (fun ω i => X i ω) (expSeq lam) P :=
    hind.hasLaw_infinitePi (fun l => hX l) hYm.aemeasurable
  have hlawk : ∀ k, HasLaw (winSeq τ k) ((expSeq lam).map (winSeq τ 0)) (expSeq lam) := fun k =>
    ⟨(measurable_winSeq τ k).aemeasurable, (identDistrib_winSeq hτ k).map_eq⟩
  refine ⟨{
    Z := fun k ω => (winSeq τ k (fun i => X i ω)).1
    wait := fun k ω => (winSeq τ k (fun i => X i ω)).2
    measurable_Z := fun k => measurable_fst.comp ((measurable_winSeq τ k).comp hYm)
    measurable_wait := fun k => measurable_snd.comp ((measurable_winSeq τ k).comp hYm)
    indep := fun k l hkl => indepFun_comp_of_map_eq hYm hY.map_eq (measurable_winSeq τ k)
      (measurable_winSeq τ l) (indepFun_winSeq hτ hkl)
    identDistrib := fun k => ((hlawk k).comp hY).identDistrib ((hlawk 0).comp hY)
    hasLaw_Z := (hasLaw_passage hτ).comp hY
    integrable_wait := hY.integrable_comp (integrable_winData_snd hτ)
    integral_wait := by
      have e : ∫ ω, (winSeq τ 0 (fun i => X i ω)).2 ∂P = ∫ y, (winData τ y).2 ∂(expSeq lam) :=
        hY.integral_comp (measurable_snd.comp (measurable_winData τ)).aestronglyMeasurable
      rw [e, integral_winData_snd hτ] }, ?_⟩
  filter_upwards [ae_windowData_eq hlam hτ hmeas hind hX] with ω hω k
  exact ⟨(congrArg Prod.fst (hω k)).symm, (congrArg Prod.snd (hω k)).symm⟩

omit [MeasurableSpace Ω] in
lemma iIndepFun_comp_of_map_eq {α β : Type*} {γ : ℕ → Type*} [MeasurableSpace α]
    [MeasurableSpace β] [∀ k, MeasurableSpace (γ k)] {μ : Measure α} {ν : Measure β}
    {φ : α → β} (hφ : Measurable φ) (hmap : μ.map φ = ν) {f : ∀ k, β → γ k}
    (hf : ∀ k, Measurable (f k)) (h : iIndepFun f ν) :
    iIndepFun (fun k => f k ∘ φ) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S sets hS
  have hm : MeasurableSet (⋂ k ∈ S, f k ⁻¹' sets k) :=
    MeasurableSet.biInter (Finset.countable_toSet _) fun k hk => hf k (hS k hk)
  have e : (⋂ k ∈ S, (f k ∘ φ) ⁻¹' sets k) = φ ⁻¹' ⋂ k ∈ S, f k ⁻¹' sets k := by
    ext; simp
  rw [e, ← Measure.map_apply hφ hm, hmap, h S hS]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Set.preimage_comp, ← Measure.map_apply hφ (hf k (hS k hk)), hmap]

/-- Every timer window has the law of the first window's data on the path space. -/
lemma hasLaw_windowData_exp (hlam : 0 < lam) (hτ : 0 ≤ τ) (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (expMeasure lam) P) (k : ℕ) :
    letI : Fact (0 < lam) := ⟨hlam⟩
    HasLaw (windowData X τ k) ((expSeq lam).map (winData τ)) P := by
  have : Fact (0 < lam) := ⟨hlam⟩
  have hYm : Measurable (fun ω i => X i ω) := measurable_pi_iff.mpr hmeas
  have hY : HasLaw (fun ω i => X i ω) (expSeq lam) P :=
    hind.hasLaw_infinitePi (fun l => hX l) hYm.aemeasurable
  have h1 : HasLaw (winSeq τ k) ((expSeq lam).map (winSeq τ 0)) (expSeq lam) :=
    ⟨(measurable_winSeq τ k).aemeasurable, (identDistrib_winSeq hτ k).map_eq⟩
  refine (h1.comp hY).congr ?_
  filter_upwards [ae_windowData_eq hlam hτ hmeas hind hX] with ω hω
  exact hω k

/-- Paper 1, proof of Proposition `prop:timer`, "the windows are independent", derived for the
process of `lem:delay`: the data (batch size, total batch delay) of the timer windows
`[kτ, (k+1)τ)`, `k = 0, 1, 2, …`, are mutually independent. -/
theorem iIndepFun_windowData_exp (hlam : 0 < lam) (hτ : 0 ≤ τ) (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (expMeasure lam) P) :
    iIndepFun (windowData X τ) P := by
  have : Fact (0 < lam) := ⟨hlam⟩
  have hYm : Measurable (fun ω i => X i ω) := measurable_pi_iff.mpr hmeas
  have hY : HasLaw (fun ω i => X i ω) (expSeq lam) P :=
    hind.hasLaw_infinitePi (fun l => hX l) hYm.aemeasurable
  have h := iIndepFun_comp_of_map_eq hYm hY.map_eq (measurable_winSeq τ)
    (iIndepFun_winSeq (lam := lam) hτ)
  refine (iIndepFun_congr fun k => ?_).mp h
  filter_upwards [ae_windowData_eq hlam hτ hmeas hind hX] with ω hω
  exact (hω k).symm

/-- Paper 1, proof of Proposition `prop:timer`, "the windows are i.i.d. cycles", derived for the
process of `lem:delay`: all timer windows have the same joint law of (batch size, total delay). -/
theorem identDistrib_windowData_exp (hlam : 0 < lam) (hτ : 0 ≤ τ)
    (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (expMeasure lam) P) (k : ℕ) :
    IdentDistrib (windowData X τ k) (windowData X τ 0) P P :=
  (hasLaw_windowData_exp hlam hτ hmeas hind hX k).identDistrib
    (hasLaw_windowData_exp hlam hτ hmeas hind hX 0)

/-- Paper 1, proof of Proposition `prop:timer`, "each window holds `Z ~ Poisson(λτ)` arrivals",
derived for the process of `lem:delay` (Erlang–Poisson identity plus regeneration):
`Z_k = #{j : kτ ≤ T_j < (k+1)τ} ~ Poisson(λτ)` for every `k`. -/
theorem hasLaw_windowCount_exp (hlam : 0 < lam) (hτ : 0 ≤ τ) (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (expMeasure lam) P) (k : ℕ) :
    HasLaw (windowCount X τ k) (poissonMeasure (lam * τ).toNNReal) P := by
  have : Fact (0 < lam) := ⟨hlam⟩
  have h := hasLaw_windowData_exp hlam hτ hmeas hind hX k
  have hfst : HasLaw (Prod.fst : ℕ × ℝ → ℕ) (poissonMeasure (lam * τ).toNNReal)
      ((expSeq lam).map (winData τ)) := by
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    rw [Measure.map_map measurable_fst (measurable_winData τ)]
    exact (hasLaw_passage hτ).map_eq
  exact hfst.comp h

/-- The total delay of a timer window is integrable. -/
theorem integrable_windowDelay_exp (hlam : 0 < lam) (hτ : 0 ≤ τ) (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (expMeasure lam) P) (k : ℕ) :
    Integrable (windowDelay X τ k) P := by
  have : Fact (0 < lam) := ⟨hlam⟩
  have h := hasLaw_windowData_exp hlam hτ hmeas hind hX k
  have hi : Integrable (Prod.snd : ℕ × ℝ → ℝ) ((expSeq lam).map (winData τ)) :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable
      (measurable_winData τ).aemeasurable).mpr (integrable_winData_snd hτ)
  exact h.integrable_comp hi

/-- Paper 1, proof of Proposition `prop:timer`, "the expected total wait per window is
`λτ · τ/2`", derived for the process of `lem:delay`:
`E[∑_{j : kτ ≤ T_j < (k+1)τ} ((k+1)τ - T_j)] = λτ · τ/2` for every `k`. -/
theorem integral_windowDelay_exp (hlam : 0 < lam) (hτ : 0 ≤ τ) (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (expMeasure lam) P) (k : ℕ) :
    ∫ ω, windowDelay X τ k ω ∂P = lam * τ * (τ / 2) := by
  have : Fact (0 < lam) := ⟨hlam⟩
  have h := hasLaw_windowData_exp hlam hτ hmeas hind hX k
  have e : ∫ ω, windowDelay X τ k ω ∂P = ∫ p, p.2 ∂((expSeq lam).map (winData τ)) :=
    h.integral_comp (f := Prod.snd) measurable_snd.aestronglyMeasurable
  rw [e, integral_map (measurable_winData τ).aemeasurable measurable_snd.aestronglyMeasurable]
  exact integral_winData_snd hτ

/-- Paper 1, Proposition `prop:timer`, cost clause, **for the process of `lem:delay`**: arrivals
`T_j = X_0 + ⋯ + X_j` with i.i.d. `Exp(λ)` gaps, a batch closed every `τ` seconds (an empty batch
is not signed). For any per-batch path cost `g` with `E|g(Z)| < ∞`, `Z ~ Poisson(λτ)`, the long-run
cost per record `(∑_{k<m} cost_k)/(∑_{k<m} Z_k)` tends a.s. to
`(S(1 - e^{-λτ}) + h E[g Z])/(λτ)`, where `Z_k = #{j : kτ ≤ T_j < (k+1)τ}` and
`cost_k = S·1{Z_k ≥ 1} + h·g(Z_k)`. -/
theorem timer_cost_longrun_exp (hlam : 0 < lam) (hτ : 0 < τ) (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (expMeasure lam) P) (S h : ℝ) {g : ℕ → ℝ}
    (hg : Integrable g (poissonMeasure (lam * τ).toNNReal)) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ => (∑ k ∈ Finset.range m, windowCost S h g (windowCount X τ k ω)) /
        (∑ k ∈ Finset.range m, (windowCount X τ k ω : ℝ))) atTop
      (𝓝 ((S * (1 - exp (-(lam * τ))) + h * ∫ z, g z ∂(poissonMeasure (lam * τ).toNNReal)) /
        (lam * τ))) := by
  obtain ⟨W, hW⟩ := exists_timerWindows_exp hlam hτ.le hmeas hind hX
  filter_upwards [W.timer_cost_longrun hlam hτ S h hg, hW] with ω h1 h2
  simpa only [fun k => (h2 k).1] using h1

/-- Paper 1, Proposition `prop:timer`, delay clause, **for the process of `lem:delay`**: the
long-run mean delay per record `(∑_{k<m} ∑_{j : kτ ≤ T_j < (k+1)τ} ((k+1)τ - T_j))/(∑_{k<m} Z_k)`
tends a.s. to `τ/2`. -/
theorem timer_delay_longrun_exp (hlam : 0 < lam) (hτ : 0 < τ) (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (expMeasure lam) P) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ => (∑ k ∈ Finset.range m, windowDelay X τ k ω) /
        (∑ k ∈ Finset.range m, (windowCount X τ k ω : ℝ))) atTop (𝓝 (τ / 2)) := by
  obtain ⟨W, hW⟩ := exists_timerWindows_exp hlam hτ.le hmeas hind hX
  filter_upwards [W.timer_delay_longrun hlam hτ, hW] with ω h1 h2
  simpa only [fun k => (h2 k).1, fun k => (h2 k).2] using h1

/-- Paper 1, Proposition `prop:timer`, padded trees, for the process of `lem:delay`:
`c_τ = (S(1 - e^{-λτ}) + h E[Z ⌈log₂ Z⌉]) / (λτ)`, `Z ~ Poisson(λτ)`. -/
theorem timer_cost_padded_exp (hlam : 0 < lam) (hτ : 0 < τ) (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (expMeasure lam) P) (S h : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ =>
        (∑ k ∈ Finset.range m, windowCost S h pathPadded (windowCount X τ k ω)) /
        (∑ k ∈ Finset.range m, (windowCount X τ k ω : ℝ))) atTop
      (𝓝 ((S * (1 - exp (-(lam * τ))) +
        h * ∫ z, (z : ℝ) * Nat.clog 2 z ∂(poissonMeasure (lam * τ).toNNReal)) / (lam * τ))) :=
  timer_cost_longrun_exp hlam hτ hmeas hind hX S h (integrable_pathPadded _)

/-- Paper 1, Proposition `prop:timer`, complete unpadded trees, for the process of `lem:delay`:
`Z ⌈log₂ Z⌉` is replaced by `(⌈log₂ Z⌉ + 1) Z - 2^⌈log₂ Z⌉` (read as `0` when `Z = 0`). -/
theorem timer_cost_complete_exp (hlam : 0 < lam) (hτ : 0 < τ) (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (expMeasure lam) P) (S h : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ =>
        (∑ k ∈ Finset.range m, windowCost S h pathComplete (windowCount X τ k ω)) /
        (∑ k ∈ Finset.range m, (windowCount X τ k ω : ℝ))) atTop
      (𝓝 ((S * (1 - exp (-(lam * τ))) +
        h * ∫ z, pathComplete z ∂(poissonMeasure (lam * τ).toNNReal)) / (lam * τ))) :=
  timer_cost_longrun_exp hlam hτ hmeas hind hX S h (integrable_pathComplete _)

/-! ### Mean delay over the first `N` records -/

/-- Delay of record `j` under timer-closed batching: it arrives at `T_j` and its batch is closed
by the next tick, at `(⌊T_j/τ⌋ + 1)τ`. -/
noncomputable def recordDelay (X : ℕ → Ω → ℝ) (τ : ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  ((⌊arrivalTime X j ω / τ⌋₊ : ℝ) + 1) * τ - arrivalTime X j ω

omit [MeasurableSpace Ω] in
lemma recordDelay_nonneg (hτ : 0 < τ) (ω : Ω) (j : ℕ) :
    0 ≤ recordDelay X τ j ω := by
  have h := Nat.lt_floor_add_one (arrivalTime X j ω / τ)
  rw [div_lt_iff₀ hτ] at h
  unfold recordDelay
  linarith

omit [MeasurableSpace Ω] in
lemma recordDelay_of_mem (hτ : 0 < τ) {ω : Ω} {k j : ℕ}
    (h1 : (k : ℝ) * τ ≤ arrivalTime X j ω) (h2 : arrivalTime X j ω < ((k : ℝ) + 1) * τ) :
    recordDelay X τ j ω = ((k : ℝ) + 1) * τ - arrivalTime X j ω := by
  have h0 : 0 ≤ arrivalTime X j ω / τ :=
    div_nonneg ((mul_nonneg (Nat.cast_nonneg k) hτ.le).trans h1) hτ.le
  have hk : ⌊arrivalTime X j ω / τ⌋₊ = k := by
    rw [Nat.floor_eq_iff h0, le_div_iff₀ hτ, div_lt_iff₀ hτ]
    exact ⟨h1, h2⟩
  simp only [recordDelay, hk]

/-- Averages along a subsequence of indices: if `T` is nondecreasing with `T 0 = 0`, `B` is
nondecreasing with `B 0 = 0`, `T (B m) / B m → c` and `B m / m → L > 0`, then `T N / N → c`. -/
lemma tendsto_avg_of_tendsto_subseq {T : ℕ → ℝ} {B : ℕ → ℕ} {c L : ℝ} (hL : 0 < L)
    (hT : Monotone T) (hT0 : T 0 = 0) (hBmono : Monotone B) (hB0 : B 0 = 0)
    (hA : Tendsto (fun m => T (B m) / B m) atTop (𝓝 c))
    (hB : Tendsto (fun m : ℕ => (B m : ℝ) / m) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ => T N / N) atTop (𝓝 c) := by
  classical
  have hTnn : ∀ N, 0 ≤ T N := fun N => hT0 ▸ hT (Nat.zero_le N)
  have hBinf : Tendsto (fun m => (B m : ℝ)) atTop atTop := by
    refine (hB.pos_mul_atTop hL tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    field_simp
  have hB1 : Tendsto (fun m : ℕ => (B (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 L) :=
    hB.comp (tendsto_add_atTop_nat 1)
  have hm1 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) / m) atTop (𝓝 1) := by
    have h : Tendsto (fun m : ℕ => 1 + 1 / (m : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    push_cast
    field_simp
  have hm2 : Tendsto (fun m : ℕ => (m : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    refine (tendsto_natCast_div_add_atTop (1 : ℝ)).congr' (Eventually.of_forall fun m => ?_)
    push_cast
    rfl
  have hBpos : ∀ᶠ m in atTop, (0 : ℝ) < B m := hBinf.eventually_gt_atTop 0
  have hlow : Tendsto (fun m : ℕ => T (B m) / B (m + 1)) atTop (𝓝 c) := by
    have h := hA.mul ((hB.div hB1 hL.ne').mul hm2)
    rw [div_self hL.ne', one_mul, mul_one] at h
    refine h.congr' ?_
    filter_upwards [hBpos, eventually_ge_atTop 1] with m hm hm1'
    have h1 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have h2 : (0 : ℝ) < B (m + 1) := hm.trans_le (by exact_mod_cast hBmono (Nat.le_succ m))
    have h3 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h4 : (B m : ℝ) ≠ 0 := hm.ne'
    simp only [Pi.div_apply]
    field_simp
  have hup : Tendsto (fun m : ℕ => T (B (m + 1)) / B m) atTop (𝓝 c) := by
    have h := (hA.comp (tendsto_add_atTop_nat 1)).mul ((hB1.div hB hL.ne').mul hm1)
    rw [div_self hL.ne', one_mul, mul_one] at h
    refine h.congr' ?_
    filter_upwards [hBpos, eventually_ge_atTop 1] with m hm hm1'
    have h1 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have h2 : (0 : ℝ) < B (m + 1) := hm.trans_le (by exact_mod_cast hBmono (Nat.le_succ m))
    have h3 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h4 : (B m : ℝ) ≠ 0 := hm.ne'
    simp only [Pi.div_apply, Function.comp_apply]
    field_simp
  -- the index of the last subsequence point at or before `N`
  have hex : ∀ N : ℕ, ∃ m, N < B m := fun N => by
    obtain ⟨m, hm⟩ := (hBinf.eventually_gt_atTop (N : ℝ)).exists
    exact ⟨m, by exact_mod_cast hm⟩
  have hM0 : ∀ N, 0 < Nat.find (hex N) := fun N =>
    (Nat.find_pos (hex N)).mpr (by rw [hB0]; exact Nat.not_lt_zero N)
  obtain ⟨mN, hsucc⟩ : ∃ f : ℕ → ℕ, ∀ N, f N + 1 = Nat.find (hex N) :=
    ⟨fun N => Nat.find (hex N) - 1, fun N => Nat.sub_add_cancel (hM0 N)⟩
  have hlo : ∀ N, B (mN N) ≤ N := fun N =>
    not_lt.mp (Nat.find_min (hex N) (show mN N < Nat.find (hex N) by have := hsucc N; omega))
  have hhi : ∀ N, N < B (mN N + 1) := fun N => by
    have h := Nat.find_spec (hex N)
    rwa [← hsucc N] at h
  have hmN : Tendsto mN atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun K => ⟨B K, fun N hN => ?_⟩
    by_contra hlt
    have := hBmono (show mN N + 1 ≤ K by omega)
    have := hhi N
    omega
  have hBpos' : ∀ᶠ N in atTop, (0 : ℝ) < B (mN N) := (hBinf.comp hmN).eventually_gt_atTop 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlow.comp hmN) (hup.comp hmN) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : T (B (mN N)) ≤ T N := hT (hlo N)
    have h2 : (N : ℝ) ≤ B (mN N + 1) := by exact_mod_cast (hhi N).le
    simp only [Function.comp_apply]
    calc T (B (mN N)) / B (mN N + 1) ≤ T (B (mN N)) / N :=
          div_le_div_of_nonneg_left (hTnn _) hNpos h2
      _ ≤ T N / N := by gcongr
  · filter_upwards [hBpos'] with N hN
    have h1 : T N ≤ T (B (mN N + 1)) := hT (hhi N).le
    have h2 : (B (mN N) : ℝ) ≤ N := by exact_mod_cast hlo N
    have hNpos : (0 : ℝ) < N := hN.trans_le h2
    simp only [Function.comp_apply]
    calc T N / N ≤ T (B (mN N + 1)) / N := by gcongr
      _ ≤ T (B (mN N + 1)) / B (mN N) := div_le_div_of_nonneg_left (hTnn _) hN h2

/-- Paper 1, Proposition `prop:timer`, delay clause, **as an average over records** (parallel to
`delay_longrun` for `lem:delay`), for the process of `lem:delay`: with timer-closed batches, record
`j` waits `(⌊T_j/τ⌋ + 1)τ - T_j`, and a.s. the average delay of the first `N` records tends to
`τ/2` as `N → ∞`. -/
theorem timer_delay_longrun_records_exp (hlam : 0 < lam) (hτ : 0 < τ)
    (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (expMeasure lam) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, recordDelay X τ j ω) / N) atTop
      (𝓝 (τ / 2)) := by
  have : Fact (0 < lam) := ⟨hlam⟩
  obtain ⟨W, hW⟩ := exists_timerWindows_exp hlam hτ.le hmeas hind hX
  have hYm : Measurable (fun ω i => X i ω) := measurable_pi_iff.mpr hmeas
  have hY : HasLaw (fun ω i => X i ω) (expSeq lam) P :=
    hind.hasLaw_infinitePi (fun l => hX l) hYm.aemeasurable
  have hgood : ∀ᵐ y ∂(expSeq lam), (∀ i, 0 ≤ y i) ∧ ∀ t : ℝ, ∃ j, t ≤ psum y j := by
    filter_upwards [ae_nonneg_expSeq lam, ae_passage_exists_all] with y h1 h2
    exact ⟨h1, h2⟩
  rw [← hY.map_eq] at hgood
  filter_upwards [ae_of_ae_map hYm.aemeasurable hgood, ae_windowData_eq hlam hτ.le hmeas hind hX,
    W.timer_delay_longrun hlam hτ, W.slln_count hτ hlam, hW] with ω hω hwin hA hB hWω
  obtain ⟨hpos0, hpass0⟩ := hω
  have hpos : ∀ i, 0 ≤ X i ω := hpos0
  have hpass : ∀ t : ℝ, ∃ j, t ≤ psum (fun i => X i ω) j := hpass0
  set y : ℕ → ℝ := fun i => X i ω with hy
  set p : ℕ → ℕ := fun k => passage ((k : ℝ) * τ) y with hp
  have hp0 : p 0 = 0 := by
    show passage (((0 : ℕ) : ℝ) * τ) y = 0
    rw [Nat.cast_zero, zero_mul]
    exact passage_eq_of_mem ⟨fun j hj => absurd hj (Nat.not_lt_zero j), by simpa [y] using hpos 0⟩
  have hpmono : Monotone p := fun a b hab =>
    passage_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hτ.le) (hpass _)
  have hk : ∀ k, windowData X τ k ω = (p (k + 1) - p k,
      ∑ j ∈ Finset.Ico (p k) (p (k + 1)), (((k + 1 : ℕ) : ℝ) * τ - psum y j)) := fun k =>
    (hwin k).trans (winSeq_eq hτ.le hpos hpass k)
  have hcount : ∀ k, (windowCount X τ k ω : ℝ) = p (k + 1) - p k := fun k => by
    have := congrArg Prod.fst (hk k)
    simp only [windowData] at this
    rw [this, Nat.cast_sub (hpmono (Nat.le_succ k))]
  have hdelay : ∀ k, windowDelay X τ k ω =
      ∑ j ∈ Finset.Ico (p k) (p (k + 1)), recordDelay X τ j ω := fun k => by
    have := congrArg Prod.snd (hk k)
    simp only [windowData] at this
    rw [this]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hmem := (Set.ext_iff.mp (setOf_window_eq hpos hpass ((k : ℝ) * τ)
      (((k + 1 : ℕ) : ℝ) * τ)) j).mpr (Finset.mem_coe.mpr hj)
    obtain ⟨h1, h2⟩ := hmem
    push_cast at h2 ⊢
    rw [recordDelay_of_mem hτ h1 h2]
    rfl
  set T : ℕ → ℝ := fun N => ∑ j ∈ Finset.range N, recordDelay X τ j ω with hT
  have hsumB : ∀ m, ∑ k ∈ Finset.range m, (windowCount X τ k ω : ℝ) = p m := fun m => by
    rw [Finset.sum_congr rfl (fun k _ => hcount k), Finset.sum_range_sub (fun k => (p k : ℝ)), hp0]
    simp
  have hsumA : ∀ m, ∑ k ∈ Finset.range m, windowDelay X τ k ω = T (p m) := by
    intro m
    induction m with
    | zero => simp [hT, hp0]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, hdelay m, hT]
      exact Finset.sum_range_add_sum_Ico _ (hpmono (Nat.le_succ m))
  simp only [fun k => (hWω k).1, fun k => (hWω k).2, hsumA, hsumB] at hA hB
  have hTmono : Monotone T := fun a b hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
      (fun j _ _ => recordDelay_nonneg hτ ω j)
  exact tendsto_avg_of_tendsto_subseq (by positivity) hTmono (by simp) hpmono hp0 hA hB

end ExpArrivals

end LeanBatching
