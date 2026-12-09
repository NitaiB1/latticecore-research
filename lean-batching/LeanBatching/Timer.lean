/-
  Paper 1, Proposition `prop:timer` (timer-closed batches under Poisson arrivals).

  Model. Deriving the window structure of a Poisson process from exponential inter-arrival times
  (sums of exponentials are Gamma, the Erlang/Poisson identity, memorylessness across window
  boundaries, the order-statistics property) is not available in Mathlib at this revision. This
  file therefore works with `PoissonWindows P λ τ`, a representation equal in law to the
  Poisson process on a suitable probability space; `PoissonProcess.lean` proves `prop:timer`
  directly for i.i.d. exponential inter-arrivals (the model of `lem:delay`), deriving the window
  facts this file's proofs use. `PoissonWindows` describes a homogeneous Poisson process of rate `λ` on the
  disjoint windows `[kτ, (k+1)τ)`:
  the window data `(Z k, U k)` are mutually independent across `k`, and each has law
  `windowLaw λ τ = Poisson(λτ) ⊗ Unif[0,τ]^ℕ`, i.e. `Z k ~ Poisson(λτ)` (`hasLaw_Z`) and, given
  `Z k = z`, the arrival offsets `U k 0, …, U k (z-1)` are i.i.d. uniform on `[0, τ]`
  (`isUniform_U`, `iIndepFun_U`, `indepFun_Z_U`). This is the classical mixed-binomial
  representation; costs and waits are symmetric in the offsets, so their labelling is irrelevant.
  The model is satisfiable (`exists_poissonWindows`).

  "Long-run cost per record" and "mean delay" are read as almost-sure limits of the ratios
  `∑_{k<m} cost_k / ∑_{k<m} Z_k` and `∑_{k<m} wait_k / ∑_{k<m} Z_k` (renewal-reward, here via the
  strong law of large numbers applied to numerator and denominator, with `E Z = λτ > 0`).

  Results: `PoissonWindows.timer_cost_longrun` (general path cost `g`), `timer_cost_padded`,
  `timer_cost_complete`, `PoissonWindows.timer_delay_longrun`; auxiliary: the uniform mean, the
  Poisson mean, finite moments, `P(Z ≥ 1) = 1 - e^{-λτ}` and `E[∑_{j<Z}(τ - U_j)] = λτ·τ/2`.
-/
import Mathlib

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal ENNReal

namespace LeanBatching

/-- The uniform law on `[0, τ]` (Mathlib's `volume[|Icc 0 τ]`). -/
noncomputable def unifIcc (τ : ℝ) : Measure ℝ := ProbabilityTheory.cond volume (Icc 0 τ)

lemma isProbabilityMeasure_unifIcc {τ : ℝ} (hτ : 0 < τ) : IsProbabilityMeasure (unifIcc τ) :=
  cond_isProbabilityMeasure_of_finite (by simp [hτ]) (by simp)

lemma integrable_id_unifIcc {τ : ℝ} (hτ : 0 < τ) : Integrable (fun x => x) (unifIcc τ) := by
  unfold unifIcc ProbabilityTheory.cond
  refine Integrable.smul_measure ?_ (by simp [hτ])
  exact continuous_id.integrableOn_Icc

lemma integral_id_unifIcc {τ : ℝ} (hτ : 0 < τ) : ∫ x, x ∂(unifIcc τ) = τ / 2 := by
  have h := (pdf.IsUniform.cond (μ := (volume : Measure ℝ)) (s := Icc 0 τ)).integral_eq
  simp only [id] at h
  rw [unifIcc, h, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ.le,
    integral_id, Real.volume_Icc, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith)]
  have := hτ.ne'
  field_simp
  ring

/-- Mean of `Poisson(r)`. -/
lemma integral_natCast_poissonMeasure (r : ℝ≥0) : ∫ n, (n : ℝ) ∂(poissonMeasure r) = r := by
  rw [integral_poissonMeasure]
  have h1 := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  rw [mul_one] at h1
  have h2 : HasSum (fun n : ℕ => (exp (-r) * r ^ (n + 1) / ((n + 1).factorial)) • ((n + 1 : ℕ) : ℝ))
      (r : ℝ) := by
    convert h1 using 1
    funext n
    rw [Nat.factorial_succ, smul_eq_mul]
    push_cast
    field_simp
    ring
  have h3 := (hasSum_nat_add_iff (f := fun n : ℕ => (exp (-r) * r ^ n / (n.factorial)) • (n : ℝ))
    1).mp h2
  simpa using h3.tsum_eq

/-- A function of polynomial-or-geometric growth is integrable under `Poisson(r)`. -/
lemma integrable_poissonMeasure_of_le {r : ℝ≥0} {g : ℕ → ℝ} {C a : ℝ}
    (hg : ∀ n, |g n| ≤ C * a ^ n) : Integrable g (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (((Real.summable_pow_div_factorial (a * r)).mul_left (exp (-r) * C)))
  rw [Real.norm_eq_abs]
  calc exp (-r) * r ^ n / n.factorial * |g n| ≤ exp (-r) * r ^ n / n.factorial * (C * a ^ n) :=
        mul_le_mul_of_nonneg_left (hg n) (by positivity)
    _ = exp (-r) * C * ((a * r) ^ n / n.factorial) := by rw [mul_pow]; ring

lemma timer_natCast_sq_le_four_pow (n : ℕ) : (n : ℝ) ^ 2 ≤ 4 ^ n := by
  have h : n < 2 ^ n := Nat.lt_two_pow_self
  have h' : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast h.le
  calc (n : ℝ) ^ 2 ≤ (2 ^ n) ^ 2 := by gcongr
    _ = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma integrable_natCast_poissonMeasure (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) :=
  integrable_poissonMeasure_of_le (C := 1) (a := 4) (fun n => by
    rw [abs_of_nonneg (by positivity), one_mul]
    have := timer_natCast_sq_le_four_pow n
    rcases n with _ | n
    · simp
    · nlinarith [show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos n])

/-- `P(Z ≥ 1) = 1 - e^{-r}` for `Z ~ Poisson(r)`, in the form used for the signature cost. -/
lemma integral_ite_zero_poissonMeasure (r : ℝ≥0) (S : ℝ) :
    ∫ n, (if n = 0 then 0 else S) ∂(poissonMeasure r) = S * (1 - exp (-r)) := by
  have : (fun n : ℕ => if n = 0 then (0 : ℝ) else S) = ({0}ᶜ : Set ℕ).indicator (fun _ => S) := by
    funext n
    by_cases h : n = 0 <;> simp [h]
  rw [this, integral_indicator_const _ (measurableSet_singleton 0).compl, measureReal_compl
    (measurableSet_singleton 0), poissonMeasure_real_singleton, probReal_univ]
  simp [smul_eq_mul, mul_comm]


/-- Ratio of two averages: if `A m / m → a` and `B m / m → b ≠ 0` then `A m / B m → a / b`. -/
lemma tendsto_div_of_tendsto_avg {A B : ℕ → ℝ} {a b : ℝ} (hb : b ≠ 0)
    (hA : Tendsto (fun m : ℕ => A m / m) atTop (𝓝 a))
    (hB : Tendsto (fun m : ℕ => B m / m) atTop (𝓝 b)) :
    Tendsto (fun m => A m / B m) atTop (𝓝 (a / b)) := by
  refine (hA.div hB hb).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  exact div_div_div_cancel_right₀ this _ _

/-- Law of the data of one window `[kτ, (k+1)τ)` of a homogeneous Poisson process of rate `λ`:
the number of arrivals `Z ~ Poisson(λτ)` and, independently, an i.i.d. `Unif[0,τ]` sequence `U`;
the arrivals of the window are at offsets `U 0, …, U (Z - 1)`. -/
noncomputable def windowLaw (lam τ : ℝ) : Measure (ℕ × (ℕ → ℝ)) :=
  (poissonMeasure (lam * τ).toNNReal).prod (Measure.infinitePi fun _ : ℕ => unifIcc τ)

lemma isProbabilityMeasure_windowLaw {lam τ : ℝ} (hτ : 0 < τ) :
    IsProbabilityMeasure (windowLaw lam τ) := by
  have := isProbabilityMeasure_unifIcc hτ
  unfold windowLaw
  infer_instance

/-- Arrivals of a homogeneous Poisson process of rate `λ`, observed on the consecutive windows
`[kτ, (k+1)τ)`, `k = 0, 1, 2, …`, in a representation equal in law to the Poisson process on a
suitable probability space (for the exponential-arrival model itself see `PoissonProcess.lean`,
which derives what the timer proofs need): the window data
`(Z k, U k)` are mutually independent across windows, and each has law `windowLaw λ τ`, i.e.
`Z k ~ Poisson(λτ)` and, given `Z k = z`, the `z` arrival offsets `U k 0, …, U k (z-1)` are i.i.d.
uniform on `[0, τ]` (the extra coordinates `U k j`, `j ≥ Z k`, are unused auxiliary randomness). -/
structure PoissonWindows {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (lam τ : ℝ) where
  /-- number of arrivals in window `k` -/
  Z : ℕ → Ω → ℕ
  /-- arrival offsets in window `k` (only `j < Z k` are arrivals) -/
  U : ℕ → ℕ → Ω → ℝ
  measurable_Z : ∀ k, Measurable (Z k)
  measurable_U : ∀ k j, Measurable (U k j)
  indep : iIndepFun (fun k ω => (Z k ω, fun j => U k j ω)) P
  hasLaw : ∀ k, HasLaw (fun ω => (Z k ω, fun j => U k j ω)) (windowLaw lam τ) P

/-- Batch cost of a window with `z` records: `S` for the signature if `z ≥ 1` (an empty batch is not
signed) plus `h · g z` for the authentication paths. -/
def windowCost (S h : ℝ) (g : ℕ → ℝ) (z : ℕ) : ℝ := (if z = 0 then 0 else S) + h * g z

/-- Total waiting time of the records of a window, `∑_{j < z} (τ - u j)`. -/
def windowWait (τ : ℝ) (y : ℕ × (ℕ → ℝ)) : ℝ := ∑ j ∈ Finset.range y.1, (τ - y.2 j)

lemma measurable_windowWait (τ : ℝ) : Measurable (windowWait τ) :=
  measurable_from_prod_countable_right (fun z => by
    show Measurable fun u : ℕ → ℝ => ∑ j ∈ Finset.range z, (τ - u j)
    fun_prop)

section WindowIntegrals

variable {τ : ℝ}

lemma hasLaw_eval_infinitePi_unif (hτ : 0 < τ) (j : ℕ) :
    HasLaw (fun u : ℕ → ℝ => u j) (unifIcc τ) (Measure.infinitePi fun _ : ℕ => unifIcc τ) := by
  have := isProbabilityMeasure_unifIcc hτ
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => unifIcc τ) j).hasLaw

lemma integrable_eval_unif (hτ : 0 < τ) (j : ℕ) :
    Integrable (fun u : ℕ → ℝ => u j) (Measure.infinitePi fun _ : ℕ => unifIcc τ) :=
  (hasLaw_eval_infinitePi_unif hτ j).integrable (integrable_id_unifIcc hτ)

lemma integrable_windowWait_section (hτ : 0 < τ) (z : ℕ) :
    Integrable (fun u => windowWait τ (z, u)) (Measure.infinitePi fun _ : ℕ => unifIcc τ) := by
  have := isProbabilityMeasure_unifIcc hτ
  show Integrable (fun u : ℕ → ℝ => ∑ j ∈ Finset.range z, (τ - u j)) _
  exact integrable_finsetSum (f := fun j (u : ℕ → ℝ) => τ - u j) _
    (fun j _ => (integrable_const τ).sub (integrable_eval_unif hτ j))

lemma integral_windowWait_section (hτ : 0 < τ) (z : ℕ) :
    ∫ u, windowWait τ (z, u) ∂(Measure.infinitePi fun _ : ℕ => unifIcc τ) = z * (τ / 2) := by
  have := isProbabilityMeasure_unifIcc hτ
  show ∫ u : ℕ → ℝ, ∑ j ∈ Finset.range z, (τ - u j) ∂_ = _
  rw [integral_finsetSum (f := fun j (u : ℕ → ℝ) => τ - u j) _
    (fun j _ => (integrable_const τ).sub (integrable_eval_unif hτ j))]
  have hj : ∀ j, ∫ u : ℕ → ℝ, (τ - u j) ∂(Measure.infinitePi fun _ : ℕ => unifIcc τ) = τ / 2 := by
    intro j
    rw [integral_sub (integrable_const τ) (integrable_eval_unif hτ j), integral_const,
      (hasLaw_eval_infinitePi_unif hτ j).integral_eq, integral_id_unifIcc hτ]
    simp
    ring
  simp only [hj, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma integrable_windowWait (lam : ℝ) (hτ : 0 < τ) :
    Integrable (windowWait τ) (windowLaw lam τ) := by
  have := isProbabilityMeasure_unifIcc hτ
  set μU := Measure.infinitePi fun _ : ℕ => unifIcc τ
  set C := ∫ x, |τ - x| ∂(unifIcc τ)
  have habs : ∀ j, Integrable (fun u : ℕ → ℝ => |τ - u j|) μU :=
    fun j => ((integrable_const τ).sub (integrable_eval_unif hτ j)).abs
  have hC : ∀ j, ∫ u : ℕ → ℝ, |τ - u j| ∂μU = C := fun j =>
    (hasLaw_eval_infinitePi_unif hτ j).integral_comp (f := fun x => |τ - x|)
      (by fun_prop : Continuous fun x : ℝ => |τ - x|).aestronglyMeasurable
  rw [windowLaw, integrable_prod_iff (measurable_windowWait τ).aestronglyMeasurable]
  refine ⟨ae_of_all _ (fun z => integrable_windowWait_section hτ z), ?_⟩
  refine Integrable.mono' ((integrable_natCast_poissonMeasure _).mul_const C)
    Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ (fun z => ?_))
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  calc ∫ u, ‖windowWait τ (z, u)‖ ∂μU ≤ ∫ u, ∑ j ∈ Finset.range z, |τ - u j| ∂μU := by
        refine integral_mono (integrable_windowWait_section hτ z).norm
          (integrable_finsetSum (f := fun j (u : ℕ → ℝ) => |τ - u j|) _ (fun j _ => habs j))
          (fun u => ?_)
        simp only [windowWait, Real.norm_eq_abs]
        exact Finset.abs_sum_le_sum_abs _ _
    _ = z * C := by
        rw [integral_finsetSum (f := fun j (u : ℕ → ℝ) => |τ - u j|) _ (fun j _ => habs j)]
        simp only [hC, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Expected total waiting time of one window (Wald-type identity): `E[∑_{j<Z} (τ - U_j)] = λτ·τ/2`. -/
lemma integral_windowWait {lam : ℝ} (hlam : 0 ≤ lam) (hτ : 0 < τ) :
    ∫ y, windowWait τ y ∂(windowLaw lam τ) = lam * τ * (τ / 2) := by
  have := isProbabilityMeasure_unifIcc hτ
  rw [windowLaw, integral_prod _ (integrable_windowWait lam hτ)]
  simp only [integral_windowWait_section hτ]
  rw [integral_mul_const, integral_natCast_poissonMeasure,
    Real.coe_toNNReal _ (mul_nonneg hlam hτ.le)]

end WindowIntegrals

namespace PoissonWindows

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam τ : ℝ} (W : PoissonWindows P lam τ)

/-- The data `(Z k, U k)` of window `k`. -/
def window (k : ℕ) (ω : Ω) : ℕ × (ℕ → ℝ) := (W.Z k ω, fun j => W.U k j ω)

/-- Strong law of large numbers for a functional of the i.i.d. windows. -/
lemma slln_comp {f : ℕ × (ℕ → ℝ) → ℝ} (hf : Measurable f) (hint : Integrable f (windowLaw lam τ)) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ => (∑ k ∈ Finset.range m, f (W.window k ω)) / m) atTop
      (𝓝 (∫ y, f y ∂(windowLaw lam τ))) := by
  have h := strong_law_ae_real (fun k ω => f (W.window k ω)) ((W.hasLaw 0).integrable_comp hint)
    (fun k l hkl => (W.indep.indepFun hkl).comp hf hf)
    (fun k => ((W.hasLaw k).identDistrib (W.hasLaw 0)).comp hf)
  have e : ∫ ω, f (W.window 0 ω) ∂P = ∫ y, f y ∂(windowLaw lam τ) :=
    (W.hasLaw 0).integral_comp hf.aestronglyMeasurable
  rwa [e] at h

/-- Strong law for a functional of the window counts. -/
lemma slln_count (hτ : 0 < τ) {g : ℕ → ℝ} (hg : Integrable g (poissonMeasure (lam * τ).toNNReal)) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ => (∑ k ∈ Finset.range m, g (W.Z k ω)) / m) atTop
      (𝓝 (∫ z, g z ∂(poissonMeasure (lam * τ).toNNReal))) := by
  have := isProbabilityMeasure_unifIcc hτ
  have h := W.slln_comp (f := fun y => g y.1) (Measurable.of_discrete.comp measurable_fst)
    (hg.comp_fst _)
  rwa [windowLaw, integral_fun_fst, probReal_univ, one_smul] at h

lemma integrable_windowCost (r : ℝ≥0) (S h : ℝ) {g : ℕ → ℝ} (hg : Integrable g (poissonMeasure r)) :
    Integrable (windowCost S h g) (poissonMeasure r) := by
  refine Integrable.add ?_ (hg.const_mul h)
  exact integrable_poissonMeasure_of_le (C := |S|) (a := 1) (fun n => by
    by_cases hn : n = 0 <;> simp [hn])

lemma integral_windowCost (r : ℝ≥0) (S h : ℝ) {g : ℕ → ℝ} (hg : Integrable g (poissonMeasure r)) :
    ∫ z, windowCost S h g z ∂(poissonMeasure r) =
      S * (1 - exp (-r)) + h * ∫ z, g z ∂(poissonMeasure r) := by
  unfold windowCost
  rw [integral_add (integrable_poissonMeasure_of_le (C := |S|) (a := 1) (fun n => by
      by_cases hn : n = 0 <;> simp [hn])) (hg.const_mul h),
    integral_ite_zero_poissonMeasure, integral_const_mul]

/-- Paper 1, Proposition `prop:timer`, cost clause, for a general per-window path cost `g`
(`g z` = total authentication-path length, in hash units, of a batch of `z` records). The
long-run R2 cost per record is the a.s. limit of `(∑_{k<m} cost_k) / (∑_{k<m} Z_k)`, with
`cost_k = S·1{Z_k ≥ 1} + h·g(Z_k)`; it equals `(S(1 - e^{-λτ}) + h E[g Z]) / (λτ)`,
`Z ~ Poisson(λτ)`. Only integrability of `g(Z)` is assumed (`g 0 = 0` is not needed). -/
theorem timer_cost_longrun (hlam : 0 < lam) (hτ : 0 < τ) (S h : ℝ) {g : ℕ → ℝ}
    (hg : Integrable g (poissonMeasure (lam * τ).toNNReal)) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ => (∑ k ∈ Finset.range m, windowCost S h g (W.Z k ω)) /
        (∑ k ∈ Finset.range m, (W.Z k ω : ℝ))) atTop
      (𝓝 ((S * (1 - exp (-(lam * τ))) + h * ∫ z, g z ∂(poissonMeasure (lam * τ).toNNReal)) /
        (lam * τ))) := by
  have hr : (((lam * τ).toNNReal : ℝ≥0) : ℝ) = lam * τ := Real.coe_toNNReal _ (by positivity)
  filter_upwards [W.slln_count hτ (integrable_windowCost _ S h hg),
    W.slln_count hτ (integrable_natCast_poissonMeasure _)] with ω hA hB
  rw [integral_windowCost _ S h hg, hr] at hA
  rw [integral_natCast_poissonMeasure, hr] at hB
  exact tendsto_div_of_tendsto_avg (by positivity) hA hB

/-- Paper 1, Proposition `prop:timer`, delay clause: the long-run mean delay per record, i.e. the
a.s. limit of `(∑_{k<m} ∑_{j<Z_k} (τ - U_{k,j})) / (∑_{k<m} Z_k)`, is `τ/2`. (A record arriving at
offset `U` in its window waits `τ - U` for the timer to close the batch.) -/
theorem timer_delay_longrun (hlam : 0 < lam) (hτ : 0 < τ) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ =>
        (∑ k ∈ Finset.range m, ∑ j ∈ Finset.range (W.Z k ω), (τ - W.U k j ω)) /
        (∑ k ∈ Finset.range m, (W.Z k ω : ℝ))) atTop (𝓝 (τ / 2)) := by
  have hr : (((lam * τ).toNNReal : ℝ≥0) : ℝ) = lam * τ := Real.coe_toNNReal _ (by positivity)
  filter_upwards [W.slln_comp (measurable_windowWait τ) (integrable_windowWait lam hτ),
    W.slln_count hτ (integrable_natCast_poissonMeasure _)] with ω hA hB
  rw [integral_windowWait hlam.le hτ] at hA
  rw [integral_natCast_poissonMeasure, hr] at hB
  have := tendsto_div_of_tendsto_avg (by positivity) hA hB
  rwa [show lam * τ * (τ / 2) / (lam * τ) = τ / 2 by field_simp] at this

/-! ### The model says what its docstring says -/

lemma hasLaw_Z (hτ : 0 < τ) (k : ℕ) : HasLaw (W.Z k) (poissonMeasure (lam * τ).toNNReal) P := by
  have := isProbabilityMeasure_unifIcc hτ
  have hfst : HasLaw (Prod.fst : ℕ × (ℕ → ℝ) → ℕ) (poissonMeasure (lam * τ).toNNReal)
      (windowLaw lam τ) := ⟨measurable_fst.aemeasurable, by simp [windowLaw]⟩
  exact hfst.comp (W.hasLaw k)

lemma hasLaw_offsets (hτ : 0 < τ) (k : ℕ) :
    HasLaw (fun ω j => W.U k j ω) (Measure.infinitePi fun _ : ℕ => unifIcc τ) P := by
  have := isProbabilityMeasure_unifIcc hτ
  have hsnd : HasLaw (Prod.snd : ℕ × (ℕ → ℝ) → ℕ → ℝ) (Measure.infinitePi fun _ : ℕ => unifIcc τ)
      (windowLaw lam τ) := ⟨measurable_snd.aemeasurable, by simp [windowLaw]⟩
  exact hsnd.comp (W.hasLaw k)

/-- Each arrival offset is uniform on `[0, τ]`. -/
lemma isUniform_U (hτ : 0 < τ) (k j : ℕ) : pdf.IsUniform (W.U k j) (Icc 0 τ) P :=
  (hasLaw_eval_infinitePi_unif hτ j).comp (W.hasLaw_offsets hτ k)

/-- The offsets of a window are mutually independent. -/
lemma iIndepFun_U (hτ : 0 < τ) (k : ℕ) : iIndepFun (fun j => W.U k j) P := by
  have := isProbabilityMeasure_unifIcc hτ
  have := (W.hasLaw_offsets hτ k).isProbabilityMeasure
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (W.measurable_U k), (W.hasLaw_offsets hτ k).map_eq]
  congr 1
  funext j
  exact ((W.isUniform_U hτ k j).map_eq).symm

/-- The count of a window is independent of its offsets. -/
lemma indepFun_Z_U (hτ : 0 < τ) (k : ℕ) : IndepFun (W.Z k) (fun ω j => W.U k j ω) P := by
  have := isProbabilityMeasure_unifIcc hτ
  have := (W.hasLaw_Z hτ k).isProbabilityMeasure
  rw [indepFun_iff_map_prod_eq_prod_map_map (W.measurable_Z k).aemeasurable
    (W.hasLaw_offsets hτ k).aemeasurable, (W.hasLaw k).map_eq, (W.hasLaw_Z hτ k).map_eq,
    (W.hasLaw_offsets hτ k).map_eq]
  rfl

end PoissonWindows

/-- Non-vacuity of the model of `prop:timer`: for every `λ` and every `τ > 0` a probability space
carrying `PoissonWindows` exists. No sign condition on `λ` is needed: `windowLaw` uses
`(λτ).toNNReal`, so a negative `λ` becomes rate `0`. -/
theorem exists_poissonWindows {lam τ : ℝ} (hτ : 0 < τ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧ Nonempty (PoissonWindows P lam τ) := by
  have := isProbabilityMeasure_windowLaw (lam := lam) hτ
  obtain ⟨Ω, mΩ, P, Y, hm, hl, hi, hp⟩ := exists_iid ℕ (windowLaw lam τ)
  exact ⟨Ω, mΩ, P, hp, ⟨{
    Z := fun k ω => (Y k ω).1
    U := fun k j ω => (Y k ω).2 j
    measurable_Z := fun k => measurable_fst.comp (hm k)
    measurable_U := fun k j => (measurable_pi_apply j).comp (measurable_snd.comp (hm k))
    indep := hi
    hasLaw := hl }⟩⟩

/-! ### Instantiations: padded and complete unpadded trees -/

/-- Total authentication-path length of a padded tree on `z` leaves, `z ⌈log₂ z⌉`. -/
noncomputable def pathPadded (z : ℕ) : ℝ := z * (Nat.clog 2 z : ℝ)

/-- Total authentication-path length of the complete (unpadded) tree on `z ≥ 1` leaves,
`(⌈log₂ z⌉ + 1) z - 2^⌈log₂ z⌉` (Theorem `thm:unpadded`(a)); an empty window has none. -/
noncomputable def pathComplete (z : ℕ) : ℝ :=
  if z = 0 then 0 else ((Nat.clog 2 z : ℝ) + 1) * z - 2 ^ Nat.clog 2 z

lemma timer_clog_le_self (z : ℕ) : Nat.clog 2 z ≤ z := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

lemma integrable_pathPadded (r : ℝ≥0) : Integrable pathPadded (poissonMeasure r) := by
  refine integrable_poissonMeasure_of_le (C := 1) (a := 4) (fun z => ?_)
  have h1 : (Nat.clog 2 z : ℝ) ≤ z := by exact_mod_cast timer_clog_le_self z
  have h2 := timer_natCast_sq_le_four_pow z
  rw [pathPadded, abs_of_nonneg (by positivity), one_mul]
  nlinarith [(Nat.cast_nonneg z : (0 : ℝ) ≤ z)]

lemma integrable_pathComplete (r : ℝ≥0) : Integrable pathComplete (poissonMeasure r) := by
  refine integrable_poissonMeasure_of_le (C := 4) (a := 4) (fun z => ?_)
  have h1 : (Nat.clog 2 z : ℝ) ≤ z := by exact_mod_cast timer_clog_le_self z
  have h2 := timer_natCast_sq_le_four_pow z
  have h3 : (2 : ℝ) ^ Nat.clog 2 z ≤ 4 ^ z := by
    calc (2 : ℝ) ^ Nat.clog 2 z ≤ 2 ^ z := pow_le_pow_right₀ (by norm_num) (timer_clog_le_self z)
      _ ≤ 4 ^ z := pow_le_pow_left₀ (by norm_num) (by norm_num) z
  have h4 : (z : ℝ) ≤ 4 ^ z := by
    have : (z : ℝ) ≤ 2 ^ z := by exact_mod_cast Nat.lt_two_pow_self.le
    exact this.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) z)
  have h0 : (0 : ℝ) ≤ Nat.clog 2 z := Nat.cast_nonneg _
  have hz : (0 : ℝ) ≤ z := Nat.cast_nonneg _
  have h5 : ((Nat.clog 2 z : ℝ) + 1) * z ≤ (z + 1) * z := by nlinarith
  have h6 : (0 : ℝ) ≤ 2 ^ Nat.clog 2 z := by positivity
  have h7 : (0 : ℝ) ≤ ((Nat.clog 2 z : ℝ) + 1) * z := by positivity
  unfold pathComplete
  split_ifs
  · simp
  · rw [abs_le]; constructor <;> nlinarith

/-- Paper 1, Proposition `prop:timer`, padded trees:
`c_τ = (S(1 - e^{-λτ}) + h E[Z ⌈log₂ Z⌉]) / (λτ)`, `Z ~ Poisson(λτ)`, as the a.s. long-run cost
per record. -/
theorem timer_cost_padded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam τ : ℝ}
    (W : PoissonWindows P lam τ) (hlam : 0 < lam) (hτ : 0 < τ) (S h : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ => (∑ k ∈ Finset.range m, windowCost S h pathPadded (W.Z k ω)) /
        (∑ k ∈ Finset.range m, (W.Z k ω : ℝ))) atTop
      (𝓝 ((S * (1 - exp (-(lam * τ))) +
        h * ∫ z, (z : ℝ) * Nat.clog 2 z ∂(poissonMeasure (lam * τ).toNNReal)) / (lam * τ))) :=
  W.timer_cost_longrun hlam hτ S h (integrable_pathPadded _)

/-- Paper 1, Proposition `prop:timer`, complete unpadded trees: `Z ⌈log₂ Z⌉` is replaced by
`(⌈log₂ Z⌉ + 1) Z - 2^⌈log₂ Z⌉` (read as `0` when `Z = 0`). -/
theorem timer_cost_complete {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam τ : ℝ}
    (W : PoissonWindows P lam τ) (hlam : 0 < lam) (hτ : 0 < τ) (S h : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ => (∑ k ∈ Finset.range m, windowCost S h pathComplete (W.Z k ω)) /
        (∑ k ∈ Finset.range m, (W.Z k ω : ℝ))) atTop
      (𝓝 ((S * (1 - exp (-(lam * τ))) +
        h * ∫ z, pathComplete z ∂(poissonMeasure (lam * τ).toNNReal)) / (lam * τ))) :=
  W.timer_cost_longrun hlam hτ S h (integrable_pathComplete _)

end LeanBatching
