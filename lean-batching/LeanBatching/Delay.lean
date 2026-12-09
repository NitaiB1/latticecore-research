/-
  Paper 1, Lemma `lem:delay` (batching delay under Poisson arrivals, count-closed batches).

  Model (primitive, faithful to "transactions arrive as a Poisson process of rate λ"):
  `X : ℕ → Ω → ℝ` are i.i.d. `Exp(λ)` inter-arrival times on a probability space `(Ω, P)`
  (`iIndepFun X P` and `HasLaw (X i) (expMeasure λ) P`); arrival `j` happens at time
  `X 0 + ⋯ + X j`. Batches are the consecutive blocks `{b n, …, b n + n - 1}` of arrivals; a batch is
  closed (and signed, processing time ignored) when its `n`-th transaction arrives, so transaction
  `j` waits `W j = ∑_{l ∈ (j, closeIdx n j]} X l` (`countDelay n X j`).

  Results:
  * `integral_id_expMeasure`: the mean of `Exp(r)` is `1/r` (not in Mathlib at this revision).
  * `delay_mean_per_batch`: per batch, `(1/n) ∑_{i<n} E[W (b n + i)] = (n-1)/(2λ)`.
  * `delay_longrun_batches`: a.s., the average delay over the first `m n` transactions tends to
    `(n-1)/(2λ)` as `m → ∞` (the renewal-reward step, via the strong law of large numbers on the
    i.i.d. per-batch total delays).
  * `delay_longrun`: the same over the first `N` transactions, `N → ∞` (sandwich between batch
    boundaries, using `X ≥ 0` a.s.).
  * `exists_iid_exp`: the model is non-vacuous (an i.i.d. `Exp(λ)` sequence exists).
-/
import Mathlib

open MeasureTheory ProbabilityTheory Real Set Filter Topology

namespace LeanBatching

lemma integral_id_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫ x, x ∂(expMeasure r) = 1 / r := by
  have hm : Measurable (gammaPDF 1 r) := (measurable_gammaPDFReal 1 r).ennreal_ofReal
  rw [expMeasure, gammaMeasure, integral_withDensity_eq_integral_toReal_smul
    hm (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have h1 : (fun x : ℝ => (gammaPDF 1 r x).toReal • x) =
      (Ioi (0 : ℝ)).indicator (fun x => r * (x ^ ((2 : ℝ) - 1) * exp (-(r * x)))) := by
    funext x
    by_cases hx : 0 < x
    · rw [indicator_of_mem (mem_Ioi.mpr hx), gammaPDF, gammaPDFReal]
      simp only [hx.le, ite_true]
      rw [ENNReal.toReal_ofReal (by positivity)]
      simp only [Gamma_one, rpow_one, div_one, sub_self, rpow_zero, mul_one, smul_eq_mul]
      norm_num
      ring
    · rw [indicator_of_notMem (by simpa using hx)]
      rcases (not_lt.mp hx).lt_or_eq with h | h
      · simp [gammaPDF, gammaPDFReal, not_le.mpr h]
      · simp [h]
  rw [h1, integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hr]
  have : Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Gamma_add_one one_ne_zero, Gamma_one]; norm_num
  rw [this, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  field_simp

lemma integrable_id_expMeasure {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => x) (expMeasure r) :=
  Integrable.of_integral_ne_zero (by rw [integral_id_expMeasure hr]; positivity)

section Delay

variable {Ω : Type*}

/-- Index of the arrival that closes the batch of transaction `j` (batches are the consecutive
blocks `{b n, …, b n + n - 1}` of arrival indices). -/
def closeIdx (n j : ℕ) : ℕ := j / n * n + (n - 1)

/-- Delay of transaction `j`: the time from its arrival to the arrival that closes its batch,
`W j = ∑_{l ∈ (j, closeIdx n j]} X l`, where `X l` is the inter-arrival time before arrival `l`. -/
def countDelay (n : ℕ) (X : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  ∑ l ∈ Finset.Ioc j (closeIdx n j), X l ω

lemma closeIdx_block {n : ℕ} (hn : 0 < n) (b i : ℕ) (hi : i < n) :
    closeIdx n (b * n + i) = b * n + (n - 1) := by
  unfold closeIdx
  congr 2
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hi, zero_add]

/-- The delay of the `i`-th transaction of batch `b` depends only on the block shifted to `0`. -/
lemma delay_block {n : ℕ} (hn : 0 < n) (X : ℕ → Ω → ℝ) (b i : ℕ) (hi : i < n) (ω : Ω) :
    countDelay n X (b * n + i) ω = ∑ l ∈ Finset.Ioc i (n - 1), X (b * n + l) ω := by
  unfold countDelay
  rw [closeIdx_block hn b i hi, ← Finset.map_add_left_Ioc, Finset.sum_map]
  rfl

lemma delay_card_Ioc_block {n i : ℕ} (hi : i < n) :
    (((Finset.Ioc i (n - 1)).card : ℕ) : ℝ) = (n : ℝ) - 1 - i := by
  rw [Nat.card_Ioc, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  simp

lemma delay_sum_range_sub_one_sub (n : ℕ) :
    ∑ i ∈ Finset.range n, ((n : ℝ) - 1 - i) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_succ, CharP.cast_eq_zero, sub_zero]
    have : ∑ i ∈ Finset.range k, ((k : ℝ) + 1 - 1 - ((i : ℝ) + 1)) =
        ∑ i ∈ Finset.range k, ((k : ℝ) - 1 - i) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [this, ih]
    ring

variable [MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ} {X : ℕ → Ω → ℝ}

lemma integral_delay_block (hlam : 0 < lam) {n : ℕ} (hn : 0 < n)
    (hX : ∀ i, HasLaw (X i) (expMeasure lam) P) (b i : ℕ) (hi : i < n) :
    ∫ ω, countDelay n X (b * n + i) ω ∂P = ((n : ℝ) - 1 - i) / lam := by
  have hint : ∀ l, Integrable (X l) P := fun l =>
    (hX l).integrable_comp (f := fun x => x) (integrable_id_expMeasure hlam)
  have hmean : ∀ l, ∫ ω, X l ω ∂P = 1 / lam := fun l => by
    rw [(hX l).integral_eq, integral_id_expMeasure hlam]
  simp_rw [delay_block hn X b i hi]
  rw [integral_finsetSum _ (fun l _ => hint _)]
  simp_rw [hmean]
  rw [Finset.sum_const, nsmul_eq_mul, delay_card_Ioc_block hi]
  ring

/-- Expected total delay of one batch: `n (n - 1) / (2 λ)`. -/
lemma sum_integral_delay_block (hlam : 0 < lam) {n : ℕ} (hn : 0 < n)
    (hX : ∀ i, HasLaw (X i) (expMeasure lam) P) (b : ℕ) :
    ∑ i ∈ Finset.range n, ∫ ω, countDelay n X (b * n + i) ω ∂P = n * (n - 1) / (2 * lam) := by
  rw [Finset.sum_congr rfl (fun i hi => integral_delay_block hlam hn hX b i
    (Finset.mem_range.mp hi)), ← Finset.sum_div, delay_sum_range_sub_one_sub]
  field_simp

/-- Paper 1, Lemma `lem:delay`, per-batch clause: under i.i.d. `Exp(λ)` inter-arrival times, the
mean delay per transaction of a count-closed batch of size `n` is `(n - 1)/(2λ)`. (Only the marginal
laws are used, not independence.) -/
theorem delay_mean_per_batch (hlam : 0 < lam) {n : ℕ} (hn : 0 < n)
    (hX : ∀ i, HasLaw (X i) (expMeasure lam) P) (b : ℕ) :
    (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, countDelay n X (b * n + i) ω ∂P =
      ((n : ℝ) - 1) / (2 * lam) := by
  rw [sum_integral_delay_block hlam hn hX b]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- Total delay of the `n` transactions of batch `b`. -/
def batchDelay (n : ℕ) (X : ℕ → Ω → ℝ) (b : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, countDelay n X (b * n + i) ω

/-- Total delay of a batch as a functional of its inter-arrival times, shifted to start at `0`. -/
def blockDelay (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ l ∈ Finset.Ioc i (n - 1), x l

omit [MeasurableSpace Ω] in
lemma batchDelay_eq {n : ℕ} (hn : 0 < n) (X : ℕ → Ω → ℝ) (b : ℕ) (ω : Ω) :
    batchDelay n X b ω = blockDelay n (fun l => X (b * n + l) ω) :=
  Finset.sum_congr rfl (fun i hi => delay_block hn X b i (Finset.mem_range.mp hi) ω)

lemma blockDelay_congr {n : ℕ} {x y : ℕ → ℝ} (h : ∀ l < n, x l = y l) :
    blockDelay n x = blockDelay n y := by
  unfold blockDelay
  refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun l hl => h l ?_))
  have h1 := (Finset.mem_Ioc.mp hl).2
  have h2 := Finset.mem_range.mp hi
  omega

lemma measurable_blockDelay (n : ℕ) : Measurable (blockDelay n) := by
  unfold blockDelay
  fun_prop

omit [MeasurableSpace Ω] in
lemma sum_delay_eq_sum_batchDelay (n : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) (m : ℕ) :
    ∑ j ∈ Finset.range (m * n), countDelay n X j ω = ∑ b ∈ Finset.range m, batchDelay n X b ω := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    rfl

lemma identDistrib_shift (hlam : 0 < lam) (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (expMeasure lam) P) (c d : ℕ) :
    IdentDistrib (fun ω l => X (c + l) ω) (fun ω l => X (d + l) ω) P P := by
  have := isProbabilityMeasure_expMeasure hlam
  have key : ∀ c : ℕ, HasLaw (fun ω l => X (c + l) ω)
      (Measure.infinitePi (fun _ : ℕ => expMeasure lam)) P := fun c =>
    (hind.precomp (g := fun l : ℕ => c + l) (fun a b h => by simpa using h)).hasLaw_infinitePi
      (fun l => hX (c + l)) (measurable_pi_iff.mpr (fun l => hmeas _)).aemeasurable
  exact (key c).identDistrib (key d)

lemma identDistrib_batchDelay (hlam : 0 < lam) {n : ℕ} (hn : 0 < n)
    (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (expMeasure lam) P) (b : ℕ) :
    IdentDistrib (batchDelay n X b) (batchDelay n X 0) P P := by
  have e : ∀ c, batchDelay n X c = blockDelay n ∘ (fun ω l => X (c * n + l) ω) :=
    fun c => funext (batchDelay_eq hn X c)
  rw [e b, e 0]
  exact (identDistrib_shift hlam hmeas hind hX _ _).comp (measurable_blockDelay n)

/-- The inter-arrival times of batch `b`, as a finitely supported sequence built from the tuple
`(X i)_{i ∈ [b n, b n + n)}`. -/
def blockRestrict (n b : ℕ) (v : (Finset.Ico (b * n) (b * n + n)) → ℝ) : ℕ → ℝ :=
  fun l => if h : b * n + l ∈ Finset.Ico (b * n) (b * n + n) then v ⟨b * n + l, h⟩ else 0

lemma measurable_blockRestrict (n b : ℕ) : Measurable (blockRestrict n b) := by
  refine measurable_pi_iff.mpr (fun l => ?_)
  unfold blockRestrict
  by_cases h : b * n + l ∈ Finset.Ico (b * n) (b * n + n)
  · simp only [h, dite_true]; exact measurable_pi_apply _
  · simp only [h, dite_false]; exact measurable_const

omit [MeasurableSpace Ω] in
lemma batchDelay_eq_restrict {n : ℕ} (hn : 0 < n) (X : ℕ → Ω → ℝ) (b : ℕ) :
    batchDelay n X b =
      (blockDelay n ∘ blockRestrict n b) ∘ (fun ω (i : Finset.Ico (b * n) (b * n + n)) => X i ω) := by
  funext ω
  rw [batchDelay_eq hn]
  refine blockDelay_congr (fun l hl => ?_)
  have h : b * n + l ∈ Finset.Ico (b * n) (b * n + n) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  simp [blockRestrict, h]

lemma indepFun_batchDelay {n : ℕ} (hn : 0 < n) (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) {b c : ℕ} (hbc : b ≠ c) :
    IndepFun (batchDelay n X b) (batchDelay n X c) P := by
  have hdisj : Disjoint (Finset.Ico (b * n) (b * n + n)) (Finset.Ico (c * n) (c * n + n)) := by
    rw [Finset.disjoint_left]
    intro a ha hc
    rw [Finset.mem_Ico] at ha hc
    rcases lt_or_gt_of_ne hbc with h | h
    · have : (b + 1) * n ≤ c * n := Nat.mul_le_mul_right n h
      rw [Nat.succ_mul] at this
      omega
    · have : (c + 1) * n ≤ b * n := Nat.mul_le_mul_right n h
      rw [Nat.succ_mul] at this
      omega
  rw [batchDelay_eq_restrict hn X b, batchDelay_eq_restrict hn X c]
  exact (hind.indepFun_finset _ _ hdisj hmeas).comp
    ((measurable_blockDelay n).comp (measurable_blockRestrict n b))
    ((measurable_blockDelay n).comp (measurable_blockRestrict n c))

lemma integrable_delay (hlam : 0 < lam) (hX : ∀ i, HasLaw (X i) (expMeasure lam) P) (n j : ℕ) :
    Integrable (countDelay n X j) P := by
  unfold countDelay
  exact integrable_finsetSum _ (fun l _ =>
    (hX l).integrable_comp (f := fun x => x) (integrable_id_expMeasure hlam))

/-- Paper 1, Lemma `lem:delay`, long-run clause (renewal-reward): with i.i.d. `Exp(λ)`
inter-arrival times and count-closed batches of size `n`, the average delay over the first `m n`
transactions converges almost surely to `(n - 1)/(2λ)` as `m → ∞`. -/
theorem delay_longrun_batches (hlam : 0 < lam) {n : ℕ} (hn : 0 < n)
    (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (expMeasure lam) P) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ => (∑ j ∈ Finset.range (m * n), countDelay n X j ω) / ((m * n : ℕ) : ℝ))
      atTop (𝓝 (((n : ℝ) - 1) / (2 * lam))) := by
  have hint0 : Integrable (batchDelay n X 0) P :=
    integrable_finsetSum _ (fun i _ => integrable_delay hlam hX n _)
  have hslln := strong_law_ae_real (batchDelay n X) hint0
    (fun b c hbc => indepFun_batchDelay hn hmeas hind hbc)
    (fun b => identDistrib_batchDelay hlam hn hmeas hind hX b)
  have hmean : ∫ ω, batchDelay n X 0 ω ∂P = n * (n - 1) / (2 * lam) := by
    unfold batchDelay
    rw [integral_finsetSum _ (fun i _ => integrable_delay hlam hX n _)]
    exact sum_integral_delay_block hlam hn hX 0
  filter_upwards [hslln] with ω hω
  rw [hmean] at hω
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  convert hω.div_const (n : ℝ) using 1
  · funext m
    rw [sum_delay_eq_sum_batchDelay, Nat.cast_mul, div_div]
  · field_simp

/-- Non-vacuity of the model of `lem:delay`: an i.i.d. `Exp(λ)` sequence exists. -/
theorem exists_iid_exp (hlam : 0 < lam) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (X i)) ∧ iIndepFun X P ∧
        ∀ i, HasLaw (X i) (expMeasure lam) P := by
  have := isProbabilityMeasure_expMeasure hlam
  obtain ⟨Ω, mΩ, P, X, hm, hl, hi, hp⟩ := exists_iid ℕ (expMeasure lam)
  exact ⟨Ω, mΩ, P, X, hp, hm, hi, hl⟩

/-! ### Long-run average over all `N` transactions -/

lemma expMeasure_Iio_zero (r : ℝ) : expMeasure r (Iio 0) = 0 := by
  rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
  rw [setLIntegral_congr_fun measurableSet_Iio (fun x hx => gammaPDF_of_neg (mem_Iio.mp hx))]
  simp

lemma ae_nonneg_of_hasLaw (hX : ∀ i, HasLaw (X i) (expMeasure lam) P) :
    ∀ᵐ ω ∂P, ∀ l, 0 ≤ X l ω := by
  rw [ae_all_iff]
  intro l
  rw [ae_iff]
  have hset : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by ext x; simp
  have h := (hX l).measure_eq (p := fun x : ℝ => ¬ 0 ≤ x) (by rw [hset]; exact measurableSet_Iio)
  rw [h, hset]
  exact expMeasure_Iio_zero lam

omit [MeasurableSpace Ω] in
lemma countDelay_nonneg {n : ℕ} {ω : Ω} (hpos : ∀ l, 0 ≤ X l ω) (j : ℕ) :
    0 ≤ countDelay n X j ω :=
  Finset.sum_nonneg (fun l _ => hpos l)

omit [MeasurableSpace Ω] in
lemma batchDelay_nonneg {n : ℕ} {ω : Ω} (hpos : ∀ l, 0 ≤ X l ω) (b : ℕ) :
    0 ≤ batchDelay n X b ω :=
  Finset.sum_nonneg (fun _ _ => countDelay_nonneg hpos _)

omit [MeasurableSpace Ω] in
/-- Sandwich: the total delay of the first `m n + q` transactions (`q ≤ n`) lies between the totals
of the first `m` and of the first `m + 1` batches. -/
lemma sum_delay_sandwich {n : ℕ} {ω : Ω} (hpos : ∀ l, 0 ≤ X l ω) (m q : ℕ) (hq : q ≤ n) :
    ∑ b ∈ Finset.range m, batchDelay n X b ω ≤ ∑ j ∈ Finset.range (m * n + q), countDelay n X j ω ∧
    ∑ j ∈ Finset.range (m * n + q), countDelay n X j ω ≤
      ∑ b ∈ Finset.range (m + 1), batchDelay n X b ω := by
  rw [Finset.sum_range_add, sum_delay_eq_sum_batchDelay, Finset.sum_range_succ]
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => countDelay_nonneg hpos _)), ?_⟩
  have h2 : ∑ i ∈ Finset.range q, countDelay n X (m * n + i) ω ≤
      ∑ i ∈ Finset.range n, countDelay n X (m * n + i) ω :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq)
      (fun i _ _ => countDelay_nonneg hpos _)
  exact add_le_add le_rfl h2

/-- Squeeze step: if `S m / m → μ` for a nonnegative, monotone-sandwiched sequence, then the
average over all `N` converges to `μ / n`. -/
lemma tendsto_avg_of_batches {n : ℕ} (hn : 0 < n) {T : ℕ → ℝ} {S : ℕ → ℝ} {μ : ℝ}
    (hS0 : ∀ m, 0 ≤ S m) (hT : ∀ m q, q ≤ n → S m ≤ T (m * n + q) ∧ T (m * n + q) ≤ S (m + 1))
    (hS : Tendsto (fun m : ℕ => S m / m) atTop (𝓝 μ)) :
    Tendsto (fun N : ℕ => T N / N) atTop (𝓝 (μ / n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- lower and upper envelopes as functions of the batch index `m`
  have hL : Tendsto (fun m : ℕ => S m / ((m + 1) * n)) atTop (𝓝 (μ / n)) := by
    have h := (hS.mul (tendsto_natCast_div_add_atTop (1 : ℝ))).div_const (n : ℝ)
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    field_simp
  have hU : Tendsto (fun m : ℕ => S (m + 1) / (m * n)) atTop (𝓝 (μ / n)) := by
    have h1 : Tendsto (fun m : ℕ => S (m + 1) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 μ) :=
      hS.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun m : ℕ => 1 + 1 / (m : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    have h := (h1.mul h2).div_const (n : ℝ)
    rw [add_zero, mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    push_cast
    field_simp
  have hdiv : Tendsto (fun N : ℕ => N / n) atTop atTop := Nat.tendsto_div_const_atTop hn.ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hL.comp hdiv) (hU.comp hdiv) ?_ ?_
  · filter_upwards [eventually_ge_atTop n] with N hN
    set m := N / n
    have hNe : m * n + N % n = N := Nat.div_add_mod' N n
    have hq : N % n ≤ n := (Nat.mod_lt N hn).le
    have hb := (hT m (N % n) hq).1
    rw [hNe] at hb
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hNle : (N : ℝ) ≤ (m + 1) * n := by
      have : N ≤ (m + 1) * n := by rw [Nat.succ_mul]; have := Nat.mod_lt N hn; omega
      exact_mod_cast this
    simp only [Function.comp]
    calc S m / ((m + 1) * n) ≤ S m / N := div_le_div_of_nonneg_left (hS0 m) hNpos hNle
      _ ≤ T N / N := by gcongr
  · filter_upwards [eventually_ge_atTop n] with N hN
    set m := N / n
    have hNe : m * n + N % n = N := Nat.div_add_mod' N n
    have hq : N % n ≤ n := (Nat.mod_lt N hn).le
    have hb := (hT m (N % n) hq).2
    rw [hNe] at hb
    have hm1 : 1 ≤ m := (Nat.one_le_div_iff hn).mpr hN
    have hmpos : (0 : ℝ) < m * n := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      positivity
    have hNge : (m : ℝ) * n ≤ N := by
      have : m * n ≤ N := Nat.div_mul_le_self N n
      exact_mod_cast this
    simp only [Function.comp]
    calc T N / N ≤ S (m + 1) / N := by gcongr
      _ ≤ S (m + 1) / (m * n) := div_le_div_of_nonneg_left (hS0 _) hmpos hNge

/-- Paper 1, Lemma `lem:delay`, long-run clause, over all transactions: a.s. the average delay of
the first `N` transactions tends to `(n - 1)/(2λ)` as `N → ∞` (transactions of the last, still open
batch are counted with the delay they will incur). Strengthens `delay_longrun_batches`. -/
theorem delay_longrun (hlam : 0 < lam) {n : ℕ} (hn : 0 < n)
    (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (expMeasure lam) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, countDelay n X j ω) / N)
      atTop (𝓝 (((n : ℝ) - 1) / (2 * lam))) := by
  have hint0 : Integrable (batchDelay n X 0) P :=
    integrable_finsetSum _ (fun i _ => integrable_delay hlam hX n _)
  have hslln := strong_law_ae_real (batchDelay n X) hint0
    (fun b c hbc => indepFun_batchDelay hn hmeas hind hbc)
    (fun b => identDistrib_batchDelay hlam hn hmeas hind hX b)
  have hmean : ∫ ω, batchDelay n X 0 ω ∂P = n * (n - 1) / (2 * lam) := by
    unfold batchDelay
    rw [integral_finsetSum _ (fun i _ => integrable_delay hlam hX n _)]
    exact sum_integral_delay_block hlam hn hX 0
  filter_upwards [hslln, ae_nonneg_of_hasLaw hX] with ω hω hpos
  rw [hmean] at hω
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := tendsto_avg_of_batches hn (T := fun N => ∑ j ∈ Finset.range N, countDelay n X j ω)
    (fun m => Finset.sum_nonneg (fun b _ => batchDelay_nonneg hpos b))
    (fun m q hq => sum_delay_sandwich hpos m q hq) hω
  convert h using 2
  field_simp

end Delay

end LeanBatching
