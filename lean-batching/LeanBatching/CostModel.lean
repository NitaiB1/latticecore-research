/-
  Paper 1, Section 3 ("A cost model for authentication in payment pipelines").

  * Definition `def:overhead`: the authentication overhead `A` and the verification
    work `V` of `J` authenticated messages, with the facts the paper uses implicitly
    (`A ≥ 0`; `A` depends on `p_j` only when `π_j = 1`).
  * The four verification regimes R0-R3 and their per-record byte costs.
  * Proposition `prop:throughput`: the throughput bound `λ_max = min {B/(P+A), C/V}`,
    proved to be the greatest sustainable rate, and the signer bound `C_s / Σ_j t_j`.
  * Lemma `lem:ratio`: the capacity ratio after a migration.

  All quantities are real numbers (byte sizes, times, rates). `π_j ∈ {0,1}` is a `Bool`
  whose numeric value is `Msg.piR`. `⌈log₂ n⌉` is Mathlib's `Nat.clog 2 n`, as in
  `Batching.lean`. The throughput model is the fluid one of the paper's proof: a rate
  `λ ≥ 0` is sustainable iff over every interval of length `T₀ > 0` the bytes received
  and the core-seconds of work fit in the link and core budgets of that interval.
-/
import Mathlib

namespace LeanBatching

namespace CostModel

/-! ## Definition `def:overhead` -/

/-- Parameters of authenticated message `j` (paper, Section 3): signature size `σ_j` bytes,
public-key size `p_j` bytes, `π_j ∈ {0,1}` (`true` iff the public key travels with the
signature), signing time `t_j` and verification time `v_j` (core-seconds). -/
structure Msg where
  /-- Signature size `σ_j` (bytes). -/
  σ : ℝ
  /-- Public-key size `p_j` (bytes). -/
  p : ℝ
  /-- `π_j`: whether the public key travels with the signature. -/
  π : Bool
  /-- Signing time `t_j` (core-seconds). -/
  t : ℝ
  /-- Verification time `v_j` (core-seconds). -/
  v : ℝ

/-- `π_j` as the number `0` or `1`. -/
def Msg.piR (m : Msg) : ℝ := if m.π then 1 else 0

lemma Msg.piR_mem (m : Msg) : m.piR = 0 ∨ m.piR = 1 := by
  unfold Msg.piR; split_ifs <;> simp

lemma Msg.piR_nonneg (m : Msg) : 0 ≤ m.piR := by
  unfold Msg.piR; split_ifs <;> norm_num

/-- Fixed overhead of one signature, `S = σ + π p` (paper, "Verification regimes"). -/
def Msg.S (m : Msg) : ℝ := m.σ + m.piR * m.p

lemma Msg.S_nonneg (m : Msg) (hσ : 0 ≤ m.σ) (hp : 0 ≤ m.p) : 0 ≤ m.S :=
  add_nonneg hσ (mul_nonneg m.piR_nonneg hp)

/-- The data of Definition `def:overhead`: `J` messages indexed by `Fin J`, `K = |ek| + |ct|`
bytes of key establishment, amortised over `μ > 0` transactions per session. -/
structure Overhead (J : ℕ) where
  /-- Message `j`'s parameters. -/
  msg : Fin J → Msg
  /-- Key-establishment bytes `K = |ek| + |ct|`. -/
  K : ℝ
  /-- Transactions per session `μ`. -/
  μ : ℝ
  μ_pos : 0 < μ

namespace Overhead

variable {J : ℕ}

/-- Paper 1, Definition `def:overhead`: `A = Σ_j (σ_j + π_j p_j) + K/μ`. -/
noncomputable def A (o : Overhead J) : ℝ :=
  ∑ j, ((o.msg j).σ + (o.msg j).piR * (o.msg j).p) + o.K / o.μ

/-- Paper 1, Definition `def:overhead`: verification work `V = Σ_j v_j` (core-seconds). -/
def V (o : Overhead J) : ℝ := ∑ j, (o.msg j).v

/-- Signing work per transaction, `Σ_j t_j` (used by the signer bound of `prop:throughput`). -/
def T (o : Overhead J) : ℝ := ∑ j, (o.msg j).t

/-- `A` is the sum of the per-message overheads `S_j = σ_j + π_j p_j` plus `K/μ`. -/
lemma A_eq_sum_S (o : Overhead J) : o.A = ∑ j, (o.msg j).S + o.K / o.μ := rfl

/-- Paper 1, Definition `def:overhead`, implicit fact: `A ≥ 0` when all sizes are `≥ 0`. -/
theorem A_nonneg (o : Overhead J) (hσ : ∀ j, 0 ≤ (o.msg j).σ) (hp : ∀ j, 0 ≤ (o.msg j).p)
    (hK : 0 ≤ o.K) : 0 ≤ o.A :=
  add_nonneg (Finset.sum_nonneg fun j _ => (o.msg j).S_nonneg (hσ j) (hp j))
    (div_nonneg hK o.μ_pos.le)

/-- `V ≥ 0` when all verification times are `≥ 0`. -/
theorem V_nonneg (o : Overhead J) (hv : ∀ j, 0 ≤ (o.msg j).v) : 0 ≤ o.V :=
  Finset.sum_nonneg fun j _ => hv j

/-- `V > 0` when all verification times are `≥ 0` and one is `> 0`. -/
theorem V_pos (o : Overhead J) (hv : ∀ j, 0 ≤ (o.msg j).v) (hpos : ∃ j, 0 < (o.msg j).v) :
    0 < o.V := by
  obtain ⟨j, hj⟩ := hpos
  exact Finset.sum_pos' (fun j _ => hv j) ⟨j, Finset.mem_univ j, hj⟩

/-- `Σ_j t_j ≥ 0` when all signing times are `≥ 0`. -/
theorem T_nonneg (o : Overhead J) (ht : ∀ j, 0 ≤ (o.msg j).t) : 0 ≤ o.T :=
  Finset.sum_nonneg fun j _ => ht j

/-- `A` written with the public keys that travel:
`A = Σ_j σ_j + Σ_{j : π_j = 1} p_j + K/μ`. -/
theorem A_eq_filter (o : Overhead J) :
    o.A = ∑ j, (o.msg j).σ + ∑ j ∈ Finset.univ.filter (fun j => (o.msg j).π = true), (o.msg j).p
      + o.K / o.μ := by
  unfold A
  rw [Finset.sum_add_distrib, Finset.sum_filter]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold Msg.piR
  split_ifs <;> simp

/-- Paper 1, Definition `def:overhead`, implicit fact: `A` depends on `p_j` only when
`π_j = 1`. Two overhead data with the same `K`, `μ`, `σ_j`, `π_j`, and the same `p_j` for
every `j` with `π_j = 1`, have the same `A`. -/
theorem A_congr (o o' : Overhead J) (hK : o.K = o'.K) (hμ : o.μ = o'.μ)
    (hσ : ∀ j, (o.msg j).σ = (o'.msg j).σ) (hπ : ∀ j, (o.msg j).π = (o'.msg j).π)
    (hp : ∀ j, (o.msg j).π = true → (o.msg j).p = (o'.msg j).p) : o.A = o'.A := by
  unfold A
  rw [hK, hμ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold Msg.piR
  rw [hσ j, ← hπ j]
  cases h : (o.msg j).π
  · simp
  · simp [hp j h]

/-- Replace the public-key size of message `j` by `q`. -/
def setPk (o : Overhead J) (j : Fin J) (q : ℝ) : Overhead J :=
  { o with msg := Function.update o.msg j { o.msg j with p := q } }

/-- Changing `p_j` to `q` changes `A` by exactly `π_j (q - p_j)`. -/
theorem A_setPk (o : Overhead J) (j : Fin J) (q : ℝ) :
    (o.setPk j q).A = o.A + (o.msg j).piR * (q - (o.msg j).p) := by
  have key : ∀ g g' : Fin J → ℝ, (∀ x, x ≠ j → g' x = g x) →
      ∑ x, g' x = ∑ x, g x + (g' j - g j) := by
    intro g g' hx
    rw [← Finset.add_sum_erase _ g' (Finset.mem_univ j),
      ← Finset.add_sum_erase _ g (Finset.mem_univ j),
      Finset.sum_congr rfl fun x hx' => hx x (Finset.ne_of_mem_erase hx')]
    ring
  unfold A setPk
  simp only
  rw [key (fun x => (o.msg x).σ + (o.msg x).piR * (o.msg x).p)
    (fun x => (Function.update o.msg j { o.msg j with p := q } x).σ +
      (Function.update o.msg j { o.msg j with p := q } x).piR *
        (Function.update o.msg j { o.msg j with p := q } x).p)
    (fun x hx => by simp [Function.update_of_ne hx])]
  simp only [Function.update_self]
  unfold Msg.piR
  ring

/-- If `π_j = 0`, the public-key size `p_j` does not affect `A`. -/
theorem A_setPk_of_not_pi (o : Overhead J) (j : Fin J) (hj : (o.msg j).π = false) (q : ℝ) :
    (o.setPk j q).A = o.A := by
  rw [A_setPk]
  simp [Msg.piR, hj]

/-- If `π_j = 1`, `A` is strictly increasing in `p_j`, so it does depend on `p_j`. -/
theorem A_setPk_strictMono_of_pi (o : Overhead J) (j : Fin J) (hj : (o.msg j).π = true) :
    StrictMono fun q => (o.setPk j q).A := by
  intro q q' hq
  simp only [A_setPk, Msg.piR, hj, ite_true, one_mul]
  linarith

end Overhead

/-! ## The verification regimes R0-R3 (per-record bytes) -/

/-- R0 (no batching): each record carries its own signature, `S` bytes per record. -/
def costR0 (S : ℝ) : ℝ := S

/-- R1 (retained batches): `S/n` bytes per record. -/
noncomputable def costR1 (S : ℝ) (n : ℕ) : ℝ := S / n

/-- R2 (individually verifiable records), padded tree: `c(n) = S/n + h ⌈log₂ n⌉`. -/
noncomputable def costR2 (S h : ℝ) (n : ℕ) : ℝ := S / n + h * (Nat.clog 2 n : ℝ)

/-- R3 (distinct recipients): `S + h ⌈log₂ n⌉` bytes per record. -/
def costR3 (S h : ℝ) (n : ℕ) : ℝ := S + h * (Nat.clog 2 n : ℝ)

/-- R2 is R1 plus the padded path. -/
lemma costR2_eq (S h : ℝ) (n : ℕ) : costR2 S h n = costR1 S n + h * (Nat.clog 2 n : ℝ) := rfl

/-- R3 is R0 plus the padded path. -/
lemma costR3_eq (S h : ℝ) (n : ℕ) : costR3 S h n = costR0 S + h * (Nat.clog 2 n : ℝ) := rfl

/-- A batch of one is no batch: all four regimes cost `S` at `n = 1`. -/
lemma costR_one (S h : ℝ) :
    costR1 S 1 = costR0 S ∧ costR2 S h 1 = costR0 S ∧ costR3 S h 1 = costR0 S := by
  simp [costR0, costR1, costR2, costR3]

/-- For `n ≥ 2` the padded path has length at least one. -/
lemma one_le_clog {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
  have : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) hn
  exact_mod_cast this

/-- Paper 1, regime R3: R3 costs at least R0 (`h ≥ 0`). -/
theorem costR0_le_costR3 (S h : ℝ) (n : ℕ) (hh : 0 ≤ h) : costR0 S ≤ costR3 S h n := by
  rw [costR3_eq]
  have : 0 ≤ h * (Nat.clog 2 n : ℝ) := mul_nonneg hh (Nat.cast_nonneg _)
  linarith

/-- Paper 1, regime R3, "more than R0": strict for `n ≥ 2` and `h > 0`. -/
theorem costR0_lt_costR3 (S h : ℝ) (n : ℕ) (hh : 0 < h) (hn : 2 ≤ n) :
    costR0 S < costR3 S h n := by
  rw [costR3_eq]
  have : h ≤ h * (Nat.clog 2 n : ℝ) := le_mul_of_one_le_right hh.le (one_le_clog hn)
  linarith

/-- R1 costs at most R2 (`h ≥ 0`). -/
theorem costR1_le_costR2 (S h : ℝ) (n : ℕ) (hh : 0 ≤ h) : costR1 S n ≤ costR2 S h n := by
  rw [costR2_eq]
  have : 0 ≤ h * (Nat.clog 2 n : ℝ) := mul_nonneg hh (Nat.cast_nonneg _)
  linarith

/-- R1 costs strictly less than R2 for `n ≥ 2` and `h > 0`. -/
theorem costR1_lt_costR2 (S h : ℝ) (n : ℕ) (hh : 0 < h) (hn : 2 ≤ n) :
    costR1 S n < costR2 S h n := by
  rw [costR2_eq]
  have : h ≤ h * (Nat.clog 2 n : ℝ) := le_mul_of_one_le_right hh.le (one_le_clog hn)
  linarith

/-- R1 costs at most R0 (`S ≥ 0`, `n ≥ 1`). -/
theorem costR1_le_costR0 (S : ℝ) (n : ℕ) (hS : 0 ≤ S) (hn : 1 ≤ n) : costR1 S n ≤ costR0 S := by
  unfold costR1 costR0
  exact div_le_self hS (by exact_mod_cast hn)

/-! ## Proposition `prop:throughput` -/

/-- A node with link bandwidth `B` bytes/s and `C` verification cores that must receive and
verify every record sustains arrival rate `λ ≥ 0` iff, over every interval of length `T₀ > 0`,
the bytes received `λ T₀ (P + A)` are at most `B T₀` and the verification work `λ T₀ V`
is at most `C T₀` core-seconds. -/
def Sustainable (B C P A V lam : ℝ) : Prop :=
  0 ≤ lam ∧ ∀ T₀ : ℝ, 0 < T₀ → lam * T₀ * (P + A) ≤ B * T₀ ∧ lam * T₀ * V ≤ C * T₀

/-- `λ_max = min {B/(P+A), C/V}`. -/
noncomputable def lamMax (B C P A V : ℝ) : ℝ := min (B / (P + A)) (C / V)

/-- Exact characterisation: `λ` is sustainable iff `0 ≤ λ ≤ λ_max`. No sign condition on
`B`, `C` is needed. -/
theorem sustainable_iff {B C P A V lam : ℝ} (hPA : 0 < P + A) (hV : 0 < V) :
    Sustainable B C P A V lam ↔ 0 ≤ lam ∧ lam ≤ lamMax B C P A V := by
  unfold Sustainable lamMax
  constructor
  · rintro ⟨h0, h⟩
    obtain ⟨h1, h2⟩ := h 1 one_pos
    simp only [mul_one] at h1 h2
    exact ⟨h0, le_min ((le_div_iff₀ hPA).2 h1) ((le_div_iff₀ hV).2 h2)⟩
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun T₀ hT => ⟨?_, ?_⟩⟩
    · have h1 : lam * (P + A) ≤ B := (le_div_iff₀ hPA).1 (h.trans (min_le_left _ _))
      have := mul_le_mul_of_nonneg_right h1 hT.le
      linarith
    · have h2 : lam * V ≤ C := (le_div_iff₀ hV).1 (h.trans (min_le_right _ _))
      have := mul_le_mul_of_nonneg_right h2 hT.le
      linarith

/-- Paper 1, Proposition `prop:throughput`, first claim ("sustains at most `λ_max`"):
every sustainable rate is at most `min {B/(P+A), C/V}`. Holds for all real `B`, `C`. -/
theorem throughput_le {B C P A V lam : ℝ} (hPA : 0 < P + A) (hV : 0 < V)
    (h : Sustainable B C P A V lam) : lam ≤ lamMax B C P A V :=
  ((sustainable_iff hPA hV).1 h).2

/-- Paper 1, Proposition `prop:throughput`, first claim, tightness: with `B, C ≥ 0` the rate
`λ_max` itself is sustainable. -/
theorem lamMax_sustainable {B C P A V : ℝ} (hPA : 0 < P + A) (hV : 0 < V) (hB : 0 ≤ B)
    (hC : 0 ≤ C) : Sustainable B C P A V (lamMax B C P A V) :=
  (sustainable_iff hPA hV).2
    ⟨le_min (div_nonneg hB hPA.le) (div_nonneg hC hV.le), le_rfl⟩

/-- Paper 1, Proposition `prop:throughput`, first claim, as a maximum: with `B, C ≥ 0`,
`λ_max` is the greatest sustainable rate. -/
theorem throughput_isGreatest {B C P A V : ℝ} (hPA : 0 < P + A) (hV : 0 < V) (hB : 0 ≤ B)
    (hC : 0 ≤ C) : IsGreatest {lam | Sustainable B C P A V lam} (lamMax B C P A V) :=
  ⟨lamMax_sustainable hPA hV hB hC, fun _ h => throughput_le hPA hV h⟩

/-- Why `B, C ≥ 0` is needed for tightness: if `B < 0` or `C < 0`, no rate is sustainable
(so "at most `λ_max`" holds vacuously, but `λ_max < 0` is not attained). -/
theorem not_sustainable_of_neg {B C P A V lam : ℝ} (hPA : 0 ≤ P + A) (hV : 0 ≤ V)
    (hneg : B < 0 ∨ C < 0) : ¬ Sustainable B C P A V lam := by
  rintro ⟨h0, h⟩
  obtain ⟨h1, h2⟩ := h 1 one_pos
  simp only [mul_one] at h1 h2
  have := mul_nonneg h0 hPA
  have := mul_nonneg h0 hV
  rcases hneg with hB | hC <;> linarith

/-- A signing node with `C_s` cores and signing work `T = Σ_j t_j` per transaction sustains
`λ ≥ 0` iff `λ T₀ T ≤ C_s T₀` for every interval length `T₀ > 0`. -/
def SignerSustainable (Cs T lam : ℝ) : Prop :=
  0 ≤ lam ∧ ∀ T₀ : ℝ, 0 < T₀ → lam * T₀ * T ≤ Cs * T₀

theorem signerSustainable_iff {Cs T lam : ℝ} (hT : 0 < T) :
    SignerSustainable Cs T lam ↔ 0 ≤ lam ∧ lam ≤ Cs / T := by
  unfold SignerSustainable
  constructor
  · rintro ⟨h0, h⟩
    have h1 := h 1 one_pos
    simp only [mul_one] at h1
    exact ⟨h0, (le_div_iff₀ hT).2 h1⟩
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun T₀ hT₀ => ?_⟩
    have h1 : lam * T ≤ Cs := (le_div_iff₀ hT).1 h
    have := mul_le_mul_of_nonneg_right h1 hT₀.le
    linarith

/-- Paper 1, Proposition `prop:throughput`, second claim: a signing node is limited to
`C_s / Σ_j t_j`. -/
theorem signer_le {Cs T lam : ℝ} (hT : 0 < T) (h : SignerSustainable Cs T lam) :
    lam ≤ Cs / T :=
  ((signerSustainable_iff hT).1 h).2

/-- Paper 1, Proposition `prop:throughput`, second claim, as a maximum: with `C_s ≥ 0`,
`C_s / Σ_j t_j` is the greatest rate a signing node sustains. -/
theorem signer_isGreatest {Cs T : ℝ} (hT : 0 < T) (hCs : 0 ≤ Cs) :
    IsGreatest {lam | SignerSustainable Cs T lam} (Cs / T) :=
  ⟨(signerSustainable_iff hT).2 ⟨div_nonneg hCs hT.le, le_rfl⟩,
    fun _ h => signer_le hT h⟩

/-- Paper 1, Proposition `prop:throughput`, both claims for the data of `def:overhead`:
receiving/verifying node limited to `min {B/(P+A), C/V}`, signing node to `C_s / Σ_j t_j`,
and with `B, C, C_s ≥ 0` these bounds are the maxima. -/
theorem Overhead.throughput {J : ℕ} (o : Overhead J) {B C P Cs : ℝ} (hPA : 0 < P + o.A)
    (hV : 0 < o.V) (hT : 0 < o.T) (hB : 0 ≤ B) (hC : 0 ≤ C) (hCs : 0 ≤ Cs) :
    IsGreatest {lam | Sustainable B C P o.A o.V lam} (min (B / (P + o.A)) (C / o.V)) ∧
      IsGreatest {lam | SignerSustainable Cs o.T lam} (Cs / ∑ j, (o.msg j).t) :=
  ⟨throughput_isGreatest hPA hV hB hC, signer_isGreatest hT hCs⟩

/-! ## Lemma `lem:ratio` -/

/-- Multiplicative form of Lemma `lem:ratio`, valid for `B, C ≥ 0`:
`min {(P+A₀)/(P+A₁), V₀/V₁} · λ_max⁽⁰⁾ ≤ λ_max⁽¹⁾`. -/
theorem capacity_ratio_mul {B C P A₀ V₀ A₁ V₁ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hPA₀ : 0 < P + A₀) (hPA₁ : 0 < P + A₁) (hV₀ : 0 < V₀) (hV₁ : 0 < V₁) :
    min ((P + A₀) / (P + A₁)) (V₀ / V₁) * lamMax B C P A₀ V₀ ≤ lamMax B C P A₁ V₁ := by
  unfold lamMax
  set a := (P + A₀) / (P + A₁)
  set b := V₀ / V₁
  have ha : 0 ≤ a := div_nonneg hPA₀.le hPA₁.le
  have hb : 0 ≤ b := div_nonneg hV₀.le hV₁.le
  have hu : 0 ≤ B / (P + A₀) := div_nonneg hB hPA₀.le
  have hw : 0 ≤ C / V₀ := div_nonneg hC hV₀.le
  have hu1 : B / (P + A₁) = a * (B / (P + A₀)) := by
    simp only [a]; field_simp
  have hw1 : C / V₁ = b * (C / V₀) := by
    simp only [b]; field_simp
  rw [hu1, hw1]
  refine le_min ?_ ?_
  · exact mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min hu hw) ha
  · exact mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min hu hw) hb

/-- Paper 1, Lemma `lem:ratio` (capacity ratio), with the hypotheses it needs:
`P + Aᵢ > 0`, `Vᵢ > 0` (so `λ_max⁽ⁱ⁾` is defined) and `B, C > 0` (so `λ_max⁽⁰⁾ > 0` and the
ratio is defined). -/
theorem capacity_ratio {B C P A₀ V₀ A₁ V₁ : ℝ} (hB : 0 < B) (hC : 0 < C)
    (hPA₀ : 0 < P + A₀) (hPA₁ : 0 < P + A₁) (hV₀ : 0 < V₀) (hV₁ : 0 < V₁) :
    min ((P + A₀) / (P + A₁)) (V₀ / V₁) ≤ lamMax B C P A₁ V₁ / lamMax B C P A₀ V₀ := by
  have h0 : 0 < lamMax B C P A₀ V₀ := lt_min (div_pos hB hPA₀) (div_pos hC hV₀)
  rw [le_div_iff₀ h0]
  exact capacity_ratio_mul hB.le hC.le hPA₀ hPA₁ hV₀ hV₁

/-- Lemma `lem:ratio` as a statement about sustainable rates: every rate `λ` sustainable
before the migration gives a sustainable rate `ρ λ` after it,
`ρ = min {(P+A₀)/(P+A₁), V₀/V₁}`. No sign hypothesis on `B, C` (a sustainable rate forces
`B, C ≥ 0`). -/
theorem capacity_ratio_sustainable {B C P A₀ V₀ A₁ V₁ lam : ℝ}
    (hPA₀ : 0 < P + A₀) (hPA₁ : 0 < P + A₁) (hV₀ : 0 < V₀) (hV₁ : 0 < V₁)
    (h : Sustainable B C P A₀ V₀ lam) :
    Sustainable B C P A₁ V₁ (min ((P + A₀) / (P + A₁)) (V₀ / V₁) * lam) := by
  have hB : 0 ≤ B := by
    by_contra hB
    exact not_sustainable_of_neg hPA₀.le hV₀.le (Or.inl (lt_of_not_ge hB)) h
  have hC : 0 ≤ C := by
    by_contra hC
    exact not_sustainable_of_neg hPA₀.le hV₀.le (Or.inr (lt_of_not_ge hC)) h
  obtain ⟨h0, hle⟩ := (sustainable_iff hPA₀ hV₀).1 h
  have hρ : 0 ≤ min ((P + A₀) / (P + A₁)) (V₀ / V₁) :=
    le_min (div_nonneg hPA₀.le hPA₁.le) (div_nonneg hV₀.le hV₁.le)
  refine (sustainable_iff hPA₁ hV₁).2 ⟨mul_nonneg hρ h0, ?_⟩
  exact (mul_le_mul_of_nonneg_left hle hρ).trans
    (capacity_ratio_mul hB hC hPA₀ hPA₁ hV₀ hV₁)

/-- `B > 0` is needed in `capacity_ratio`: with `B = 0` (and `C ≥ 0`), `λ_max⁽⁰⁾ = 0`, so the
ratio is undefined (Lean's `x / 0 = 0` then makes the inequality false, see the next lemma). -/
theorem lamMax_eq_zero_of_B_eq_zero {C P A V : ℝ} (hV : 0 < V) (hC : 0 ≤ C) :
    lamMax 0 C P A V = 0 := by
  unfold lamMax
  rw [zero_div]
  exact min_eq_left (div_nonneg hC hV.le)

/-- A concrete instance with `B = 0` (all other hypotheses of `capacity_ratio` hold) where the
ratio statement fails, under Lean's convention `x / 0 = 0`. -/
theorem capacity_ratio_fails_of_B_eq_zero :
    ¬ (min (((1 : ℝ) + 0) / (1 + 0)) (1 / 1) ≤ lamMax 0 1 1 0 1 / lamMax 0 1 1 0 1) := by
  rw [lamMax_eq_zero_of_B_eq_zero (by norm_num) (by norm_num)]
  norm_num

/-- With `B < 0` even the multiplicative form fails: `B = -2, C = 100, P = 1, A₀ = 1, A₁ = 0,
V₀ = V₁ = 1`. -/
theorem capacity_ratio_mul_fails_of_neg :
    ¬ (min (((1 : ℝ) + 1) / (1 + 0)) (1 / 1) * lamMax (-2) 100 1 1 1 ≤ lamMax (-2) 100 1 0 1) := by
  unfold lamMax
  norm_num

/-! ## Non-vacuity: the hypotheses are satisfiable -/

/-- A concrete instance of `def:overhead` (one message, illustrative sizes, public key cached)
meeting every positivity hypothesis used above (with `P = 100`). -/
def exampleOverhead : Overhead 1 where
  msg := fun _ => { σ := 3309 + 64, p := 1952 + 32, π := false, t := 1, v := 1 }
  K := 2208
  μ := 1
  μ_pos := one_pos

theorem exampleOverhead_hyps :
    0 < (100 : ℝ) + exampleOverhead.A ∧ 0 < exampleOverhead.V ∧ 0 < exampleOverhead.T := by
  simp [Overhead.A, Overhead.V, Overhead.T, exampleOverhead, Msg.piR]
  norm_num

end CostModel

end LeanBatching
