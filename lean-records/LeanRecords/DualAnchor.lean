/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import LeanRecords.MerkleBatch

/-!
# Dual anchoring: one Merkle root signed by two schemes

The AND combiner `both sig₁ sig₂` signs a digest with both schemes and accepts only when both
signatures verify (the concatenation combiner of Bindel, Herath, McKague and Stebila, PQCrypto
2017, Theorem 6). It is EUF-CMA if either component is: a forger against the combiner is turned
into a forger against `sig₁` (`leftReduction`), which simulates the `sig₂` half with keys of its
own, and into a forger against `sig₂` (`rightReduction`), symmetrically.

The dual-anchored Merkle batch scheme is the Merkle batch scheme over `both sig₁ sig₂`: the root of
each batch is signed by both schemes and every per-message signature carries both root signatures.
Composing `MerkleBatch.advantage_le` with the combiner bounds gives one bound per anchor, each with
named reductions and each with the keyed-CR term of the tree hash: the batch is unforgeable if
either root scheme is EUF-CMA *and* the tree hash is collision resistant. Dual anchoring does not
hedge the tree hash.

The combiner is separable (each component signature is a valid stand-alone signature on the root)
and gives EUF-CMA, not SUF-CMA; verifiers must check both anchors, since accepting either one alone
falls back to the weaker scheme.

## Main definitions

* `LeanRecords.DualAnchor.both`: the AND combiner of two signature schemes on the same digests.
* `LeanRecords.DualAnchor.leftReduction`, `LeanRecords.DualAnchor.rightReduction`: the forgers
  against each component built from a forger against the combiner.
* `LeanRecords.DualAnchor.scheme`: the dual-anchored Merkle batch signature scheme.

## Main statements

* `LeanRecords.DualAnchor.perfectlyComplete_both`: the combiner is perfectly complete if both
  components are.
* `LeanRecords.DualAnchor.perfectlyComplete_scheme`: the dual-anchored batch scheme is perfectly
  complete (`BatchSignatureAlg.PerfectlyComplete`) if both root schemes are.
* `LeanRecords.DualAnchor.unforgeableAdvantage_both_le_left`,
  `LeanRecords.DualAnchor.unforgeableAdvantage_both_le_right`: EUF-CMA of the combiner from EUF-CMA
  of either component, with no loss.
* `LeanRecords.DualAnchor.advantage_le_left`, `LeanRecords.DualAnchor.advantage_le_right`: the batch
  EUF-CMA advantage against the dual-anchored scheme is at most the EUF-CMA advantage of a named
  reduction against `sig₁` (respectively `sig₂`) plus the keyed-CR advantage of a named reduction
  against the tree hash.
-/

open OracleSpec OracleComp ENNReal CollisionResistance

namespace LeanRecords

namespace DualAnchor

variable {D PK₁ SK₁ S₁ PK₂ SK₂ S₂ : Type}

/-! ## Dropping one verification -/

/-- Accepting `w && (v₁ && v₂)` is at most as likely as accepting `w && v₁`. -/
theorem evalDist_and_and_le_left (c₁ c₂ : ProbComp Bool) (w : Bool) :
    𝒟[do let v₁ ← c₁; let v₂ ← c₂; return (w && (v₁ && v₂))] {true} ≤
      𝒟[do let v₁ ← c₁; return (w && v₁)] {true} := by
  refine evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true) fun v₁ _ => ?_
  cases h : (w && v₁)
  · have hf : ∀ v₂, (w && (v₁ && v₂)) = false := by
      intro v₂; cases w <;> cases v₁ <;> simp_all
    simp only [hf]
    rw [OracleComp.evalDist_bind_const]
  · refine le_trans MeasureTheory.prob_le_one ?_
    simp

/-- Accepting `w && (v₁ && v₂)` is at most as likely as accepting `w && v₂`. -/
theorem evalDist_and_and_le_right (c₁ c₂ : ProbComp Bool) (w : Bool) :
    𝒟[do let v₁ ← c₁; let v₂ ← c₂; return (w && (v₁ && v₂))] {true} ≤
      𝒟[do let v₂ ← c₂; return (w && v₂)] {true} := by
  rw [OracleComp.evalDist_bind_bind_swap c₁ c₂]
  refine evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true) fun v₂ _ => ?_
  cases h : (w && v₂)
  · have hf : ∀ v₁, (w && (v₁ && v₂)) = false := by
      intro v₁; cases w <;> cases v₁ <;> cases v₂ <;> simp_all
    simp only [hf]
    rw [OracleComp.evalDist_bind_const]
  · refine le_trans MeasureTheory.prob_le_one ?_
    simp

/-! ## The AND combiner -/

/-- The AND combiner: sign with both schemes and accept only if both signatures verify. -/
def both (sig₁ : SignatureAlg ProbComp D PK₁ SK₁ S₁) (sig₂ : SignatureAlg ProbComp D PK₂ SK₂ S₂) :
    SignatureAlg ProbComp D (PK₁ × PK₂) (SK₁ × SK₂) (S₁ × S₂) where
  keygen := do
    let (pk₁, sk₁) ← sig₁.keygen
    let (pk₂, sk₂) ← sig₂.keygen
    return ((pk₁, pk₂), (sk₁, sk₂))
  sign pk sk x := do
    let σ₁ ← sig₁.sign pk.1 sk.1 x
    let σ₂ ← sig₂.sign pk.2 sk.2 x
    return (σ₁, σ₂)
  verify pk x σ := do
    let v₁ ← sig₁.verify pk.1 x σ.1
    let v₂ ← sig₂.verify pk.2 x σ.2
    return (v₁ && v₂)

/-- **Completeness of the combiner.** If both components are perfectly complete, so is
`both sig₁ sig₂`. -/
theorem perfectlyComplete_both (sig₁ : SignatureAlg ProbComp D PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp D PK₂ SK₂ S₂)
    (h₁ : sig₁.PerfectlyComplete ProbCompRuntime.probComp)
    (h₂ : sig₂.PerfectlyComplete ProbCompRuntime.probComp) :
    (both sig₁ sig₂).PerfectlyComplete ProbCompRuntime.probComp := by
  rw [perfectlyComplete_iff_forall_mem_support] at h₁ h₂ ⊢
  rintro ⟨pk₁, pk₂⟩ ⟨sk₁, sk₂⟩ hk x ⟨σ₁, σ₂⟩ hσ v hv
  simp only [both, mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hk hσ hv
  obtain ⟨⟨a, b⟩, ha, ⟨c, e⟩, hc, ⟨rfl, rfl⟩, rfl, rfl⟩ := hk
  obtain ⟨τ₁, hτ₁, τ₂, hτ₂, rfl, rfl⟩ := hσ
  obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := hv
  simp [h₁ _ _ ha _ _ hτ₁ v₁ hv₁, h₂ _ _ hc _ _ hτ₂ v₂ hv₂]

/-! ## Reductions to each component -/

/-- The handler of the forger against `sig₁`: coins pass through; a signing query `x` is answered
with `sig₁`'s signing oracle and a fresh `sig₂` signature under the forger's own key. -/
def leftHandler (sig₂ : SignatureAlg ProbComp D PK₂ SK₂ S₂) (pk₂ : PK₂) (sk₂ : SK₂) :
    QueryImpl (unifSpec + (D →ₒ S₁ × S₂)) (OracleComp (unifSpec + (D →ₒ S₁))) where
  toFun
  | .inl n => liftM ((unifSpec + (D →ₒ S₁)).query (.inl n))
  | .inr x => do
      let σ₁ ← liftM ((unifSpec + (D →ₒ S₁)).query (.inr x))
      let σ₂ ← (liftM (sig₂.sign pk₂ sk₂ x) : OracleComp (unifSpec + (D →ₒ S₁)) S₂)
      return (σ₁, σ₂)

/-- The projection of a combined signing-log entry to its first signature. -/
def proj₁ (e : (_ : D) × (S₁ × S₂)) : (_ : D) × S₁ := ⟨e.1, e.2.1⟩

/-- Running a combined forger through `leftHandler` against `sig₁`'s signing oracle is running it
against the signing oracle of `both sig₁ sig₂`, with the log projected to the `sig₁` signatures. -/
theorem run_simulateQ_leftHandler (sig₁ : SignatureAlg ProbComp D PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp D PK₂ SK₂ S₂) (pk₁ : PK₁) (sk₁ : SK₁) (pk₂ : PK₂) (sk₂ : SK₂)
    {α : Type} (oa : OracleComp (unifSpec + (D →ₒ S₁ × S₂)) α) :
    (simulateQ (unifSpec.passthrough + sig₁.signingOracle pk₁ sk₁)
        (simulateQ (leftHandler sig₂ pk₂ sk₂) oa)).run =
      Prod.map id (List.map proj₁) <$>
        (both sig₁ sig₂).runWithSigningOracle (pk₁, pk₂) (sk₁, sk₂) oa := by
  rw [← QueryImpl.simulateQ_compose, SignatureAlg.runWithSigningOracle_def]
  refine QueryImpl.run_simulateQ_map_log _ _ _ (fun t => ?_) oa
  rcases t with n | x
  · simp [leftHandler]
  · have hlift := QueryImpl.run_simulateQ_passthrough_add_liftM
      (QueryImpl.withLogging ⟨sig₁.sign pk₁ sk₁⟩) (sig₂.sign pk₂ sk₂ x)
    rw [QueryImpl.passthrough_add] at hlift
    simp [leftHandler, both, SignatureAlg.signingOracle, proj₁, hlift]

/-- The handler of the forger against `sig₂`: coins pass through; a signing query `x` is answered
with a fresh `sig₁` signature under the forger's own key and `sig₂`'s signing oracle. -/
def rightHandler (sig₁ : SignatureAlg ProbComp D PK₁ SK₁ S₁) (pk₁ : PK₁) (sk₁ : SK₁) :
    QueryImpl (unifSpec + (D →ₒ S₁ × S₂)) (OracleComp (unifSpec + (D →ₒ S₂))) where
  toFun
  | .inl n => liftM ((unifSpec + (D →ₒ S₂)).query (.inl n))
  | .inr x => do
      let σ₁ ← (liftM (sig₁.sign pk₁ sk₁ x) : OracleComp (unifSpec + (D →ₒ S₂)) S₁)
      let σ₂ ← liftM ((unifSpec + (D →ₒ S₂)).query (.inr x))
      return (σ₁, σ₂)

/-- The projection of a combined signing-log entry to its second signature. -/
def proj₂ (e : (_ : D) × (S₁ × S₂)) : (_ : D) × S₂ := ⟨e.1, e.2.2⟩

/-- Running a combined forger through `rightHandler` against `sig₂`'s signing oracle is running it
against the signing oracle of `both sig₁ sig₂`, with the log projected to the `sig₂` signatures. -/
theorem run_simulateQ_rightHandler (sig₁ : SignatureAlg ProbComp D PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp D PK₂ SK₂ S₂) (pk₁ : PK₁) (sk₁ : SK₁) (pk₂ : PK₂) (sk₂ : SK₂)
    {α : Type} (oa : OracleComp (unifSpec + (D →ₒ S₁ × S₂)) α) :
    (simulateQ (unifSpec.passthrough + sig₂.signingOracle pk₂ sk₂)
        (simulateQ (rightHandler sig₁ pk₁ sk₁) oa)).run =
      Prod.map id (List.map proj₂) <$>
        (both sig₁ sig₂).runWithSigningOracle (pk₁, pk₂) (sk₁, sk₂) oa := by
  rw [← QueryImpl.simulateQ_compose, SignatureAlg.runWithSigningOracle_def]
  refine QueryImpl.run_simulateQ_map_log _ _ _ (fun t => ?_) oa
  rcases t with n | x
  · simp [rightHandler]
  · have hlift := QueryImpl.run_simulateQ_passthrough_add_liftM
      (QueryImpl.withLogging ⟨sig₂.sign pk₂ sk₂⟩) (sig₁.sign pk₁ sk₁ x)
    rw [QueryImpl.passthrough_add] at hlift
    simp [rightHandler, both, SignatureAlg.signingOracle, proj₂, hlift]

/-- The program of the forger against `sig₁`: sample a key pair of `sig₂`, run the combined forger
through `leftHandler`, and output its message with the `sig₁` component of its signature. -/
def leftMain (sig₂ : SignatureAlg ProbComp D PK₂ SK₂ S₂)
    (main : PK₁ × PK₂ → OracleComp (unifSpec + (D →ₒ S₁ × S₂)) (D × (S₁ × S₂))) (pk₁ : PK₁) :
    OracleComp (unifSpec + (D →ₒ S₁)) (D × S₁) := do
  let ks ← sig₂.keygen
  let r ← simulateQ (leftHandler sig₂ ks.1 ks.2) (main (pk₁, ks.1))
  return (r.1, r.2.1)

/-- The program of the forger against `sig₂`: sample a key pair of `sig₁`, run the combined forger
through `rightHandler`, and output its message with the `sig₂` component of its signature. -/
def rightMain (sig₁ : SignatureAlg ProbComp D PK₁ SK₁ S₁)
    (main : PK₁ × PK₂ → OracleComp (unifSpec + (D →ₒ S₁ × S₂)) (D × (S₁ × S₂))) (pk₂ : PK₂) :
    OracleComp (unifSpec + (D →ₒ S₂)) (D × S₂) := do
  let ks ← sig₁.keygen
  let r ← simulateQ (rightHandler sig₁ ks.1 ks.2) (main (ks.1, pk₂))
  return (r.1, r.2.2)

/-- **The EUF-CMA forger against `sig₁`** built from a forger against `both sig₁ sig₂`. -/
def leftReduction (sig₁ : SignatureAlg ProbComp D PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp D PK₂ SK₂ S₂)
    (adversary : (both sig₁ sig₂).UnforgeableAdversary) :
    sig₁.UnforgeableAdversary where
  main := leftMain sig₂ adversary.main

/-- **The EUF-CMA forger against `sig₂`** built from a forger against `both sig₁ sig₂`. -/
def rightReduction (sig₁ : SignatureAlg ProbComp D PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp D PK₂ SK₂ S₂)
    (adversary : (both sig₁ sig₂).UnforgeableAdversary) :
    sig₂.UnforgeableAdversary where
  main := rightMain sig₁ adversary.main

/-- **Simulation for `leftReduction`.** It samples a key pair of `sig₂` and runs the combined
forger against the combined signing oracle; its signing log is the combined log projected to the
`sig₁` signatures. -/
theorem runWithSigningOracle_leftMain (sig₁ : SignatureAlg ProbComp D PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp D PK₂ SK₂ S₂)
    (main : PK₁ × PK₂ → OracleComp (unifSpec + (D →ₒ S₁ × S₂)) (D × (S₁ × S₂)))
    (pk₁ : PK₁) (sk₁ : SK₁) :
    sig₁.runWithSigningOracle pk₁ sk₁ (leftMain sig₂ main pk₁) = (do
      let ks ← sig₂.keygen
      let r ← (both sig₁ sig₂).runWithSigningOracle (pk₁, ks.1) (sk₁, ks.2) (main (pk₁, ks.1))
      return ((r.1.1, r.1.2.1), r.2.map proj₁)) := by
  have hkey := QueryImpl.run_simulateQ_passthrough_add_liftM
    (QueryImpl.withLogging ⟨sig₁.sign pk₁ sk₁⟩) sig₂.keygen
  simp only [SignatureAlg.runWithSigningOracle_def, leftMain, SignatureAlg.signingOracle,
    simulateQ_bind, WriterT.run_bind']
  erw [hkey]
  simp only [bind_map_left]
  refine bind_congr fun ks => ?_
  have h := run_simulateQ_leftHandler sig₁ sig₂ pk₁ sk₁ ks.1 ks.2 (main (pk₁, ks.1))
  simp only [SignatureAlg.signingOracle] at h
  rw [h]
  simp [SignatureAlg.runWithSigningOracle_def, SignatureAlg.signingOracle, map_eq_bind_pure_comp,
    Prod.map, List.empty_eq]

/-- **Simulation for `rightReduction`.** It samples a key pair of `sig₁` and runs the combined
forger against the combined signing oracle; its signing log is the combined log projected to the
`sig₂` signatures. -/
theorem runWithSigningOracle_rightMain (sig₁ : SignatureAlg ProbComp D PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp D PK₂ SK₂ S₂)
    (main : PK₁ × PK₂ → OracleComp (unifSpec + (D →ₒ S₁ × S₂)) (D × (S₁ × S₂)))
    (pk₂ : PK₂) (sk₂ : SK₂) :
    sig₂.runWithSigningOracle pk₂ sk₂ (rightMain sig₁ main pk₂) = (do
      let ks ← sig₁.keygen
      let r ← (both sig₁ sig₂).runWithSigningOracle (ks.1, pk₂) (ks.2, sk₂) (main (ks.1, pk₂))
      return ((r.1.1, r.1.2.2), r.2.map proj₂)) := by
  have hkey := QueryImpl.run_simulateQ_passthrough_add_liftM
    (QueryImpl.withLogging ⟨sig₂.sign pk₂ sk₂⟩) sig₁.keygen
  simp only [SignatureAlg.runWithSigningOracle_def, rightMain, SignatureAlg.signingOracle,
    simulateQ_bind, WriterT.run_bind']
  erw [hkey]
  simp only [bind_map_left]
  refine bind_congr fun ks => ?_
  have h := run_simulateQ_rightHandler sig₁ sig₂ ks.1 ks.2 pk₂ sk₂ (main (ks.1, pk₂))
  simp only [SignatureAlg.signingOracle] at h
  rw [h]
  simp [SignatureAlg.runWithSigningOracle_def, SignatureAlg.signingOracle, map_eq_bind_pure_comp,
    Prod.map, List.empty_eq]

/-- Projecting the log does not change which messages were queried. -/
theorem wasQueried_map_proj₁ [DecidableEq D] (log : QueryLog (D →ₒ S₁ × S₂)) (x : D) :
    QueryLog.wasQueried (log.map proj₁ : QueryLog (D →ₒ S₁)) x = log.wasQueried x := by
  simp [QueryLog.wasQueried_eq_decide_mem_map_fst, List.map_map, Function.comp_def, proj₁]

/-- Projecting the log does not change which messages were queried. -/
theorem wasQueried_map_proj₂ [DecidableEq D] (log : QueryLog (D →ₒ S₁ × S₂)) (x : D) :
    QueryLog.wasQueried (log.map proj₂ : QueryLog (D →ₒ S₂)) x = log.wasQueried x := by
  simp [QueryLog.wasQueried_eq_decide_mem_map_fst, List.map_map, Function.comp_def, proj₂]

/-- The run shared by the combiner experiments. -/
def combinedRun (sig₁ : SignatureAlg ProbComp D PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp D PK₂ SK₂ S₂)
    (main : PK₁ × PK₂ → OracleComp (unifSpec + (D →ₒ S₁ × S₂)) (D × (S₁ × S₂))) :
    ProbComp (PK₁ × PK₂ × ((D × (S₁ × S₂)) × QueryLog (D →ₒ S₁ × S₂))) := do
  let ks₁ ← sig₁.keygen
  let ks₂ ← sig₂.keygen
  let r ← (both sig₁ sig₂).runWithSigningOracle (ks₁.1, ks₂.1) (ks₁.2, ks₂.2) (main (ks₁.1, ks₂.1))
  return (ks₁.1, ks₂.1, r)

open scoped Classical in
/-- The EUF-CMA experiment against the combiner, written over the shared run. -/
theorem experiment_both_eq (sig₁ : SignatureAlg ProbComp D PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp D PK₂ SK₂ S₂)
    (adversary : (both sig₁ sig₂).UnforgeableAdversary) :
    SignatureAlg.unforgeableExperiment adversary = combinedRun sig₁ sig₂ adversary.main >>= fun a =>
      do
        let v₁ ← sig₁.verify a.1 a.2.2.1.1 a.2.2.1.2.1
        let v₂ ← sig₂.verify a.2.1 a.2.2.1.1 a.2.2.1.2.2
        return (!a.2.2.2.wasQueried a.2.2.1.1 && (v₁ && v₂)) := by
  simp only [SignatureAlg.unforgeableExperiment, both, combinedRun, bind_assoc, pure_bind]

open scoped Classical in
/-- The EUF-CMA experiment against `leftReduction`, written over the shared run. -/
theorem experiment_left_eq (sig₁ : SignatureAlg ProbComp D PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp D PK₂ SK₂ S₂)
    (adversary : (both sig₁ sig₂).UnforgeableAdversary) :
    SignatureAlg.unforgeableExperiment (leftReduction sig₁ sig₂ adversary) =
      combinedRun sig₁ sig₂ adversary.main >>= fun a => do
        let v₁ ← sig₁.verify a.1 a.2.2.1.1 a.2.2.1.2.1
        return (!a.2.2.2.wasQueried a.2.2.1.1 && v₁) := by
  simp only [SignatureAlg.unforgeableExperiment, leftReduction, runWithSigningOracle_leftMain,
    combinedRun, bind_assoc, pure_bind, wasQueried_map_proj₁]

open scoped Classical in
/-- The EUF-CMA experiment against `rightReduction` has the distribution of the shared run followed
by `sig₂` verification (its key generations run in the other order). -/
theorem evalDist_experiment_right_eq (sig₁ : SignatureAlg ProbComp D PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp D PK₂ SK₂ S₂)
    (adversary : (both sig₁ sig₂).UnforgeableAdversary) :
    𝒟[SignatureAlg.unforgeableExperiment (rightReduction sig₁ sig₂ adversary)] =
      𝒟[combinedRun sig₁ sig₂ adversary.main >>= fun a => do
        let v₂ ← sig₂.verify a.2.1 a.2.2.1.1 a.2.2.1.2.2
        return (!a.2.2.2.wasQueried a.2.2.1.1 && v₂)] := by
  simp only [SignatureAlg.unforgeableExperiment, rightReduction, runWithSigningOracle_rightMain,
    combinedRun, bind_assoc, pure_bind, wasQueried_map_proj₂]
  exact OracleComp.evalDist_bind_bind_swap _ _ _

/-- **The AND combiner is as strong as its first component.** The EUF-CMA advantage against
`both sig₁ sig₂` is at most the EUF-CMA advantage of `leftReduction` against `sig₁`. -/
theorem unforgeableAdvantage_both_le_left (sig₁ : SignatureAlg ProbComp D PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp D PK₂ SK₂ S₂)
    (adversary : (both sig₁ sig₂).UnforgeableAdversary) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp adversary ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (leftReduction sig₁ sig₂ adversary) := by
  classical
  rw [SignatureAlg.unforgeableAdvantage, SignatureAlg.unforgeableAdvantage,
    ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_evalDist, experiment_both_eq,
    experiment_left_eq]
  refine evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true) fun a _ => ?_
  exact evalDist_and_and_le_left _ _ _

/-- **The AND combiner is as strong as its second component.** The EUF-CMA advantage against
`both sig₁ sig₂` is at most the EUF-CMA advantage of `rightReduction` against `sig₂`. -/
theorem unforgeableAdvantage_both_le_right (sig₁ : SignatureAlg ProbComp D PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp D PK₂ SK₂ S₂)
    (adversary : (both sig₁ sig₂).UnforgeableAdversary) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp adversary ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (rightReduction sig₁ sig₂ adversary) := by
  classical
  rw [SignatureAlg.unforgeableAdvantage, SignatureAlg.unforgeableAdvantage,
    ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_evalDist, experiment_both_eq,
    evalDist_experiment_right_eq]
  refine evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true) fun a _ => ?_
  exact evalDist_and_and_le_right _ _ _

/-! ## Dual-anchored Merkle batches -/

variable {M Kh : Type}

/-- **The dual-anchored Merkle batch signature**: the root of each batch is signed with both `sig₁`
and `sig₂`, both signatures are carried in every per-message signature, and verification requires
both to verify. -/
abbrev scheme (sig₁ : SignatureAlg ProbComp D PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp D PK₂ SK₂ S₂)
    (H : KeyedHashFamily Kh (TreeInput M D) D) (d : ℕ) :=
  MerkleBatch.scheme (both sig₁ sig₂) H d

/-- **Completeness of dual anchoring.** If both root schemes are perfectly complete, the
dual-anchored batch scheme is perfectly complete: every honest per-message signature carries two
root signatures that both verify. -/
theorem perfectlyComplete_scheme (sig₁ : SignatureAlg ProbComp D PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp D PK₂ SK₂ S₂)
    (H : KeyedHashFamily Kh (TreeInput M D) D) (d : ℕ)
    (h₁ : sig₁.PerfectlyComplete ProbCompRuntime.probComp)
    (h₂ : sig₂.PerfectlyComplete ProbCompRuntime.probComp) :
    (scheme sig₁ sig₂ H d).PerfectlyComplete :=
  MerkleBatch.perfectlyComplete_scheme _ H d (perfectlyComplete_both sig₁ sig₂ h₁ h₂)

/-- **Dual anchoring, first scheme.** The batch EUF-CMA advantage against the dual-anchored scheme
is at most the EUF-CMA advantage of the named reduction `leftReduction (sigReduction A)` against
`sig₁` plus the keyed-CR advantage of `crReduction A` against the tree hash. -/
theorem advantage_le_left [DecidableEq M] [DecidableEq D]
    (sig₁ : SignatureAlg ProbComp D PK₁ SK₁ S₁) (sig₂ : SignatureAlg ProbComp D PK₂ SK₂ S₂)
    (H : KeyedHashFamily Kh (TreeInput M D) D) (d : ℕ)
    (adversary : (scheme sig₁ sig₂ H d).Adversary) :
    BatchSignatureAlg.advantage adversary ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (leftReduction sig₁ sig₂ (MerkleBatch.sigReduction (both sig₁ sig₂) H d adversary)) +
        keyedCRAdvantage H (MerkleBatch.crReduction (both sig₁ sig₂) H d adversary) :=
  (MerkleBatch.advantage_le (both sig₁ sig₂) H d adversary).trans
    (add_le_add (unforgeableAdvantage_both_le_left sig₁ sig₂ _) le_rfl)

/-- **Dual anchoring, second scheme.** The batch EUF-CMA advantage against the dual-anchored scheme
is at most the EUF-CMA advantage of the named reduction `rightReduction (sigReduction A)` against
`sig₂` plus the keyed-CR advantage of `crReduction A` against the tree hash. -/
theorem advantage_le_right [DecidableEq M] [DecidableEq D]
    (sig₁ : SignatureAlg ProbComp D PK₁ SK₁ S₁) (sig₂ : SignatureAlg ProbComp D PK₂ SK₂ S₂)
    (H : KeyedHashFamily Kh (TreeInput M D) D) (d : ℕ)
    (adversary : (scheme sig₁ sig₂ H d).Adversary) :
    BatchSignatureAlg.advantage adversary ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (rightReduction sig₁ sig₂ (MerkleBatch.sigReduction (both sig₁ sig₂) H d adversary)) +
        keyedCRAdvantage H (MerkleBatch.crReduction (both sig₁ sig₂) H d adversary) :=
  (MerkleBatch.advantage_le (both sig₁ sig₂) H d adversary).trans
    (add_le_add (unforgeableAdvantage_both_le_right sig₁ sig₂ _) le_rfl)

end DualAnchor

end LeanRecords
