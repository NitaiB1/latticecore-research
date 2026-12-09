/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import LeanRecords.Composite

/-!
# Sanity checks for `LeanRecords.Composite` (paper 1, Section "Security of the hybrid construction")

The project rules ask that every structure of assumptions be shown satisfiable and that load-bearing
hypotheses be shown necessary. This file supplies, on small toy components:

* `toy₁_det`: `SignsDeterministically` is satisfiable.
* `toy_b_nonvacuous` (`prop:suf` (b)): the hypotheses of
  `recoveryProb_le_strongUnforgeableAdvantage` (`hreSign`, the success predicate `good`, perfect
  completeness of `sig₂`) are jointly satisfiable with key-recovery probability `1`, so the bound
  says the adversary has SUF-CMA advantage `1`.
* `toy_b_delta_nonvacuous` (`prop:suf` (b), with a completeness error): for a `sig₂` that is **not**
  perfectly complete (`toyHalf_not_perfectlyComplete`) but has completeness error `1/2`
  (`toyHalf_completeForAllKeys`), `recoveryProb_sub_le_strongUnforgeableAdvantage` still gives
  SUF-CMA advantage at least `1/2`. So the `δ` versions cover components that the perfectly
  complete versions do not.
* `toy_strip_winnable` (`prop:strip`): the stripping game can be won with probability `1` when the
  shared component accepts everything.
* `strip_needs_hdisj` (`prop:strip`): the disjointness hypothesis `hdisj` of `stripAdvantage_le` is
  load-bearing. If hybrid and target encodings coincide, the strip-and-present adversary wins with
  probability `1`, while `stripReduction` has EUF-CMA advantage `0` and `stripCollisionFinder` has
  collision advantage `0` (injective hash `id`), so the conclusion of `stripAdvantage_le` fails.
* `suf_needs_hdet` (`prop:suf` (a)): `SignsDeterministically sig₁` is load-bearing in
  `strongUnforgeableAdvantage_le`. With two randomised components, an injective encoding and the
  injective hash `id`, the mix-and-match adversary has positive SUF-CMA advantage while both
  reductions and the collision finder have advantage `0`.

These checks were first written by the referee of `Composite.lean` (`research/reviews/
composite-referee.md`, items S1 and S3).
-/

open OracleSpec OracleComp ENNReal CollisionResistance

namespace LeanRecords

namespace CompositeSanity

open Composite

/-! ### Toy components -/

/-- Deterministic toy `sig₁` that accepts everything. -/
def toy₁ : SignatureAlg ProbComp ℕ Unit Unit Bool where
  keygen := pure ((), ())
  sign _ _ _ := pure false
  verify _ _ _ := pure true

/-- Toy `sig₂` over (message, context) pairs that accepts everything. -/
def toy₂ : SignatureAlg ProbComp (ℕ × ℕ) Unit Unit Unit where
  keygen := pure ((), ())
  sign _ _ _ := pure ()
  verify _ _ _ := pure true

/-- Toy `sig₂` over (message, context) pairs whose verification accepts with probability `1/2`:
completeness error `1/2`, not perfectly complete. -/
def toyHalf : SignatureAlg ProbComp (ℕ × ℕ) Unit Unit Unit where
  keygen := pure ((), ())
  sign _ _ _ := pure ()
  verify _ _ _ := $ᵗ Bool

/-- `SignsDeterministically` is satisfiable. -/
theorem toy₁_det : SignsDeterministically toy₁ := by
  intro pk sk _ x σ hσ σ' hσ'
  simp [toy₁] at hσ hσ'
  rw [hσ, hσ']

/-- The accept-everything `toy₂` is perfectly complete. -/
theorem toy₂_complete : toy₂.PerfectlyComplete ProbCompRuntime.probComp := by
  rw [perfectlyComplete_iff_forall_mem_support]
  intro pk sk _ x σ _ v hv
  simpa [toy₂] using hv

/-- `toyHalf` has completeness error at most `1/2` under every key pair. -/
theorem toyHalf_completeForAllKeys : CompleteForAllKeys toyHalf 2⁻¹ := by
  intro pk sk _ x
  simp [toyHalf]

/-- `toyHalf` is not perfectly complete. -/
theorem toyHalf_not_perfectlyComplete : ¬ toyHalf.PerfectlyComplete ProbCompRuntime.probComp := by
  intro h
  have h' := h (0, 0)
  simp [toyHalf, ProbCompRuntime.probComp_evalDist] at h'

/-! ### `prop:suf` (b): the hypotheses are jointly satisfiable -/

/-- The toy key recovery always succeeds. -/
theorem toy_recoveryProb :
    recoveryProb toy₁ (fun _ => (pure () : ProbComp Unit)) (fun _ _ _ => True) = 1 := by
  rw [recoveryProb]
  exact evalDist_true_eq_one (by intro x hx; simp [toy₁] at hx; simp [hx])

/-- The re-signing hypothesis `hreSign` holds for `toy₁` with `reSign` returning `true`. -/
theorem toy_hreSign : ∀ pk₁ sk₁, (pk₁, sk₁) ∈ support toy₁.keygen → ∀ k : Unit,
    (fun _ _ _ => True : Unit → Unit → Unit → Prop) pk₁ sk₁ k →
      ∀ x σ₁, σ₁ ∈ support (toy₁.sign pk₁ sk₁ x) →
        ∀ σ₁' ∈ support ((fun _ _ _ _ => (pure true : ProbComp Bool)) pk₁ k x σ₁),
          σ₁' ≠ σ₁ ∧ ∀ v ∈ support (toy₁.verify pk₁ x σ₁'), v = true := by
  intro pk sk _ k _ x σ₁ hσ₁ σ₁' hσ₁'
  simp [toy₁] at hσ₁ hσ₁' ⊢
  subst hσ₁; subst hσ₁'; simp

/-- **Non-vacuity of `prop:suf` (b), idealised case.** The hypotheses of
`recoveryProb_le_strongUnforgeableAdvantage` are satisfiable with key-recovery probability `1`, and
the bound then gives SUF-CMA advantage `1`. -/
theorem toy_b_nonvacuous (q₀ : ℕ × ℕ) :
    1 ≤ SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
      (recoveryAdversary toy₁ toy₂ (fun γ δ => γ + δ) id 0 (fun _ => (pure () : ProbComp Unit))
        (fun _ _ _ _ => pure true) q₀) := by
  have h := recoveryProb_le_strongUnforgeableAdvantage toy₁ toy₂ (fun γ δ => γ + δ) id 0
    (fun _ => (pure () : ProbComp Unit)) (fun _ _ _ _ => pure true) (fun _ _ _ => True) q₀
    toy_hreSign toy₂_complete
  rwa [toy_recoveryProb] at h

/-- **Non-vacuity of `prop:suf` (b) with a completeness error.** For the component `toyHalf`, which
is not perfectly complete but has completeness error `1/2`,
`recoveryProb_sub_le_strongUnforgeableAdvantage` gives SUF-CMA advantage at least `1/2`. -/
theorem toy_b_delta_nonvacuous (q₀ : ℕ × ℕ) :
    2⁻¹ ≤ SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
      (recoveryAdversary toy₁ toyHalf (fun γ δ => γ + δ) id 0 (fun _ => (pure () : ProbComp Unit))
        (fun _ _ _ _ => pure true) q₀) := by
  have h := recoveryProb_sub_le_strongUnforgeableAdvantage toy₁ toyHalf (fun γ δ => γ + δ) id 0
    (fun _ => (pure () : ProbComp Unit)) (fun _ _ _ _ => pure true) (fun _ _ _ => True) q₀
    toy_hreSign toyHalf_completeForAllKeys.complete
  rwa [toy_recoveryProb, ENNReal.one_sub_inv_two] at h

/-! ### `prop:strip`: the stripping game can be won -/

/-- **The stripping game is winnable**: with an accept-everything shared component, an adversary
that makes no query wins with probability `1`. -/
theorem toy_strip_winnable (q₀ : ℕ × ℕ) :
    stripAdvantage toy₁ toy₂.keygen (fun pk₁ pk₂ => (pk₁, pk₂))
      (fun pk₁ sk₁ pk₂ sk₂ =>
        (composite toy₁ toy₂ (fun γ δ => γ + δ) id 0).sign (pk₁, pk₂) (sk₁, sk₂))
      (prepare (fun γ δ => γ * δ) id) (fun _ => pure (q₀, false)) = 1 := by
  rw [stripAdvantage]
  refine evalDist_true_eq_one fun b hb => ?_
  simp [stripExperiment, toy₁, toy₂] at hb
  simp [hb]

/-! ### `prop:strip`: `hdisj` is load-bearing in `stripAdvantage_le` -/

/-- Toy `sig` with `sign x = x` and `verify x σ = (x = σ)`. -/
def toyS : SignatureAlg ProbComp ℕ Unit Unit ℕ where
  keygen := pure ((), ())
  sign _ _ x := pure x
  verify _ x σ := pure (decide (x = σ))

/-- Hybrid signer: `toyS` on the encoding `(_, δ) ↦ δ`, plus a dummy second component. -/
def hybS : Unit → Unit → Unit → Unit → Unit × ℕ → ProbComp (ℕ × Unit) :=
  fun pk sk _ _ q => do
    let σ ← toyS.sign pk sk (prepare (fun _ δ => δ) id q)
    return (σ, ())

/-- Stripping adversary: ask the hybrid oracle on `q₀` and present its first component. -/
def stripAdv (q₀ : Unit × ℕ) :
    Unit → OracleComp (StripSpec (Unit × ℕ) (ℕ × Unit) ℕ) ((Unit × ℕ) × ℕ) := fun _ => do
  let σ ← (StripSpec (Unit × ℕ) (ℕ × Unit) ℕ).query (.inr (.inl q₀))
  return (q₀, σ.1)

/-- With the hybrid encoding equal to the target encoding, stripping wins with probability `1`. -/
theorem strip_same_suite_wins (q₀ : Unit × ℕ) :
    stripAdvantage toyS (pure ((), ())) (fun _ _ => ()) hybS
      (prepare (fun _ δ => δ) id) (stripAdv q₀) = 1 := by
  rw [stripAdvantage]
  refine evalDist_true_eq_one fun b hb => ?_
  simp [stripExperiment, stripAdv, stripOracles, hybS, toyS, prepare,
    QueryLog.wasQueried_eq_decide_mem_map_fst] at hb
  simp [hb]

/-- No adversary finds a collision of an injective function. -/
theorem cr_id_zero (adv : ProbComp (ℕ × ℕ)) : crAdvantage (id : ℕ → ℕ) adv = 0 := by
  unfold crAdvantage crExperiment
  refine evalDist_true_eq_zero fun b hb => ?_
  rw [mem_support_bind_iff] at hb
  obtain ⟨⟨x, x'⟩, -, hb⟩ := hb
  simp only [support_pure, Set.mem_singleton_iff] at hb
  subst hb
  by_cases h : x = x' <;> simp [h]

/-- The collision finder of the same-suite stripping game has advantage `0`. -/
theorem strip_same_suite_cr :
    crAdvantage (id : ℕ → ℕ)
      (stripCollisionFinder toyS (pure ((), ())) (fun _ _ => ()) hybS (fun _ δ => δ) id
        (stripAdv ((), 0))) = 0 :=
  cr_id_zero _

/-- The reduction of the same-suite stripping game has EUF-CMA advantage `0`: it must forge on a
message it has queried. -/
theorem strip_same_suite_B (q₀ : Unit × ℕ) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
      (stripReduction toyS (pure ((), ())) (fun _ _ => ())
        (fun _ _ _ => (pure () : ProbComp Unit)) (prepare (fun _ δ => δ) id)
        (fun _ _ _ _ σ => (pure (σ, ()) : ProbComp (ℕ × Unit))) (prepare (fun _ δ => δ) id)
        (stripAdv q₀)) = 0 := by
  rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.probComp_evalDist,
    stripReductionExperiment_eq toyS (pure ((), ())) (fun _ _ => ()) hybS _ _ _ _
      (fun _ _ _ _ _ => by simp [hybS])]
  refine evalDist_true_eq_zero fun b hb => ?_
  simp [stripRun, stripAdv, stripOracles, hybS, toyS, prepare] at hb
  simp [hb]

/-- **`hdisj` is load-bearing in `stripAdvantage_le` (`prop:strip`).** Without disjoint hybrid and
target encodings, the conclusion of `stripAdvantage_le` is false. -/
theorem strip_needs_hdisj :
    ¬ (stripAdvantage toyS (pure ((), ())) (fun _ _ => ()) hybS
        (prepare (fun _ δ => δ) id) (stripAdv ((), 0)) ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (stripReduction toyS (pure ((), ())) (fun _ _ => ())
            (fun _ _ _ => (pure () : ProbComp Unit)) (prepare (fun _ δ => δ) id)
            (fun _ _ _ _ σ => (pure (σ, ()) : ProbComp (ℕ × Unit))) (prepare (fun _ δ => δ) id)
            (stripAdv ((), 0))) +
        crAdvantage (id : ℕ → ℕ)
          (stripCollisionFinder toyS (pure ((), ())) (fun _ _ => ()) hybS (fun _ δ => δ) id
            (stripAdv ((), 0)))) := by
  rw [strip_same_suite_wins, strip_same_suite_B, strip_same_suite_cr]
  simp

/-! ### `prop:suf` (a): `SignsDeterministically` is load-bearing in `strongUnforgeableAdvantage_le`
-/

/-- A `Bool` computation that can return `true` returns it with positive probability. -/
theorem evalDist_true_pos {mx : ProbComp Bool} (h : true ∈ support mx) : 0 < 𝒟[mx] {true} := by
  have h0 := (OracleComp.prEvent_pos_iff mx (fun x => x = true)).2 ⟨true, h, rfl⟩
  rwa [prEvent_eq_evalDist_of_discrete] at h0

/-- Randomised toy `sig₁`: a uniform bit as signature, accepting everything. -/
def toyR₁ : SignatureAlg ProbComp ℕ Unit Unit Bool where
  keygen := pure ((), ())
  sign _ _ _ := $ᵗ Bool
  verify _ _ _ := pure true

/-- Randomised toy `sig₂`: a uniform bit as signature, accepting everything. -/
def toyR₂ : SignatureAlg ProbComp (ℕ × ℕ) Unit Unit Bool where
  keygen := pure ((), ())
  sign _ _ _ := $ᵗ Bool
  verify _ _ _ := pure true

/-- An injective encoding `(_, δ) ↦ δ`. -/
def encU : Unit → ℕ → ℕ := fun _ δ => δ

/-- The mix-and-match adversary against the randomised toys has positive SUF-CMA advantage. -/
theorem mm_pos : 0 < SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
    (mixAndMatchAdversary toyR₁ toyR₂ encU (id : ℕ → ℕ) 0 ((), 0)) := by
  rw [SignatureAlg.strongUnforgeableAdvantage, ProbCompRuntime.probComp_evalDist]
  apply evalDist_true_pos
  simp only [SignatureAlg.strongUnforgeableExperiment, run_mixAndMatchAdversary]
  simp [composite, toyR₁, toyR₂, SignatureAlg.signingLogContains]

/-- `B₁` never wins SUF-CMA against the randomised toy `sig₁`: its forgery is logged. -/
theorem mm_B₁ : SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
    (strongReduction₁ toyR₁ toyR₂ encU (id : ℕ → ℕ) 0
      (mixAndMatchAdversary toyR₁ toyR₂ encU (id : ℕ → ℕ) 0 ((), 0))) = 0 := by
  rw [SignatureAlg.strongUnforgeableAdvantage, ProbCompRuntime.probComp_evalDist,
    strongExperiment₁_eq]
  refine evalDist_true_eq_zero fun b hb => ?_
  simp only [compositeRun, run_mixAndMatchAdversary] at hb
  simp [toyR₁, toyR₂, composite, proj₁, SignatureAlg.signingLogContains] at hb
  simp_all

/-- `B₂` never wins SUF-CMA against the randomised toy `sig₂`: its forgery is logged. -/
theorem mm_B₂ : SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
    (strongReduction₂ toyR₁ toyR₂ encU (id : ℕ → ℕ) 0
      (mixAndMatchAdversary toyR₁ toyR₂ encU (id : ℕ → ℕ) 0 ((), 0))) = 0 := by
  rw [SignatureAlg.strongUnforgeableAdvantage, ProbCompRuntime.probComp_evalDist,
    evalDist_strongExperiment₂_eq]
  refine evalDist_true_eq_zero fun b hb => ?_
  simp only [compositeRun, run_mixAndMatchAdversary] at hb
  simp [toyR₁, toyR₂, composite, proj₂, SignatureAlg.signingLogContains] at hb
  simp_all

/-- The collision finder against the injective hash `id` has advantage `0`. -/
theorem mm_cr : crAdvantage (id : ℕ → ℕ) (collisionFinder toyR₁ toyR₂ encU (id : ℕ → ℕ) 0
    (mixAndMatchAdversary toyR₁ toyR₂ encU (id : ℕ → ℕ) 0 ((), 0)).main) = 0 :=
  cr_id_zero _

/-- **`SignsDeterministically` is load-bearing in `strongUnforgeableAdvantage_le`
(`prop:suf` (a)).** With randomised `sig₁`, the conclusion of `strongUnforgeableAdvantage_le` is
false. -/
theorem suf_needs_hdet :
    ¬ (SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
        (mixAndMatchAdversary toyR₁ toyR₂ encU (id : ℕ → ℕ) 0 ((), 0)) ≤
      SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
          (strongReduction₁ toyR₁ toyR₂ encU (id : ℕ → ℕ) 0
            (mixAndMatchAdversary toyR₁ toyR₂ encU (id : ℕ → ℕ) 0 ((), 0))) +
        SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
          (strongReduction₂ toyR₁ toyR₂ encU (id : ℕ → ℕ) 0
            (mixAndMatchAdversary toyR₁ toyR₂ encU (id : ℕ → ℕ) 0 ((), 0))) +
        crAdvantage (id : ℕ → ℕ) (collisionFinder toyR₁ toyR₂ encU (id : ℕ → ℕ) 0
          (mixAndMatchAdversary toyR₁ toyR₂ encU (id : ℕ → ℕ) 0 ((), 0)).main)) := by
  intro h
  rw [mm_B₁, mm_B₂, mm_cr] at h
  simp at h
  exact mm_pos.ne' h

end CompositeSanity

end LeanRecords
