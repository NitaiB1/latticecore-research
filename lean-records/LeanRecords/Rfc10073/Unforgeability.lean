/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import LeanRecords.Rfc10073.Encoding

/-!
# RFC 10073 `MLDSA65-Ed25519-SHA512`: the scheme, correctness and EUF-CMA

Paper 2, result 2, Theorem A (spec §4.3). The RFC 10073 composite is paper 1's generic composite
`Composite.composite` instantiated with the exact message representative `mPrime`
(`Rfc10073/Encoding.lean`), the Label as the ML-DSA context, and abstract components:

* `ed : SignatureAlg ProbComp Bytes PKe SKe Se`, **pure RFC 8032 Ed25519** (no context, `dom2`
  empty), signing `M'` directly (RFC 10073 §3.2 step 5). Hypothesis H2 of the spec: Ed25519 is a
  stateless `ProbComp` signature scheme (no random oracle).
* `mldsa : SignatureAlg ProbComp (Bytes × Ctx) PKm SKm Sm`, **FIPS 204 ML-DSA-65 at its external
  interface** (Algorithms 2/3) over (message, context) pairs, so its EUF-CMA game is over pairs.
  RFC 10073 §3.2 step 4 signs `(M', Label)`. Hypothesis H1: ML-DSA is a stateless `ProbComp`
  signature scheme; FIPS 204's rejection loop and `rnd` failure are abstracted away.
* `sha512 : Bytes → Digest`, **SHA-512** as an unkeyed function with 64-byte outputs
  (hypothesis H3). Its collision resistance enters only through `crAdvantage sha512 C` for an
  explicit collision finder `C` (Rogaway's "human ignorance" reading).

The facts "Ed25519 is EUF-CMA", "ML-DSA is EUF-CMA over (message, context) pairs" and
"SHA-512 is collision resistant" (hypothesis H4) are **not** Lean hypotheses: the theorems bound
the composite advantage by the advantages of named reductions, for every instantiation.

**Component order.** `Composite.composite` puts Ed25519 first (paper 1's LC-H1), so abstract keys
and signatures are pairs `(Ed25519, ML-DSA)` and the abstract signer samples the Ed25519 half
first. RFC 10073 orders ML-DSA first on the wire (`serializeSig`, §4) and in its algorithms
(§§3.1–3.3). The two **sampling** orders give the same output distributions
(`evalDist_scheme_keygen`, `evalDist_scheme_sign`, `evalDist_scheme_verify`); these lemmas say
nothing about the **pair** order. The pair order is handled in `Rfc10073/RfcOrder.lean`:
`schemeRfc` (keys and signatures `(ML-DSA, Ed25519)`) has, for every adversary, an adversary
against `scheme` with equal EUF-CMA advantage (`unforgeableAdvantage_swapAdv`), so Theorem A holds
for it (`rfcOrder_unforgeableAdvantage_le`), and likewise for the non-separability games
(`wnsAdvantage_swapNSAdv`, `wnsAdvantage_unswapNSAdv`).
Adversaries are classical (VCVio `OracleComp` with classical signing oracles).

**Completeness.** `perfectlyComplete_scheme` assumes perfectly complete components. For ML-DSA this
is an idealisation: a finite `ProbComp` model of FIPS 204 signing must cap its rejection loop, so it
rejects honest signatures with a small probability `δ` (paper 1's referee item S1). The
`δ`-version is `complete_scheme` (completeness error `δe + δm`).
-/

open OracleSpec OracleComp ENNReal CollisionResistance

namespace LeanRecords

namespace Rfc10073

open Composite

variable {PKm SKm Sm PKe SKe Se : Type}

/-- **The RFC 10073 composite `MLDSA65-Ed25519-SHA512`** on application messages `(ctx, M)`:
`M' = mPrime ctx (sha512 M)`, Ed25519 signs `M'`, ML-DSA signs `M'` with context `Label`, and
verification accepts iff both accept. -/
abbrev scheme (mldsa : SignatureAlg ProbComp (Bytes × Ctx) PKm SKm Sm)
    (ed : SignatureAlg ProbComp Bytes PKe SKe Se) (sha512 : Bytes → Digest) :
    SignatureAlg ProbComp (Ctx × Bytes) (PKe × PKm) (SKe × SKm) (Se × Sm) :=
  composite ed mldsa mPrime sha512 labelCtx

variable (mldsa : SignatureAlg ProbComp (Bytes × Ctx) PKm SKm Sm)
  (ed : SignatureAlg ProbComp Bytes PKe SKe Se) (sha512 : Bytes → Digest)

/-- RFC 10073 §3.2 (Sign), literally: compute `M'`, sign it with Ed25519 (step 5) and sign
`(M', Label)` with ML-DSA (step 4). -/
theorem scheme_sign (pk : PKe × PKm) (sk : SKe × SKm) (ctx : Ctx) (M : Bytes) :
    (scheme mldsa ed sha512).sign pk sk (ctx, M) = (do
      let σe ← ed.sign pk.1 sk.1 (mPrime ctx (sha512 M))
      let σm ← mldsa.sign pk.2 sk.2 (mPrime ctx (sha512 M), labelCtx)
      return (σe, σm)) := rfl

/-- RFC 10073 §3.3 (Verify), literally: both components verify `M'`, ML-DSA with context
`Label`. -/
theorem scheme_verify (pk : PKe × PKm) (ctx : Ctx) (M : Bytes) (σ : Se × Sm) :
    (scheme mldsa ed sha512).verify pk (ctx, M) σ = (do
      let ve ← ed.verify pk.1 (mPrime ctx (sha512 M)) σ.1
      let vm ← mldsa.verify pk.2 (mPrime ctx (sha512 M), labelCtx) σ.2
      return (ve && vm)) := rfl

/-- RFC 10073 §3.1 (KeyGen) in the RFC's order: ML-DSA key generation, then Ed25519. -/
theorem evalDist_scheme_keygen [MeasurableSpace PKe] [MeasurableSpace PKm] [MeasurableSpace SKe]
    [MeasurableSpace SKm] :
    𝒟[(scheme mldsa ed sha512).keygen] = 𝒟[do
      let ksm ← mldsa.keygen
      let kse ← ed.keygen
      return ((kse.1, ksm.1), (kse.2, ksm.2))] :=
  OracleComp.evalDist_bind_bind_swap ed.keygen mldsa.keygen _

/-- RFC 10073 §3.2 (Sign) in the RFC's order: ML-DSA (step 4) before Ed25519 (step 5). -/
theorem evalDist_scheme_sign [MeasurableSpace Se] [MeasurableSpace Sm] (pk : PKe × PKm)
    (sk : SKe × SKm) (ctx : Ctx) (M : Bytes) :
    𝒟[(scheme mldsa ed sha512).sign pk sk (ctx, M)] = 𝒟[do
      let σm ← mldsa.sign pk.2 sk.2 (mPrime ctx (sha512 M), labelCtx)
      let σe ← ed.sign pk.1 sk.1 (mPrime ctx (sha512 M))
      return (σe, σm)] :=
  OracleComp.evalDist_bind_bind_swap _ _ _

/-- RFC 10073 §3.3 (Verify) in the RFC's order: ML-DSA (step 4) before Ed25519 (step 5). -/
theorem evalDist_scheme_verify (pk : PKe × PKm) (ctx : Ctx) (M : Bytes) (σ : Se × Sm) :
    𝒟[(scheme mldsa ed sha512).verify pk (ctx, M) σ] = 𝒟[do
      let vm ← mldsa.verify pk.2 (mPrime ctx (sha512 M), labelCtx) σ.2
      let ve ← ed.verify pk.1 (mPrime ctx (sha512 M)) σ.1
      return (vm && ve)] := by
  rw [scheme_verify, OracleComp.evalDist_bind_bind_swap]
  simp only [Bool.and_comm]

/-! ## Theorem A: EUF-CMA if either component is EUF-CMA (plus CR of SHA-512) -/

/-- The EUF-CMA forger against Ed25519 built from a forger against the composite (paper 1's
`Composite.reduction₁`): it samples ML-DSA keys, answers each composite query with one Ed25519
oracle query on `M'` and one self-made ML-DSA signature, and outputs `(M'*, σe*)`. -/
abbrev edReduction (A : (scheme mldsa ed sha512).UnforgeableAdversary) : ed.UnforgeableAdversary :=
  reduction₁ ed mldsa mPrime sha512 labelCtx A

/-- The EUF-CMA forger against ML-DSA (over (message, context) pairs) built from a forger against
the composite (paper 1's `Composite.reduction₂`). It only ever queries the context `Label`. -/
abbrev mldsaReduction (A : (scheme mldsa ed sha512).UnforgeableAdversary) :
    mldsa.UnforgeableAdversary :=
  reduction₂ ed mldsa mPrime sha512 labelCtx A

/-- The SHA-512 collision finder (paper 1's `Composite.collisionFinder`): it runs the forger
against the honest composite and returns a queried message `M_i ≠ M*` with the same context and
`SHA-512(M_i) = SHA-512(M*)`, if there is one. -/
abbrev sha512CollisionFinder (A : (scheme mldsa ed sha512).UnforgeableAdversary) :
    CRAdversary Bytes :=
  collisionFinder ed mldsa mPrime sha512 labelCtx A.main

/-- **Paper 2, result 2, Theorem A, via Ed25519.** For every classical EUF-CMA adversary `A`
against RFC 10073 `MLDSA65-Ed25519-SHA512`:
`Adv(A) ≤ Adv_EUF(Ed25519, edReduction A) + Adv_CR(SHA-512, sha512CollisionFinder A)`.
Instance of paper 1's `Composite.unforgeableAdvantage_le_left` with `mPrime_injective`. -/
theorem unforgeableAdvantage_le_ed25519 (A : (scheme mldsa ed sha512).UnforgeableAdversary) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp (edReduction mldsa ed sha512 A) +
        crAdvantage sha512 (sha512CollisionFinder mldsa ed sha512 A) :=
  unforgeableAdvantage_le_left ed mldsa mPrime sha512 labelCtx mPrime_injective A

/-- **Paper 2, result 2, Theorem A, via ML-DSA.** For every classical EUF-CMA adversary `A`
against RFC 10073 `MLDSA65-Ed25519-SHA512`:
`Adv(A) ≤ Adv_EUF(ML-DSA, mldsaReduction A) + Adv_CR(SHA-512, sha512CollisionFinder A)`, with
ML-DSA's EUF-CMA game over (message, context) pairs. Instance of paper 1's
`Composite.unforgeableAdvantage_le_right`. -/
theorem unforgeableAdvantage_le_mldsa (A : (scheme mldsa ed sha512).UnforgeableAdversary) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (mldsaReduction mldsa ed sha512 A) +
        crAdvantage sha512 (sha512CollisionFinder mldsa ed sha512 A) :=
  unforgeableAdvantage_le_right ed mldsa mPrime sha512 labelCtx mPrime_injective A

/-- **Paper 2, result 2, Theorem A, min form** (RFC 10073 §9.2.1): the conjunction of the two
bounds. -/
theorem unforgeableAdvantage_le (A : (scheme mldsa ed sha512).UnforgeableAdversary) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp A ≤
      min (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (mldsaReduction mldsa ed sha512 A))
        (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (edReduction mldsa ed sha512 A)) +
        crAdvantage sha512 (sha512CollisionFinder mldsa ed sha512 A) := by
  rw [← min_add_add_right]
  exact le_min (unforgeableAdvantage_le_mldsa mldsa ed sha512 A)
    (unforgeableAdvantage_le_ed25519 mldsa ed sha512 A)

/-! ## Correctness and non-vacuity -/

/-- **Correctness**: the RFC 10073 composite is perfectly complete if Ed25519 and ML-DSA are.
Perfect completeness of ML-DSA is an idealisation (no finite `ProbComp` model of FIPS 204 signing
with a capped rejection loop satisfies it); `complete_scheme` is the version with completeness
errors, of which this is the case `δe = δm = 0`. -/
theorem perfectlyComplete_scheme (hed : ed.PerfectlyComplete ProbCompRuntime.probComp)
    (hml : mldsa.PerfectlyComplete ProbCompRuntime.probComp) :
    (scheme mldsa ed sha512).PerfectlyComplete ProbCompRuntime.probComp :=
  perfectlyComplete_composite ed mldsa mPrime sha512 labelCtx hed hml

section completeness

variable {Γ M Δ E C PK₁ SK₁ S₁ PK₂ SK₂ S₂ : Type}

/-- Union bound through a bind, the first summand not depending on the bound value. -/
theorem evalDist_bind_le_const_add {α β : Type} [MeasurableSpace β] {s : Set β}
    (mx : ProbComp α) (f g : α → ProbComp β) (x : ProbComp β) (hs : MeasurableSet s)
    (h : ∀ a ∈ support mx, 𝒟[f a] s ≤ 𝒟[x] s + 𝒟[g a] s) :
    𝒟[mx >>= f] s ≤ 𝒟[x] s + 𝒟[mx >>= g] s := by
  have := evalDist_bind_apply_le_add_of_support mx f (fun _ => x) g hs h
  rwa [OracleComp.evalDist_bind_const] at this

/-- An honest signature of paper 1's composite is rejected with probability at most the sum of
the probabilities that an honest signature of each component is rejected (union bound). -/
theorem evalDist_honestReject_composite_le (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q : Γ × M) :
    𝒟[honestReject (composite sig₁ sig₂ enc H ctx) q] {true} ≤
      𝒟[honestReject sig₁ (prepare enc H q)] {true} +
        𝒟[honestReject sig₂ (prepare enc H q, ctx)] {true} := by
  have hs := measurableSet_singleton true
  simp only [honestReject, composite, bind_assoc, pure_bind]
  refine evalDist_bind_le_add_const _ _ _ _ hs fun ks₁ _ => ?_
  refine evalDist_bind_le_const_add _ _ _ _ hs fun ks₂ _ => ?_
  refine evalDist_bind_le_add_const _ _ _ _ hs fun σ₁ _ => ?_
  refine evalDist_bind_le_const_add _ _ _ _ hs fun σ₂ _ => ?_
  refine evalDist_bind_le_add_const _ _ _ _ hs fun v₁ _ => ?_
  cases v₁
  · simp only [Bool.false_and, Bool.not_false, evalDist_pure,
      MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_singleton true)]
    exact MeasureTheory.prob_le_one.trans le_self_add
  · simp

/-- **Correctness of paper 1's composite with completeness errors**: if `sig₁` and `sig₂` have
completeness errors `δ₁` and `δ₂` (VCVio's `SignatureAlg.Complete`, averaged over key generation;
`Composite.CompleteForAllKeys` implies it), the composite has completeness error at most
`δ₁ + δ₂`. -/
theorem complete_composite (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    {δ₁ δ₂ : ℝ≥0∞} (h₁ : sig₁.Complete ProbCompRuntime.probComp δ₁)
    (h₂ : sig₂.Complete ProbCompRuntime.probComp δ₂) :
    (composite sig₁ sig₂ enc H ctx).Complete ProbCompRuntime.probComp (δ₁ + δ₂) := by
  intro q
  rw [ProbCompRuntime.probComp_evalDist]
  set c : ProbComp Bool := (do
      let ks ← (composite sig₁ sig₂ enc H ctx).keygen
      let σ ← (composite sig₁ sig₂ enc H ctx).sign ks.1 ks.2 q
      (composite sig₁ sig₂ enc H ctx).verify ks.1 q σ) with hc
  show 1 - (δ₁ + δ₂) ≤ 𝒟[c] {true}
  have e : honestReject (composite sig₁ sig₂ enc H ctx) q = c >>= fun v => pure (!v) := by
    simp [honestReject, hc]
  have hrej : 𝒟[c] {false} ≤ δ₁ + δ₂ := by
    rw [← evalDist_bind_not_true, ← e]
    exact (evalDist_honestReject_composite_le sig₁ sig₂ enc H ctx q).trans
      (add_le_add (evalDist_honestReject_le h₁ _) (evalDist_honestReject_le h₂ _))
  have hsum := evalDist_true_add_false c
  rw [ENNReal.eq_sub_of_add_eq (MeasureTheory.measure_ne_top _ _) hsum]
  exact tsub_le_tsub_left hrej 1

end completeness

/-- **Correctness with completeness errors** (paper 2, result 2): if Ed25519 has completeness
error `δe` and ML-DSA has completeness error `δm` (VCVio's `SignatureAlg.Complete`), the RFC 10073
composite has completeness error at most `δe + δm`. With `δe = δm = 0` this is
`perfectlyComplete_scheme`. -/
theorem complete_scheme {δe δm : ℝ≥0∞} (hed : ed.Complete ProbCompRuntime.probComp δe)
    (hml : mldsa.Complete ProbCompRuntime.probComp δm) :
    (scheme mldsa ed sha512).Complete ProbCompRuntime.probComp (δe + δm) :=
  complete_composite ed mldsa mPrime sha512 labelCtx hed hml

/-- Non-vacuity of the EUF-CMA game: replaying a composite signature on a queried message never
wins. -/
theorem unforgeableAdvantage_replay (q₀ : Ctx × Bytes) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
      (replayAdversary ed mldsa mPrime sha512 labelCtx q₀).toUnforgeableAdversary = 0 :=
  unforgeableAdvantage_replayAdversary ed mldsa mPrime sha512 labelCtx q₀

/-- Non-vacuity of the EUF-CMA game: it can be won. If both components accept every signature, a
forger that makes no query wins with probability one. -/
theorem unforgeableAdvantage_trivial (q₀ : Ctx × Bytes) (σ₀ : Se × Sm)
    (hve : ∀ pk x σ, ed.verify pk x σ = pure true)
    (hvm : ∀ pk y σ, mldsa.verify pk y σ = pure true) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
      (trivialForger ed mldsa mPrime sha512 labelCtx q₀ σ₀) = 1 :=
  unforgeableAdvantage_trivialForger ed mldsa mPrime sha512 labelCtx q₀ σ₀ hve hvm

end Rfc10073

end LeanRecords
