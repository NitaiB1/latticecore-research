/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import LeanRecords.Rfc10073.NonSeparability

/-!
# RFC 10073 `MLDSA65-Ed25519-SHA512` with the RFC's component order (ML-DSA first)

Paper 2, result 2 (referee report `rfc10073-referee.md`, item S3). The abstract scheme `scheme` of
`Rfc10073/Unforgeability.lean` is paper 1's `Composite.composite`, whose keys and signatures are
pairs `(Ed25519, ML-DSA)`. RFC 10073 orders ML-DSA first: KeyGen, Sign and Verify (§§3.1–3.3) run
ML-DSA before the traditional component, and keys and signatures are `(mldsa, trad)` (§4). The
lemmas `evalDist_scheme_keygen/sign/verify` show only that the **sampling** order is irrelevant;
this file handles the **pair** order.

* `swapScheme S` swaps the two components of any pair-valued scheme (keys and signatures), and
  `schemeRfc = swapScheme scheme` is the RFC-ordered composite: it generates keys, signs and
  verifies in the RFC's order and returns `(pkML, pkEd)`, `(σML, σEd)`
  (`evalDist_rfcOrder_keygen`, `evalDist_rfcOrder_sign`, `evalDist_rfcOrder_verify`).
* **EUF-CMA** (referee ref7's lemmas, moved from `drafts/scratch_ref7.lean`): every adversary
  against `swapScheme S` maps to one against `S` with **equal** advantage
  (`unforgeableAdvantage_swapAdv`), so Theorem A holds for the RFC-ordered pairs
  (`rfcOrder_unforgeableAdvantage_le`).
* **Non-separability** (the analogue the referee did not mechanise): the wNS/sNS advantage is
  unchanged when the scheme's pairs and the extraction `ext` are swapped together, in both
  directions (`wnsAdvantage_swapNSAdv`, `wnsAdvantage_unswapNSAdv`). Hence Theorems B1, B2, C′
  and D1 (`rfcOrder_wnsAdvantage_ed25519_le`, `rfcOrder_wnsAdvantage_mldsa_le`,
  `rfcOrder_snsAdvantage_ed25519_guarded_le`, `rfcOrder_snsAdvantage_mldsa_le_of_refuses`) and
  the attacks of Theorems C and D2 (`rfcOrder_one_sub_le_snsAdvantage_stripEd`,
  `rfcOrder_one_sub_le_snsAdvantage_stripML`) hold for the RFC-ordered pairs.

The wire format (`serializeSig`, `serializePk`) is still not tied to the abstract scheme:
component signatures and keys are abstract types (referee item I4).
-/

open OracleSpec OracleComp ENNReal CollisionResistance

namespace LeanRecords

namespace Rfc10073

open Composite

/-! ## Swapping the components of a pair-valued scheme -/

section swap

variable {Q A B C D E F : Type}

/-- Swap the two components of a pair-valued scheme (keys and signatures). Applied to
`scheme mldsa ed sha512` this gives keys `(pkML, pkEd)` and signatures `(σML, σEd)`, the RFC's
order. -/
def swapScheme (S : SignatureAlg ProbComp Q (A × B) (C × D) (E × F)) :
    SignatureAlg ProbComp Q (B × A) (D × C) (F × E) where
  keygen := (fun ks => (ks.1.swap, ks.2.swap)) <$> S.keygen
  sign pk sk q := Prod.swap <$> S.sign pk.swap sk.swap q
  verify pk q σ := S.verify pk.swap q σ.swap

/-- Answer a signing query with pairs in one order using an oracle with pairs in the other order,
swapping the answer; uniform-coin queries are forwarded. -/
def swapHandler : QueryImpl (unifSpec + (Q →ₒ (F × E))) (OracleComp (unifSpec + (Q →ₒ (E × F))))
  where
  toFun
  | .inl n => liftM ((unifSpec + (Q →ₒ (E × F))).query (.inl n))
  | .inr q => Prod.swap <$> liftM ((unifSpec + (Q →ₒ (E × F))).query (.inr q))

/-- The EUF-CMA adversary against `S` built from one against `swapScheme S`: swap the public key,
run the adversary with the signing answers swapped, and swap the output signature back. -/
def swapAdv (S : SignatureAlg ProbComp Q (A × B) (C × D) (E × F))
    (Adv : (swapScheme S).UnforgeableAdversary) : S.UnforgeableAdversary where
  main pk := do
    let r ← simulateQ swapHandler (Adv.main pk.swap)
    return (r.1, r.2.swap)

/-- A log entry with its signature pair swapped. -/
def swapEntry (e : (_ : Q) × (F × E)) : (_ : Q) × (E × F) := ⟨e.1, e.2.swap⟩

/-- Simulation: running a `swapHandler`-translated computation against the signing oracle of `S`
is running it against the signing oracle of `swapScheme S`, with the log entries swapped. -/
theorem run_simulateQ_swapHandler (S : SignatureAlg ProbComp Q (A × B) (C × D) (E × F))
    (pk : A × B) (sk : C × D) {α : Type} (oa : OracleComp (unifSpec + (Q →ₒ (F × E))) α) :
    (simulateQ (unifSpec.passthrough + S.signingOracle pk sk) (simulateQ swapHandler oa)).run =
      Prod.map id (List.map swapEntry) <$>
        (swapScheme S).runWithSigningOracle pk.swap sk.swap oa := by
  rw [← QueryImpl.simulateQ_compose, SignatureAlg.runWithSigningOracle_def]
  refine QueryImpl.run_simulateQ_map_log _ _ _ (fun t => ?_) oa
  rcases t with n | x
  · simp [swapHandler]
  · simp [swapHandler, swapScheme, SignatureAlg.signingOracle, swapEntry]

/-- The run of `swapAdv S Adv` is the run of `Adv` against `swapScheme S`, swapped. -/
theorem runWithSigningOracle_swapAdv (S : SignatureAlg ProbComp Q (A × B) (C × D) (E × F))
    (Adv : (swapScheme S).UnforgeableAdversary) (pk : A × B) (sk : C × D) :
    S.runWithSigningOracle pk sk ((swapAdv S Adv).main pk) =
      (fun x => ((x.1.1, x.1.2.swap), x.2.map swapEntry)) <$>
        (swapScheme S).runWithSigningOracle pk.swap sk.swap (Adv.main pk.swap) := by
  have h := run_simulateQ_swapHandler S pk sk (Adv.main pk.swap)
  rw [SignatureAlg.runWithSigningOracle_def] at h
  simp only [SignatureAlg.runWithSigningOracle_def, swapAdv, simulateQ_bind, WriterT.run_bind', h]
  simp [map_eq_bind_pure_comp, Prod.map]

/-- Swapping the signatures in a log does not change which messages were queried. -/
theorem wasQueried_map_swapEntry [DecidableEq Q] (log : QueryLog (Q →ₒ (F × E))) (m : Q) :
    QueryLog.wasQueried (spec := Q →ₒ (E × F)) (log.map swapEntry) m =
      QueryLog.wasQueried log m := by
  rw [QueryLog.wasQueried_eq_decide_mem_map_fst, QueryLog.wasQueried_eq_decide_mem_map_fst,
    List.map_map]
  rfl

/-- **The component order of the abstract pairs is immaterial for EUF-CMA** (referee ref7): the
adversary `swapAdv S Adv` against `S` has exactly the advantage of `Adv` against
`swapScheme S`. -/
theorem unforgeableAdvantage_swapAdv (S : SignatureAlg ProbComp Q (A × B) (C × D) (E × F))
    (Adv : (swapScheme S).UnforgeableAdversary) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp (swapAdv S Adv) =
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp Adv := by
  classical
  unfold SignatureAlg.unforgeableAdvantage SignatureAlg.unforgeableExperiment
  congr 1
  simp [runWithSigningOracle_swapAdv, swapScheme, wasQueried_map_swapEntry]

/-- The non-separability adversary against `S` built from one against `swapScheme S`: swap the
public key and run the adversary with the signing answers swapped. Its stand-alone output is
unchanged. -/
def swapNSAdv (S : SignatureAlg ProbComp Q (A × B) (C × D) (E × F)) {X Sτ : Type}
    (Adv : NSAdversary (swapScheme S) X Sτ) : NSAdversary S X Sτ where
  main pk := simulateQ swapHandler (Adv.main pk.swap)

/-- The run of `swapNSAdv S Adv` is the run of `Adv` against `swapScheme S`, with the log
swapped. -/
theorem runWithSigningOracle_swapNSAdv (S : SignatureAlg ProbComp Q (A × B) (C × D) (E × F))
    {X Sτ : Type} (Adv : NSAdversary (swapScheme S) X Sτ) (pk : A × B) (sk : C × D) :
    S.runWithSigningOracle pk sk ((swapNSAdv S Adv).main pk) =
      (fun x => (x.1, x.2.map swapEntry)) <$>
        (swapScheme S).runWithSigningOracle pk.swap sk.swap (Adv.main pk.swap) := by
  rw [SignatureAlg.runWithSigningOracle_def, swapNSAdv, run_simulateQ_swapHandler]
  rfl

/-- **The component order is immaterial for wNS** (from the swapped scheme to the original):
`swapNSAdv S Adv` against `S` with the extraction `ext ∘ swap` has exactly the wNS advantage of
`Adv` against `swapScheme S` with the extraction `ext`, for every stand-alone verifier and every
recognizer. -/
theorem wnsAdvantage_swapNSAdv (S : SignatureAlg ProbComp Q (A × B) (C × D) (E × F))
    {X Sτ PKτ : Type} (ext : B × A → PKτ) (ver : PKτ → X → Sτ → ProbComp Bool) (R : X → Bool)
    (Adv : NSAdversary (swapScheme S) X Sτ) :
    wnsAdvantage S (fun pk => ext pk.swap) ver R (swapNSAdv S Adv) =
      wnsAdvantage (swapScheme S) ext ver R Adv := by
  unfold wnsAdvantage wnsExperiment
  simp only [runWithSigningOracle_swapNSAdv, bind_map_left]
  simp only [swapScheme, bind_map_left]

/-- `wnsAdvantage_swapNSAdv` for sNS. -/
theorem snsAdvantage_swapNSAdv (S : SignatureAlg ProbComp Q (A × B) (C × D) (E × F))
    {X Sτ PKτ : Type} (ext : B × A → PKτ) (ver : PKτ → X → Sτ → ProbComp Bool)
    (Adv : NSAdversary (swapScheme S) X Sτ) :
    snsAdvantage S (fun pk => ext pk.swap) ver (swapNSAdv S Adv) =
      snsAdvantage (swapScheme S) ext ver Adv :=
  wnsAdvantage_swapNSAdv S ext ver _ Adv

/-- The non-separability adversary against `swapScheme S` built from one against `S` (the
converse of `swapNSAdv`). -/
def unswapNSAdv (S : SignatureAlg ProbComp Q (A × B) (C × D) (E × F)) {X Sτ : Type}
    (Adv : NSAdversary S X Sτ) : NSAdversary (swapScheme S) X Sτ where
  main pk := simulateQ swapHandler (Adv.main pk.swap)

/-- Simulation for `unswapNSAdv`: running a `swapHandler`-translated computation against the
signing oracle of `swapScheme S` is running it against the signing oracle of `S`, with the log
entries swapped. -/
theorem run_simulateQ_unswapHandler (S : SignatureAlg ProbComp Q (A × B) (C × D) (E × F))
    (pk : B × A) (sk : D × C) {α : Type} (oa : OracleComp (unifSpec + (Q →ₒ (E × F))) α) :
    (simulateQ (unifSpec.passthrough + (swapScheme S).signingOracle pk sk)
        (simulateQ swapHandler oa)).run =
      Prod.map id (List.map swapEntry) <$> S.runWithSigningOracle pk.swap sk.swap oa := by
  rw [← QueryImpl.simulateQ_compose, SignatureAlg.runWithSigningOracle_def]
  refine QueryImpl.run_simulateQ_map_log _ _ _ (fun t => ?_) oa
  rcases t with n | x
  · simp [swapHandler]
  · simp [swapHandler, swapScheme, SignatureAlg.signingOracle, swapEntry]

/-- **The component order is immaterial for wNS** (from the original scheme to the swapped one):
`unswapNSAdv S Adv` against `swapScheme S` with the extraction `ext` has exactly the wNS advantage
of `Adv` against `S` with the extraction `ext ∘ swap`. -/
theorem wnsAdvantage_unswapNSAdv (S : SignatureAlg ProbComp Q (A × B) (C × D) (E × F))
    {X Sτ PKτ : Type} (ext : B × A → PKτ) (ver : PKτ → X → Sτ → ProbComp Bool) (R : X → Bool)
    (Adv : NSAdversary S X Sτ) :
    wnsAdvantage (swapScheme S) ext ver R (unswapNSAdv S Adv) =
      wnsAdvantage S (fun pk => ext pk.swap) ver R Adv := by
  unfold wnsAdvantage wnsExperiment
  simp only [SignatureAlg.runWithSigningOracle_def, unswapNSAdv, run_simulateQ_unswapHandler]
  simp [swapScheme, bind_map_left]

/-- `wnsAdvantage_unswapNSAdv` for sNS. -/
theorem snsAdvantage_unswapNSAdv (S : SignatureAlg ProbComp Q (A × B) (C × D) (E × F))
    {X Sτ PKτ : Type} (ext : B × A → PKτ) (ver : PKτ → X → Sτ → ProbComp Bool)
    (Adv : NSAdversary S X Sτ) :
    snsAdvantage (swapScheme S) ext ver (unswapNSAdv S Adv) =
      snsAdvantage S (fun pk => ext pk.swap) ver Adv :=
  wnsAdvantage_unswapNSAdv S ext ver _ Adv

end swap

/-! ## The RFC-ordered composite -/

section rfcOrder

variable {PKm SKm Sm PKe SKe Se : Type}
  (mldsa : SignatureAlg ProbComp (Bytes × Ctx) PKm SKm Sm)
  (ed : SignatureAlg ProbComp Bytes PKe SKe Se) (sha512 : Bytes → Digest)

/-- **RFC 10073 `MLDSA65-Ed25519-SHA512` with the RFC's component order**: keys `(pkML, pkEd)`,
`(skML, skEd)` and signatures `(σML, σEd)` (RFC 10073 §4: ML-DSA first). -/
abbrev schemeRfc : SignatureAlg ProbComp (Ctx × Bytes) (PKm × PKe) (SKm × SKe) (Sm × Se) :=
  swapScheme (scheme mldsa ed sha512)

/-- RFC 10073 §3.1 (KeyGen) in the RFC's order and with the RFC's pair order: ML-DSA key
generation, then Ed25519, returning `((pkML, pkEd), (skML, skEd))`. -/
theorem evalDist_rfcOrder_keygen [MeasurableSpace PKe] [MeasurableSpace PKm] [MeasurableSpace SKe]
    [MeasurableSpace SKm] :
    𝒟[(schemeRfc mldsa ed sha512).keygen] = 𝒟[do
      let ksm ← mldsa.keygen
      let kse ← ed.keygen
      return ((ksm.1, kse.1), (ksm.2, kse.2))] := by
  simp only [schemeRfc, swapScheme, composite, map_bind, map_pure, Prod.swap_prod_mk]
  exact OracleComp.evalDist_bind_bind_swap _ _ _

/-- The RFC-ordered signer, literally: the abstract signer with the output pair swapped. -/
theorem schemeRfc_sign (pk : PKm × PKe) (sk : SKm × SKe) (ctx : Ctx) (M : Bytes) :
    (schemeRfc mldsa ed sha512).sign pk sk (ctx, M) = Prod.swap <$> (do
      let σe ← ed.sign pk.2 sk.2 (mPrime ctx (sha512 M))
      let σm ← mldsa.sign pk.1 sk.1 (mPrime ctx (sha512 M), labelCtx)
      return (σe, σm)) := rfl

/-- RFC 10073 §3.2 (Sign) in the RFC's order and with the RFC's pair order (referee ref7): ML-DSA
signs `(M', Label)` (step 4), then Ed25519 signs `M'` (step 5), returning `(σML, σEd)`. -/
theorem evalDist_rfcOrder_sign [MeasurableSpace Se] [MeasurableSpace Sm] (pk : PKm × PKe)
    (sk : SKm × SKe) (ctx : Ctx) (M : Bytes) :
    𝒟[(schemeRfc mldsa ed sha512).sign pk sk (ctx, M)] = 𝒟[do
      let σm ← mldsa.sign pk.1 sk.1 (mPrime ctx (sha512 M), labelCtx)
      let σe ← ed.sign pk.2 sk.2 (mPrime ctx (sha512 M))
      return (σm, σe)] := by
  simp only [schemeRfc, swapScheme, scheme_sign, map_bind, map_pure, Prod.swap_prod_mk,
    Prod.fst_swap, Prod.snd_swap]
  exact OracleComp.evalDist_bind_bind_swap _ _ _

/-- The RFC-ordered verifier, literally: both components verify `M'`, ML-DSA with context
`Label`, on the RFC-ordered key and signature pairs. -/
theorem schemeRfc_verify (pk : PKm × PKe) (ctx : Ctx) (M : Bytes) (σ : Sm × Se) :
    (schemeRfc mldsa ed sha512).verify pk (ctx, M) σ = (do
      let ve ← ed.verify pk.2 (mPrime ctx (sha512 M)) σ.2
      let vm ← mldsa.verify pk.1 (mPrime ctx (sha512 M), labelCtx) σ.1
      return (ve && vm)) := rfl

/-- RFC 10073 §3.3 (Verify) in the RFC's order and with the RFC's pair order: ML-DSA (step 4)
before Ed25519 (step 5). -/
theorem evalDist_rfcOrder_verify (pk : PKm × PKe) (ctx : Ctx) (M : Bytes) (σ : Sm × Se) :
    𝒟[(schemeRfc mldsa ed sha512).verify pk (ctx, M) σ] = 𝒟[do
      let vm ← mldsa.verify pk.1 (mPrime ctx (sha512 M), labelCtx) σ.1
      let ve ← ed.verify pk.2 (mPrime ctx (sha512 M)) σ.2
      return (vm && ve)] := by
  rw [schemeRfc_verify, OracleComp.evalDist_bind_bind_swap]
  simp only [Bool.and_comm]

/-- **Paper 2, result 2, Theorem A for the RFC-ordered pairs** (ML-DSA first; referee ref7): for
every classical EUF-CMA adversary `Adv` against `schemeRfc`,
`Adv(Adv) ≤ min(Adv_EUF(ML-DSA, ·), Adv_EUF(Ed25519, ·)) + Adv_CR(SHA-512, ·)` for the reductions
of `swapAdv Adv`. Via `unforgeableAdvantage_swapAdv` and `unforgeableAdvantage_le`. -/
theorem rfcOrder_unforgeableAdvantage_le (Adv : (schemeRfc mldsa ed sha512).UnforgeableAdversary) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp Adv ≤
      min (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (mldsaReduction mldsa ed sha512 (swapAdv _ Adv)))
        (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (edReduction mldsa ed sha512 (swapAdv _ Adv))) +
        crAdvantage sha512 (sha512CollisionFinder mldsa ed sha512 (swapAdv _ Adv)) := by
  rw [← unforgeableAdvantage_swapAdv]
  exact unforgeableAdvantage_le mldsa ed sha512 _

/-- **Theorem B1 (Ed25519 wNS, Prefix recognizer) for the RFC-ordered pairs**: the Ed25519 key is
the second component (`Prod.snd`). -/
theorem rfcOrder_wnsAdvantage_ed25519_le (A : NSAdversary (schemeRfc mldsa ed sha512) Bytes Se) :
    wnsAdvantage (schemeRfc mldsa ed sha512) Prod.snd ed.verify Rprefix A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (nsReductionEd mldsa ed sha512 (swapNSAdv _ A)) := by
  rw [← wnsAdvantage_swapNSAdv]
  exact wnsAdvantage_ed25519_le mldsa ed sha512 _

/-- **Theorem B2 (ML-DSA wNS, Prefix recognizer) for the RFC-ordered pairs**: the ML-DSA key is
the first component (`Prod.fst`). -/
theorem rfcOrder_wnsAdvantage_mldsa_le
    (A : NSAdversary (schemeRfc mldsa ed sha512) (Bytes × Ctx) Sm) :
    wnsAdvantage (schemeRfc mldsa ed sha512) Prod.fst mldsa.verify (fun x => Rprefix x.1) A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (nsReductionML mldsa ed sha512 (swapNSAdv _ A)) := by
  rw [← wnsAdvantage_swapNSAdv]
  exact wnsAdvantage_mldsa_le mldsa ed sha512 _

/-- **Theorem C′ for the RFC-ordered pairs** (sNS against the RFC 10073 §9.4 Prefix-guarded
Ed25519 verifier; by definition this is wNS with the Prefix recognizer). -/
theorem rfcOrder_snsAdvantage_ed25519_guarded_le
    (A : NSAdversary (schemeRfc mldsa ed sha512) Bytes Se) :
    snsAdvantage (schemeRfc mldsa ed sha512) Prod.snd (guardVerify Rprefix ed.verify) A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (nsReductionEd mldsa ed sha512 (swapNSAdv _ A)) := by
  rw [← snsAdvantage_swapNSAdv]
  exact snsAdvantage_ed25519_guarded_le mldsa ed sha512 _

/-- **Theorem D1 for the RFC-ordered pairs** (sNS against an ML-DSA verifier whose
accepted-context set refuses the Label; by definition this is wNS with the refused contexts as
recognizer). -/
theorem rfcOrder_snsAdvantage_mldsa_le_of_refuses (accepts : Ctx → Bool)
    (hacc : accepts labelCtx = false)
    (A : NSAdversary (schemeRfc mldsa ed sha512) (Bytes × Ctx) Sm) :
    snsAdvantage (schemeRfc mldsa ed sha512) Prod.fst (policyVerify accepts mldsa.verify) A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (nsReductionML mldsa ed sha512 (swapNSAdv _ A)) := by
  rw [← snsAdvantage_swapNSAdv]
  exact snsAdvantage_mldsa_le_of_refuses mldsa ed sha512 accepts hacc _

/-- The Ed25519 stripping attack against the RFC-ordered composite (one composite signing query,
output the Ed25519 half). -/
abbrev stripEdRfc : NSAdversary (schemeRfc mldsa ed sha512) Bytes Se :=
  unswapNSAdv _ (stripEd mldsa ed sha512)

/-- The ML-DSA stripping attack against the RFC-ordered composite (one composite signing query,
output the ML-DSA half on `(M', Label)`). -/
abbrev stripMLRfc : NSAdversary (schemeRfc mldsa ed sha512) (Bytes × Ctx) Sm :=
  unswapNSAdv _ (stripML mldsa ed sha512)

/-- **Theorem C for the RFC-ordered pairs**: against plain RFC 8032 verifiers, if Ed25519 has
completeness error `δ`, the stripping attack wins Ed25519 sNS with probability at least `1 - δ`
(`1` for the idealised perfectly complete Ed25519). -/
theorem rfcOrder_one_sub_le_snsAdvantage_stripEd {δ : ℝ≥0∞}
    (hed : ed.Complete ProbCompRuntime.probComp δ) :
    1 - δ ≤ snsAdvantage (schemeRfc mldsa ed sha512) Prod.snd ed.verify
      (stripEdRfc mldsa ed sha512) := by
  rw [snsAdvantage_unswapNSAdv]
  exact one_sub_le_snsAdvantage_stripEd mldsa ed sha512 hed

/-- **Theorem D2 for the RFC-ordered pairs**: if the stand-alone ML-DSA verifier accepts the Label
as a context and ML-DSA has completeness error `δ`, the stripping attack wins ML-DSA sNS with
probability at least `1 - δ`. -/
theorem rfcOrder_one_sub_le_snsAdvantage_stripML (accepts : Ctx → Bool)
    (hacc : accepts labelCtx = true) {δ : ℝ≥0∞} (hml : mldsa.Complete ProbCompRuntime.probComp δ) :
    1 - δ ≤ snsAdvantage (schemeRfc mldsa ed sha512) Prod.fst (policyVerify accepts mldsa.verify)
      (stripMLRfc mldsa ed sha512) := by
  rw [snsAdvantage_unswapNSAdv]
  exact one_sub_le_snsAdvantage_stripML mldsa ed sha512 accepts hacc hml

end rfcOrder

end Rfc10073

end LeanRecords
