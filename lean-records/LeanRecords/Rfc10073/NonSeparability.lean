/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import LeanRecords.Rfc10073.Unforgeability

/-!
# RFC 10073 `MLDSA65-Ed25519-SHA512`: weak and strong non-separability

Paper 2, result 2, Theorems B, C, C′ and D (spec §§4.4–4.7).

## Games

`wnsExperiment C ext ver R A` is Janneck's `τ-wNS_{C,R}` game (ePrint 2025/1844, Def. 17 and
Fig. 8; BHMS17, Fig. 5, with classical adversaries and classical oracles): the adversary gets the
combined public key, uniform coins and the combined signing oracle (no component signing oracle,
so no key reuse; hypothesis H8), and outputs a stand-alone `(x*, σ*)` for component `τ`; it wins
iff the recognizer `R` does not flag `x*` and the stand-alone verifier `ver` accepts under
`ext pk` (Janneck's `C.ExtPK(pk, τ)`). `snsAdvantage` is Janneck's `τ-sNS_C` (no recognizer). The
stand-alone verifier is an explicit parameter, so it can be the plain verifier, the RFC 10073 §9.4
Prefix-guarded Ed25519 verifier (`guardVerify Rprefix`), or an ML-DSA verifier restricted to an
accepted-context set (`policyVerify accepts`).

**sNS against a guarded or policy verifier is wNS by definition.** `snsAdvantage_guardVerify` and
`snsAdvantage_policyVerify` are equalities: sNS against `guardVerify R ver` is wNS against `ver`
with recognizer `R`, and sNS against `policyVerify accepts ver` is wNS with the refused contexts as
recognizer. So Theorems C′ and D1 are "sNS relative to a verifier policy" (equivalently, wNS with
the Prefix recognizer, resp. with the recognizer `ctx ∉ Γ`). They are RFC 9955 §1.3.4 SNS ("fails
verification of the component scheme") only if the stand-alone component is *defined* to be the
guarded or context-restricted scheme; RFC 10073 §9.2.3 itself speaks of a "limited form of SNS".

**Janneck's literal sNS for ML-DSA has two readings**, because Janneck's syntax has no contexts:
(i) ML-DSA modelled over (message, context) pairs with every context accepted
(`accepts = fun _ => true`, the plain verifier): the literal sNS **fails**
(`snsAdvantage_mldsa_plain_stripML`, `one_sub_le_snsAdvantage_mldsa_plain_stripML`);
(ii) ML-DSA mapped to a context-free scheme with FIPS 204's default context `""`: the literal sNS
**holds** (it is D1 with `Γ = {""}`, `snsAdvantage_mldsa_fipsDefault_le`).

## Results

* **Weak non-separability (Theorem B)**, generic over paper 1's composite (`wnsAdvantage_le₁`,
  `wnsAdvantage_le₂`): for any encoding, any hash and any recognizer that flags every message the
  composite hands to the component, `Adv_wNS(A) ≤ Adv_EUF(component, nsReduction A)`. No
  collision-resistance term and no injectivity, as the spec observed. RFC instances:
  `wnsAdvantage_ed25519_le`, `wnsAdvantage_mldsa_le`, `wnsAdvantage_mldsa_le_label`.
* **Ed25519 strong non-separability (Theorem C)** fails against plain RFC 8032 verifiers: the
  one-query attack `stripEd` wins with probability exactly `1` if Ed25519 is perfectly complete
  (`snsAdvantage_stripEd_eq_one`; `≥ 1 - δ` under `δ`-completeness), and its success probability
  is in general the completeness probability of Ed25519 on `M'` (`snsAdvantage_stripEd`).
  Against §9.4-guarded verifiers it holds (`snsAdvantage_ed25519_guarded_le`, Theorem C′; this is
  wNS with the Prefix recognizer, see above).
* **ML-DSA strong non-separability (Theorem D)**, with three qualifiers: (a) the stand-alone
  verifier differs from FIPS 204 ML-DSA.Verify only in its set `Γ` of accepted contexts
  (`policyVerify Γ mldsa.verify`); (b) ML-DSA is EUF-CMA over (message, context) pairs; (c) ML-DSA
  has completeness error `δ`. Then sNS for ML-DSA holds iff `Label ∉ Γ`:
  `snsAdvantage_mldsa_le_of_refuses` (D1: a tight reduction, no completeness needed),
  `one_sub_le_snsAdvantage_stripML` (D2: a one-query attack winning with probability `≥ 1 - δ`),
  and, combining both into one statement, `snsSecure_mldsa_policy_iff` (for any adversary class
  containing the attack and any class of ML-DSA forgers containing the reductions, against which
  ML-DSA is `ε`-EUF-CMA, with `ε + δ < 1`) and `snsAdvantage_mldsa_policy_dichotomy`. The lemmas
  `forall_snsAdvantage_mldsa_le_iff(_of_complete)` are weaker: their left side is the inequality
  for the one named reduction `nsReductionML`. Qualifier (a) is essential: the verifier
  `guardedAllCtx` accepts the Label as a context but applies the §9.4 Prefix guard to the message,
  and it satisfies the sNS bound (`guardedAllCtx_label`, `snsAdvantage_guardedAllCtx_le`,
  `snsSecure_guardedAllCtx`). FIPS 204's default (empty context only) gives RFC 10073 §9.2.3's
  "limited SNS" (`snsAdvantage_mldsa_fipsDefault_le`).
* **Sanity checks**: the strip attacks have reductions of EUF-CMA advantage `0` (so the attacks
  are not component forgeries), lose the wNS game and the guarded/refusing sNS games, the
  all-flagging recognizer makes wNS unwinnable (`wnsAdvantage_true`), and the games can be won
  with probability one when the verifier accepts everything (`wnsAdvantage_const`,
  `wnsAdvantage_ed25519_const`, `snsAdvantage_mldsa_fipsDefault_const`).

## Hypotheses about the components

H1–H3 (abstract stateless ML-DSA over (message, context) pairs, pure Ed25519, SHA-512 as a
function into 64-byte digests) are as in `Rfc10073/Unforgeability.lean`. The bounds assume nothing
else: EUF-CMA of the components (H4) is only how one reads them. The attacks assume `δ`-
completeness of Ed25519 (H5) or ML-DSA (H6), stated as Lean hypotheses (VCVio's
`SignatureAlg.Complete`: an honest signature verifies with probability at least `1 - δ`; RFC 8032
§§5.1.6–5.1.7; FIPS 204 Algorithms 2–3); this is assumed, not proved, of the real algorithms.
**Perfect completeness (`δ = 0`) is an idealisation** for ML-DSA: a finite `ProbComp` model of FIPS
204 signing must cap its rejection loop, so it rejects honest signatures with a small probability.
Every theorem below that assumes perfect completeness has a `δ` version: `one_sub_le_…` for the
attacks, `…_of_complete` (with `δ < 1`) for the failure of the bound and the iff lemmas.
-/

open OracleSpec OracleComp ENNReal

namespace LeanRecords

namespace Rfc10073

open Composite
/-! ## The non-separability games (Janneck, Def. 17 and Fig. 8) -/

section games

variable {Q PK SK S X PKτ Sτ : Type}

/-- A non-separability adversary against component `τ` of a combiner `C` (Janneck, Fig. 8;
BHMS17, Fig. 5 with classical adversaries and classical oracles): given the combined public key,
with uniform coins and the combined signing oracle (no component signing oracle), it outputs a
stand-alone message `x : X` and signature `σ : Sτ` for component `τ`. -/
structure NSAdversary (_C : SignatureAlg ProbComp Q PK SK S) (X Sτ : Type) where
  /-- Given the combined public key, output a stand-alone `(message, signature)` of component
  `τ`, using uniform coins and the combined signing oracle. -/
  main : PK → OracleComp (unifSpec + (Q →ₒ S)) (X × Sτ)

/-- **The `τ`-wNS experiment** (Janneck, Def. 17, Fig. 8, game `τ-wNS_{C,R}`): sample combined
keys, run the adversary against the combined signing oracle, return `0` if the recognizer `R`
flags the output message, and otherwise run the stand-alone verifier `ver` of component `τ` under
the extracted key `ext pk` (Janneck's `C.ExtPK(pk, τ)`). There is no other freshness condition. -/
def wnsExperiment (C : SignatureAlg ProbComp Q PK SK S) (ext : PK → PKτ)
    (ver : PKτ → X → Sτ → ProbComp Bool) (R : X → Bool) (A : NSAdversary C X Sτ) :
    ProbComp Bool := do
  let ks ← C.keygen
  let r ← C.runWithSigningOracle ks.1 ks.2 (A.main ks.1)
  if R r.1.1 then pure false else ver (ext ks.1) r.1.1 r.1.2

/-- The `τ`-wNS advantage `Pr[τ-wNS_{C,R}(A) ⇒ 1]`. -/
noncomputable def wnsAdvantage (C : SignatureAlg ProbComp Q PK SK S) (ext : PK → PKτ)
    (ver : PKτ → X → Sτ → ProbComp Bool) (R : X → Bool) (A : NSAdversary C X Sτ) : ℝ≥0∞ :=
  𝒟[wnsExperiment C ext ver R A] {true}

/-- **The `τ`-sNS advantage** (Janneck, Fig. 8, game `τ-sNS_C`; RFC 9955 §1.3.4): the wNS game
with the recognizer that flags nothing, so any pair accepted by the stand-alone verifier `ver`
wins. -/
noncomputable def snsAdvantage (C : SignatureAlg ProbComp Q PK SK S) (ext : PK → PKτ)
    (ver : PKτ → X → Sτ → ProbComp Bool) (A : NSAdversary C X Sτ) : ℝ≥0∞ :=
  wnsAdvantage C ext ver (fun _ => false) A

/-- A stand-alone verifier that rejects every message flagged by `R` and otherwise runs `ver`.
With `R = Rprefix` this is the RFC 10073 §9.4 Prefix guard. -/
def guardVerify {PK' S' : Type} (R : X → Bool) (ver : PK' → X → S' → ProbComp Bool) (pk : PK')
    (x : X) (σ : S') : ProbComp Bool :=
  if R x then pure false else ver pk x σ

/-- A stand-alone verifier for a scheme with context strings that accepts only contexts in the
policy `accepts` (the verifier's accepted-context set) and otherwise runs `ver`. -/
def policyVerify {PK' E' C' S' : Type} (accepts : C' → Bool)
    (ver : PK' → E' × C' → S' → ProbComp Bool) (pk : PK') (x : E' × C') (σ : S') : ProbComp Bool :=
  if accepts x.2 then ver pk x σ else pure false

/-- A context policy is the guard that flags the refused contexts. -/
theorem policyVerify_eq_guardVerify {PK' E' C' S' : Type} (accepts : C' → Bool)
    (ver : PK' → E' × C' → S' → ProbComp Bool) :
    policyVerify accepts ver = guardVerify (fun x => !accepts x.2) ver := by
  funext pk x σ
  cases h : accepts x.2 <;> simp [policyVerify, guardVerify, h]

/-- sNS against a guarded verifier is wNS with the guard as recognizer. -/
theorem snsAdvantage_guardVerify (C : SignatureAlg ProbComp Q PK SK S) (ext : PK → PKτ)
    (R : X → Bool) (ver : PKτ → X → Sτ → ProbComp Bool) (A : NSAdversary C X Sτ) :
    snsAdvantage C ext (guardVerify R ver) A = wnsAdvantage C ext ver R A := by
  simp [snsAdvantage, wnsAdvantage, wnsExperiment, guardVerify]

/-- sNS against a context-restricted verifier is wNS with the refused contexts as recognizer. -/
theorem snsAdvantage_policyVerify {E' C' : Type} (C : SignatureAlg ProbComp Q PK SK S)
    (ext : PK → PKτ) (accepts : C' → Bool) (ver : PKτ → E' × C' → Sτ → ProbComp Bool)
    (A : NSAdversary C (E' × C') Sτ) :
    snsAdvantage C ext (policyVerify accepts ver) A =
      wnsAdvantage C ext ver (fun x => !accepts x.2) A := by
  rw [policyVerify_eq_guardVerify, snsAdvantage_guardVerify]

/-- Non-vacuity of the wNS game: a recognizer that flags everything makes it unwinnable, so the
recognizer must be chosen with care (BHMS17, §3). -/
theorem wnsAdvantage_true (C : SignatureAlg ProbComp Q PK SK S) (ext : PK → PKτ)
    (ver : PKτ → X → Sτ → ProbComp Bool) (A : NSAdversary C X Sτ) :
    wnsAdvantage C ext ver (fun _ => true) A = 0 := by
  rw [wnsAdvantage]
  refine evalDist_true_eq_zero fun b hb => ?_
  simp only [wnsExperiment] at hb
  rw [mem_support_bind_iff] at hb
  obtain ⟨ks, -, hb⟩ := hb
  rw [mem_support_bind_iff] at hb
  obtain ⟨r, -, hb⟩ := hb
  simpa using hb

/-- Non-vacuity of the wNS and sNS games: they can be won. A forger that makes no query and
outputs an unflagged `(x₀, σ₀)` wins with probability one against a verifier that accepts
everything. -/
def NSAdversary.const (C : SignatureAlg ProbComp Q PK SK S) (x₀ : X) (σ₀ : Sτ) :
    NSAdversary C X Sτ where
  main _ := pure (x₀, σ₀)

/-- Non-vacuity: the constant adversary wins the wNS game with probability one when its message
is not flagged and the verifier accepts everything. -/
theorem wnsAdvantage_const (C : SignatureAlg ProbComp Q PK SK S) (ext : PK → PKτ)
    (ver : PKτ → X → Sτ → ProbComp Bool) (R : X → Bool) (x₀ : X) (σ₀ : Sτ) (hR : R x₀ = false)
    (hver : ∀ pk x σ, ver pk x σ = pure true) :
    wnsAdvantage C ext ver R (NSAdversary.const C x₀ σ₀) = 1 := by
  rw [wnsAdvantage]
  refine evalDist_true_eq_one fun b hb => ?_
  simp [wnsExperiment, NSAdversary.const, SignatureAlg.runWithSigningOracle_def, hR, hver] at hb
  simp [hb]

end games

/-! ## Weak non-separability of the generic composite (no CR, no injectivity) -/

section composite

variable {Γ M Δ E C PK₁ SK₁ S₁ PK₂ SK₂ S₂ X Sτ : Type}

/-- Data of one run of a non-separability game against the composite. -/
abbrev NSData (Γ M PK₁ SK₁ S₁ PK₂ SK₂ S₂ X Sτ : Type) : Type :=
  (PK₁ × SK₁) × (PK₂ × SK₂) × ((X × Sτ) × QueryLog ((Γ × M) →ₒ (S₁ × S₂)))

/-- The run shared by the non-separability experiments: both key pairs and one run of the
adversary against the composite signing oracle. -/
def nsRun (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (main : PK₁ × PK₂ → OracleComp (CompositeSpec Γ M S₁ S₂) (X × Sτ)) :
    ProbComp (NSData Γ M PK₁ SK₁ S₁ PK₂ SK₂ S₂ X Sτ) := do
  let ks₁ ← sig₁.keygen
  let ks₂ ← sig₂.keygen
  let r ← (composite sig₁ sig₂ enc H ctx).runWithSigningOracle (ks₁.1, ks₂.1) (ks₁.2, ks₂.2)
    (main (ks₁.1, ks₂.1))
  return (ks₁, ks₂, r)

/-- The wNS experiment against the composite, over the shared run. -/
theorem wnsExperiment_composite_eq (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    {PKτ : Type} (ext : PK₁ × PK₂ → PKτ) (ver : PKτ → X → Sτ → ProbComp Bool) (R : X → Bool)
    (A : NSAdversary (composite sig₁ sig₂ enc H ctx) X Sτ) :
    wnsExperiment (composite sig₁ sig₂ enc H ctx) ext ver R A =
      nsRun sig₁ sig₂ enc H ctx A.main >>= fun a =>
        if R a.2.2.1.1 then pure false else ver (ext (a.1.1, a.2.1.1)) a.2.2.1.1 a.2.2.1.2 := by
  simp only [wnsExperiment, composite, nsRun, bind_assoc, pure_bind]

/-- The program of the wNS reduction against `sig₁`: sample a `sig₂` key pair, answer the
adversary's composite queries with `Composite.handler₁` (one `sig₁` oracle query on `M'` and one
self-made `sig₂` signature), and output the adversary's `(x*, σ*)` unchanged. -/
def nsMain₁ (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ)
    (ctx : C) (main : PK₁ × PK₂ → OracleComp (CompositeSpec Γ M S₁ S₂) (E × S₁)) (pk₁ : PK₁) :
    OracleComp (unifSpec + (E →ₒ S₁)) (E × S₁) := do
  let ks ← sig₂.keygen
  simulateQ (handler₁ sig₂ enc H ctx ks.1 ks.2) (main (pk₁, ks.1))

/-- **The EUF-CMA forger against `sig₁`** built from a `1`-wNS adversary. -/
def nsReduction₁ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (A : NSAdversary (composite sig₁ sig₂ enc H ctx) E S₁) : sig₁.UnforgeableAdversary where
  main := nsMain₁ sig₂ enc H ctx A.main

/-- Simulation for `nsReduction₁`: its run is the adversary's run against the composite, with the
signing log projected to `sig₁` (`Composite.proj₁`). -/
theorem runWithSigningOracle_nsMain₁ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (main : PK₁ × PK₂ → OracleComp (CompositeSpec Γ M S₁ S₂) (E × S₁)) (pk₁ : PK₁) (sk₁ : SK₁) :
    sig₁.runWithSigningOracle pk₁ sk₁ (nsMain₁ sig₂ enc H ctx main pk₁) = (do
      let ks ← sig₂.keygen
      let r ← (composite sig₁ sig₂ enc H ctx).runWithSigningOracle (pk₁, ks.1) (sk₁, ks.2)
        (main (pk₁, ks.1))
      return (r.1, r.2.map (proj₁ enc H))) := by
  have hkey := QueryImpl.run_simulateQ_passthrough_add_liftM
    (QueryImpl.withLogging ⟨sig₁.sign pk₁ sk₁⟩) sig₂.keygen
  simp only [SignatureAlg.runWithSigningOracle_def, nsMain₁, SignatureAlg.signingOracle,
    simulateQ_bind, WriterT.run_bind']
  erw [hkey]
  simp only [bind_map_left]
  refine bind_congr fun ks => ?_
  have h := run_simulateQ_handler₁ sig₁ sig₂ enc H ctx pk₁ sk₁ ks.1 ks.2 (main (pk₁, ks.1))
  simp only [SignatureAlg.signingOracle] at h
  rw [h]
  simp [SignatureAlg.runWithSigningOracle_def, SignatureAlg.signingOracle, map_eq_bind_pure_comp,
    Prod.map]

open scoped Classical in
/-- The EUF-CMA experiment against `nsReduction₁`, over the shared run. -/
theorem experiment_nsReduction₁_eq (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (A : NSAdversary (composite sig₁ sig₂ enc H ctx) E S₁) :
    SignatureAlg.unforgeableExperiment (nsReduction₁ sig₁ sig₂ enc H ctx A) =
      nsRun sig₁ sig₂ enc H ctx A.main >>= fun a => do
        let v ← sig₁.verify a.1.1 a.2.2.1.1 a.2.2.1.2
        return (!QueryLog.wasQueried (spec := E →ₒ S₁) (a.2.2.2.map (proj₁ enc H)) a.2.2.1.1
          && v) := by
  simp only [SignatureAlg.unforgeableExperiment, nsReduction₁, runWithSigningOracle_nsMain₁,
    nsRun, bind_assoc, pure_bind]

/-- **Paper 2, result 2, Theorem B, component 1 (generic).** For the composite of paper 1 with
any encoding `enc` (injective or not), any hash `H` (collision resistant or not) and any
recognizer `R` that flags every encoded message `M' = enc γ (H m)`, the `1`-wNS advantage
against the stand-alone verifier of `sig₁` is at most the EUF-CMA advantage of `nsReduction₁`
against `sig₁`. No collision term: every `sig₁` signature the oracle hands out is on a flagged
message, so an unflagged accepted pair is a fresh `sig₁` forgery. -/
theorem wnsAdvantage_le₁ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (R : E → Bool) (hR : ∀ q, R (prepare enc H q) = true)
    (A : NSAdversary (composite sig₁ sig₂ enc H ctx) E S₁) :
    wnsAdvantage (composite sig₁ sig₂ enc H ctx) Prod.fst sig₁.verify R A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (nsReduction₁ sig₁ sig₂ enc H ctx A) := by
  classical
  rw [wnsAdvantage, wnsExperiment_composite_eq, SignatureAlg.unforgeableAdvantage,
    ProbCompRuntime.probComp_evalDist, experiment_nsReduction₁_eq]
  refine evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true) fun a _ => ?_
  cases hRa : R a.2.2.1.1
  · have hfresh : QueryLog.wasQueried (spec := E →ₒ S₁) (a.2.2.2.map (proj₁ enc H))
        a.2.2.1.1 = false := by
      rw [QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_false_iff_not]
      simp only [List.map_map, List.mem_map, Function.comp_apply, not_exists, not_and]
      intro e _ he
      have := hR e.1
      simp only [proj₁] at he
      rw [he, hRa] at this
      exact Bool.noConfusion this
    simp [hfresh]
  · simp


/-- The program of the wNS reduction against `sig₂`: sample a `sig₁` key pair, answer the
adversary's composite queries with `Composite.handler₂` (one self-made `sig₁` signature and one
`sig₂` oracle query on `(M', ctx)`), and output the adversary's `(x*, σ*)` unchanged. -/
def nsMain₂ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁) (enc : Γ → Δ → E) (H : M → Δ)
    (ctx : C) (main : PK₁ × PK₂ → OracleComp (CompositeSpec Γ M S₁ S₂) ((E × C) × S₂))
    (pk₂ : PK₂) : OracleComp (unifSpec + ((E × C) →ₒ S₂)) ((E × C) × S₂) := do
  let ks ← sig₁.keygen
  simulateQ (handler₂ sig₁ enc H ctx ks.1 ks.2) (main (ks.1, pk₂))

/-- **The EUF-CMA forger against `sig₂`** (over (message, context) pairs) built from a `2`-wNS
adversary. -/
def nsReduction₂ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (A : NSAdversary (composite sig₁ sig₂ enc H ctx) (E × C) S₂) : sig₂.UnforgeableAdversary where
  main := nsMain₂ sig₁ enc H ctx A.main

/-- Simulation for `nsReduction₂`: its run is the adversary's run against the composite, with the
signing log projected to `sig₂` (`Composite.proj₂`). -/
theorem runWithSigningOracle_nsMain₂ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (main : PK₁ × PK₂ → OracleComp (CompositeSpec Γ M S₁ S₂) ((E × C) × S₂)) (pk₂ : PK₂)
    (sk₂ : SK₂) :
    sig₂.runWithSigningOracle pk₂ sk₂ (nsMain₂ sig₁ enc H ctx main pk₂) = (do
      let ks ← sig₁.keygen
      let r ← (composite sig₁ sig₂ enc H ctx).runWithSigningOracle (ks.1, pk₂) (ks.2, sk₂)
        (main (ks.1, pk₂))
      return (r.1, r.2.map (proj₂ enc H ctx))) := by
  have hkey := QueryImpl.run_simulateQ_passthrough_add_liftM
    (QueryImpl.withLogging ⟨sig₂.sign pk₂ sk₂⟩) sig₁.keygen
  simp only [SignatureAlg.runWithSigningOracle_def, nsMain₂, SignatureAlg.signingOracle,
    simulateQ_bind, WriterT.run_bind']
  erw [hkey]
  simp only [bind_map_left]
  refine bind_congr fun ks => ?_
  have h := run_simulateQ_handler₂ sig₁ sig₂ enc H ctx ks.1 ks.2 pk₂ sk₂ (main (ks.1, pk₂))
  simp only [SignatureAlg.signingOracle] at h
  rw [h]
  simp [SignatureAlg.runWithSigningOracle_def, SignatureAlg.signingOracle, map_eq_bind_pure_comp,
    Prod.map]

open scoped Classical in
/-- The EUF-CMA experiment against `nsReduction₂` has the distribution of the shared run followed
by `sig₂` verification (its key generations run in the other order). -/
theorem evalDist_experiment_nsReduction₂_eq (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (A : NSAdversary (composite sig₁ sig₂ enc H ctx) (E × C) S₂) :
    𝒟[SignatureAlg.unforgeableExperiment (nsReduction₂ sig₁ sig₂ enc H ctx A)] =
      𝒟[nsRun sig₁ sig₂ enc H ctx A.main >>= fun a => (do
        let v ← sig₂.verify a.2.1.1 a.2.2.1.1 a.2.2.1.2
        return (!QueryLog.wasQueried (spec := (E × C) →ₒ S₂) (a.2.2.2.map (proj₂ enc H ctx))
          a.2.2.1.1 && v) : ProbComp Bool)] := by
  simp only [SignatureAlg.unforgeableExperiment, nsReduction₂, runWithSigningOracle_nsMain₂,
    nsRun, bind_assoc, pure_bind]
  rw [OracleComp.evalDist_bind_bind_swap (spec := unifSpec) sig₂.keygen sig₁.keygen]
  congr!

/-- **Paper 2, result 2, Theorem B, component 2 (generic).** For the composite of paper 1 with
any encoding, any hash and any recognizer `R` that flags every `(M', ctx)` the composite hands to
`sig₂`, the `2`-wNS advantage against the stand-alone verifier of `sig₂` (over (message,
context) pairs) is at most the EUF-CMA advantage of `nsReduction₂` against `sig₂`. No collision
term and no injectivity. -/
theorem wnsAdvantage_le₂ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (R : E × C → Bool) (hR : ∀ q, R (prepare enc H q, ctx) = true)
    (A : NSAdversary (composite sig₁ sig₂ enc H ctx) (E × C) S₂) :
    wnsAdvantage (composite sig₁ sig₂ enc H ctx) Prod.snd sig₂.verify R A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (nsReduction₂ sig₁ sig₂ enc H ctx A) := by
  classical
  rw [wnsAdvantage, wnsExperiment_composite_eq, SignatureAlg.unforgeableAdvantage,
    ProbCompRuntime.probComp_evalDist, evalDist_experiment_nsReduction₂_eq]
  refine evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true) fun a _ => ?_
  cases hRa : R a.2.2.1.1
  · have hfresh : QueryLog.wasQueried (spec := (E × C) →ₒ S₂) (a.2.2.2.map (proj₂ enc H ctx))
        a.2.2.1.1 = false := by
      rw [QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_false_iff_not]
      simp only [List.map_map, List.mem_map, Function.comp_apply, not_exists, not_and]
      intro e _ he
      have := hR e.1
      simp only [proj₂] at he
      rw [he, hRa] at this
      exact Bool.noConfusion this
    simp [hfresh]
  · simp

/-! ## Strong non-separability: guarded and context-restricted verifiers -/

/-- **Theorem C′ (generic).** Against a stand-alone `sig₁` verifier guarded by a recognizer that
flags every encoded message, sNS holds up to the EUF-CMA advantage of `nsReduction₁`. By
`snsAdvantage_guardVerify` this is wNS with the guard as recognizer (sNS relative to a verifier
policy, not sNS against the plain `sig₁` verifier). -/
theorem snsAdvantage_guardVerify_le₁ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (R : E → Bool) (hR : ∀ q, R (prepare enc H q) = true)
    (A : NSAdversary (composite sig₁ sig₂ enc H ctx) E S₁) :
    snsAdvantage (composite sig₁ sig₂ enc H ctx) Prod.fst (guardVerify R sig₁.verify) A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (nsReduction₁ sig₁ sig₂ enc H ctx A) := by
  rw [snsAdvantage_guardVerify]
  exact wnsAdvantage_le₁ sig₁ sig₂ enc H ctx R hR A

/-- **Theorem D, first direction (generic).** If the stand-alone `sig₂` verifier refuses the
composite's context `ctx`, sNS for `sig₂` holds up to the EUF-CMA advantage of `nsReduction₂`. By
`snsAdvantage_policyVerify` this is wNS with the refused contexts as recognizer. -/
theorem snsAdvantage_policyVerify_le₂ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (accepts : C → Bool) (hacc : accepts ctx = false)
    (A : NSAdversary (composite sig₁ sig₂ enc H ctx) (E × C) S₂) :
    snsAdvantage (composite sig₁ sig₂ enc H ctx) Prod.snd (policyVerify accepts sig₂.verify) A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (nsReduction₂ sig₁ sig₂ enc H ctx A) := by
  rw [snsAdvantage_policyVerify]
  exact wnsAdvantage_le₂ sig₁ sig₂ enc H ctx _ (fun _ => by simp [hacc]) A

/-! ## The one-query stripping attacks -/

/-- **Stripping attack on component 1**: one composite signing query on `q₀`, then output the
`sig₁` half as a stand-alone signature on `M' = enc γ₀ (H m₀)`. -/
def stripAdversary₁ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) : NSAdversary (composite sig₁ sig₂ enc H ctx) E S₁ where
  main _ := do
    let σ ← (CompositeSpec Γ M S₁ S₂).query (.inr q₀)
    return (prepare enc H q₀, σ.1)

/-- **Stripping attack on component 2**: one composite signing query on `q₀`, then output the
`sig₂` half as a stand-alone signature on `(M', ctx)`. -/
def stripAdversary₂ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) : NSAdversary (composite sig₁ sig₂ enc H ctx) (E × C) S₂ where
  main _ := do
    let σ ← (CompositeSpec Γ M S₁ S₂).query (.inr q₀)
    return ((prepare enc H q₀, ctx), σ.2)

/-- The run of the first stripping adversary. -/
theorem runWithSigningOracle_stripAdversary₁ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) (pk : PK₁ × PK₂) (sk : SK₁ × SK₂) :
    (composite sig₁ sig₂ enc H ctx).runWithSigningOracle pk sk
        ((stripAdversary₁ sig₁ sig₂ enc H ctx q₀).main pk) = (do
      let σ ← (composite sig₁ sig₂ enc H ctx).sign pk sk q₀
      return ((prepare enc H q₀, σ.1), [⟨q₀, σ⟩])) := by
  simp [SignatureAlg.runWithSigningOracle_def, SignatureAlg.signingOracle, stripAdversary₁]

/-- The run of the second stripping adversary. -/
theorem runWithSigningOracle_stripAdversary₂ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) (pk : PK₁ × PK₂) (sk : SK₁ × SK₂) :
    (composite sig₁ sig₂ enc H ctx).runWithSigningOracle pk sk
        ((stripAdversary₂ sig₁ sig₂ enc H ctx q₀).main pk) = (do
      let σ ← (composite sig₁ sig₂ enc H ctx).sign pk sk q₀
      return (((prepare enc H q₀, ctx), σ.2), [⟨q₀, σ⟩])) := by
  simp [SignatureAlg.runWithSigningOracle_def, SignatureAlg.signingOracle, stripAdversary₂]

/-- **Exact success probability of the first stripping attack**, against any stand-alone
verifier `ver` of component 1: the probability that `ver` accepts an honest `sig₁` signature on
`M' = enc γ₀ (H m₀)` under an honest key. The other component and the hash play no role. -/
theorem snsAdvantage_stripAdversary₁ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) (ver : PK₁ → E → S₁ → ProbComp Bool) :
    snsAdvantage (composite sig₁ sig₂ enc H ctx) Prod.fst ver
        (stripAdversary₁ sig₁ sig₂ enc H ctx q₀) =
      𝒟[do
        let ks ← sig₁.keygen
        let σ ← sig₁.sign ks.1 ks.2 (prepare enc H q₀)
        ver ks.1 (prepare enc H q₀) σ] {true} := by
  rw [snsAdvantage, wnsAdvantage, wnsExperiment_composite_eq]
  simp only [nsRun, bind_assoc, pure_bind, runWithSigningOracle_stripAdversary₁]
  simp only [composite, bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte]
  refine congrArg (fun μ : MeasureTheory.Measure Bool => μ {true}) ?_
  refine evalDist_bind_congr_of_support (spec := unifSpec) _ _ _ fun ks₁ _ => ?_
  refine Eq.trans ?_ (OracleComp.evalDist_bind_const (spec := unifSpec) sig₂.keygen _)
  refine evalDist_bind_congr_of_support (spec := unifSpec) _ _ _ fun ks₂ _ => ?_
  refine evalDist_bind_congr_of_support (spec := unifSpec) _ _ _ fun σ₁ _ => ?_
  exact OracleComp.evalDist_bind_const _ _

/-- **Exact success probability of the second stripping attack**, against any stand-alone
verifier `ver` of component 2. -/
theorem snsAdvantage_stripAdversary₂ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) (ver : PK₂ → E × C → S₂ → ProbComp Bool) :
    snsAdvantage (composite sig₁ sig₂ enc H ctx) Prod.snd ver
        (stripAdversary₂ sig₁ sig₂ enc H ctx q₀) =
      𝒟[do
        let ks ← sig₂.keygen
        let σ ← sig₂.sign ks.1 ks.2 (prepare enc H q₀, ctx)
        ver ks.1 (prepare enc H q₀, ctx) σ] {true} := by
  rw [snsAdvantage, wnsAdvantage, wnsExperiment_composite_eq]
  simp only [nsRun, bind_assoc, pure_bind, runWithSigningOracle_stripAdversary₂]
  simp only [composite, bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte]
  refine congrArg (fun μ : MeasureTheory.Measure Bool => μ {true}) ?_
  refine Eq.trans ?_ (OracleComp.evalDist_bind_const (spec := unifSpec) sig₁.keygen _)
  refine evalDist_bind_congr_of_support (spec := unifSpec) _ _ _ fun ks₁ _ => ?_
  refine evalDist_bind_congr_of_support (spec := unifSpec) _ _ _ fun ks₂ _ => ?_
  exact OracleComp.evalDist_bind_const _ _


/-- Every run of the first stripping adversary forges on `M'` of its single query `q₀`. -/
theorem mem_support_nsRun_stripAdversary₁ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) {a : NSData Γ M PK₁ SK₁ S₁ PK₂ SK₂ S₂ E S₁}
    (ha : a ∈ support (nsRun sig₁ sig₂ enc H ctx (stripAdversary₁ sig₁ sig₂ enc H ctx q₀).main)) :
    a.2.2.1.1 = prepare enc H q₀ ∧ a.2.2.2.map Sigma.fst = [q₀] := by
  simp only [nsRun, runWithSigningOracle_stripAdversary₁, bind_assoc, pure_bind,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ha
  obtain ⟨ks₁, -, ks₂, -, σ, -, rfl⟩ := ha
  simp

/-- Every run of the second stripping adversary forges on `(M', ctx)` of its single query. -/
theorem mem_support_nsRun_stripAdversary₂ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) {a : NSData Γ M PK₁ SK₁ S₁ PK₂ SK₂ S₂ (E × C) S₂}
    (ha : a ∈ support (nsRun sig₁ sig₂ enc H ctx (stripAdversary₂ sig₁ sig₂ enc H ctx q₀).main)) :
    a.2.2.1.1 = (prepare enc H q₀, ctx) ∧ a.2.2.2.map Sigma.fst = [q₀] := by
  simp only [nsRun, runWithSigningOracle_stripAdversary₂, bind_assoc, pure_bind,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ha
  obtain ⟨ks₁, -, ks₂, -, σ, -, rfl⟩ := ha
  simp

/-- Sanity check: the EUF-CMA reduction built from the first stripping attack has advantage `0`
(it replays its oracle's answer), so the attack below is not an EUF-CMA forgery of `sig₁`. -/
theorem unforgeableAdvantage_nsReduction₁_stripAdversary₁
    (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
      (nsReduction₁ sig₁ sig₂ enc H ctx (stripAdversary₁ sig₁ sig₂ enc H ctx q₀)) = 0 := by
  classical
  rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.probComp_evalDist,
    experiment_nsReduction₁_eq]
  refine evalDist_true_eq_zero fun b hb => ?_
  rw [mem_support_bind_iff] at hb
  obtain ⟨a, ha, hb⟩ := hb
  obtain ⟨h₁, h₂⟩ := mem_support_nsRun_stripAdversary₁ sig₁ sig₂ enc H ctx q₀ ha
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨v, -, rfl⟩ := hb
  have hq : QueryLog.wasQueried (spec := E →ₒ S₁) (a.2.2.2.map (proj₁ enc H)) a.2.2.1.1 =
      true := by
    rw [QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_true_eq, h₁, List.map_map]
    have : (Sigma.fst ∘ proj₁ (S₁ := S₁) (S₂ := S₂) enc H) = prepare enc H ∘ Sigma.fst := rfl
    rw [this, ← List.map_map, h₂]
    simp
  simp [hq]

/-- Sanity check: the EUF-CMA reduction built from the second stripping attack has advantage
`0`. -/
theorem unforgeableAdvantage_nsReduction₂_stripAdversary₂
    (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
      (nsReduction₂ sig₁ sig₂ enc H ctx (stripAdversary₂ sig₁ sig₂ enc H ctx q₀)) = 0 := by
  classical
  rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.probComp_evalDist,
    evalDist_experiment_nsReduction₂_eq]
  refine evalDist_true_eq_zero fun b hb => ?_
  rw [mem_support_bind_iff] at hb
  obtain ⟨a, ha, hb⟩ := hb
  obtain ⟨h₁, h₂⟩ := mem_support_nsRun_stripAdversary₂ sig₁ sig₂ enc H ctx q₀ ha
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨v, -, rfl⟩ := hb
  have hq : QueryLog.wasQueried (spec := (E × C) →ₒ S₂) (a.2.2.2.map (proj₂ enc H ctx))
      a.2.2.1.1 = true := by
    rw [QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_true_eq, h₁, List.map_map]
    have : (Sigma.fst ∘ proj₂ (S₁ := S₁) (S₂ := S₂) enc H ctx) = (fun q => (prepare enc H q, ctx)) ∘
      Sigma.fst := rfl
    rw [this, ← List.map_map, h₂]
    simp
  simp [hq]

/-- **Theorem C (generic), the attack.** If `sig₁` is perfectly complete, the first stripping
attack wins the `1`-sNS game against the plain `sig₁` verifier with probability exactly `1`.
Perfect completeness is an idealisation; `one_sub_le_snsAdvantage_stripAdversary₁` is the
`δ`-version. -/
theorem snsAdvantage_stripAdversary₁_eq_one (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) (h₁ : sig₁.PerfectlyComplete ProbCompRuntime.probComp) :
    snsAdvantage (composite sig₁ sig₂ enc H ctx) Prod.fst sig₁.verify
      (stripAdversary₁ sig₁ sig₂ enc H ctx q₀) = 1 := by
  rw [snsAdvantage_stripAdversary₁]
  have h := h₁ (prepare enc H q₀)
  rw [ProbCompRuntime.probComp_evalDist] at h
  exact h

/-- Theorem C with completeness error: if `sig₁` is `δ`-complete, the first stripping attack wins
with probability at least `1 - δ`. -/
theorem one_sub_le_snsAdvantage_stripAdversary₁ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) {δ : ℝ≥0∞} (h₁ : sig₁.Complete ProbCompRuntime.probComp δ) :
    1 - δ ≤ snsAdvantage (composite sig₁ sig₂ enc H ctx) Prod.fst sig₁.verify
      (stripAdversary₁ sig₁ sig₂ enc H ctx q₀) := by
  rw [snsAdvantage_stripAdversary₁]
  have h := h₁ (prepare enc H q₀)
  rw [ProbCompRuntime.probComp_evalDist] at h
  exact h

/-- **Theorem C (generic), the failure of sNS.** If `sig₁` is perfectly complete, no bound of the
form `Adv_sNS(A) ≤ Adv_EUF(nsReduction₁ A)` holds against the plain `sig₁` verifier. This is
about one named reduction and is weaker than the attack itself
(`snsAdvantage_stripAdversary₁_eq_one`); perfect completeness is an idealisation, see
`not_forall_snsAdvantage_le₁_of_complete`. -/
theorem not_forall_snsAdvantage_le₁ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) (h₁ : sig₁.PerfectlyComplete ProbCompRuntime.probComp) :
    ¬ ∀ A : NSAdversary (composite sig₁ sig₂ enc H ctx) E S₁,
      snsAdvantage (composite sig₁ sig₂ enc H ctx) Prod.fst sig₁.verify A ≤
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (nsReduction₁ sig₁ sig₂ enc H ctx A) := by
  intro h
  have := h (stripAdversary₁ sig₁ sig₂ enc H ctx q₀)
  rw [snsAdvantage_stripAdversary₁_eq_one sig₁ sig₂ enc H ctx q₀ h₁,
    unforgeableAdvantage_nsReduction₁_stripAdversary₁] at this
  exact one_ne_zero (le_zero_iff.mp this)

/-- Sanity check: a guard that flags `M'` defeats the first stripping attack. -/
theorem snsAdvantage_guardVerify_stripAdversary₁ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) (R : E → Bool) (hR : R (prepare enc H q₀) = true) :
    snsAdvantage (composite sig₁ sig₂ enc H ctx) Prod.fst (guardVerify R sig₁.verify)
      (stripAdversary₁ sig₁ sig₂ enc H ctx q₀) = 0 := by
  rw [snsAdvantage_stripAdversary₁]
  refine evalDist_true_eq_zero fun b hb => ?_
  simp only [guardVerify, hR, ↓reduceIte, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hb
  obtain ⟨-, -, -, -, rfl⟩ := hb
  rfl

/-- The second stripping attack against a context-restricted `sig₂` verifier: it wins with
probability exactly `1` if the verifier accepts the composite's context `ctx` and `sig₂` is
perfectly complete (an idealisation; `one_sub_le_snsAdvantage_policyVerify_stripAdversary₂` is the
`δ`-version). -/
theorem snsAdvantage_policyVerify_stripAdversary₂_eq_one
    (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) (accepts : C → Bool) (hacc : accepts ctx = true)
    (h₂ : sig₂.PerfectlyComplete ProbCompRuntime.probComp) :
    snsAdvantage (composite sig₁ sig₂ enc H ctx) Prod.snd (policyVerify accepts sig₂.verify)
      (stripAdversary₂ sig₁ sig₂ enc H ctx q₀) = 1 := by
  rw [snsAdvantage_stripAdversary₂]
  simp only [policyVerify, hacc, ↓reduceIte]
  have h := h₂ (prepare enc H q₀, ctx)
  rw [ProbCompRuntime.probComp_evalDist] at h
  exact h

/-- With completeness error: at least `1 - δ` if `sig₂` is `δ`-complete and `ctx` is accepted. -/
theorem one_sub_le_snsAdvantage_policyVerify_stripAdversary₂
    (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) (accepts : C → Bool) (hacc : accepts ctx = true) {δ : ℝ≥0∞}
    (h₂ : sig₂.Complete ProbCompRuntime.probComp δ) :
    1 - δ ≤ snsAdvantage (composite sig₁ sig₂ enc H ctx) Prod.snd
      (policyVerify accepts sig₂.verify) (stripAdversary₂ sig₁ sig₂ enc H ctx q₀) := by
  rw [snsAdvantage_stripAdversary₂]
  simp only [policyVerify, hacc, ↓reduceIte]
  have h := h₂ (prepare enc H q₀, ctx)
  rw [ProbCompRuntime.probComp_evalDist] at h
  exact h

/-- Sanity check: a verifier that refuses `ctx` defeats the second stripping attack. -/
theorem snsAdvantage_policyVerify_stripAdversary₂_eq_zero
    (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) (accepts : C → Bool) (hacc : accepts ctx = false) :
    snsAdvantage (composite sig₁ sig₂ enc H ctx) Prod.snd (policyVerify accepts sig₂.verify)
      (stripAdversary₂ sig₁ sig₂ enc H ctx q₀) = 0 := by
  rw [snsAdvantage_stripAdversary₂]
  refine evalDist_true_eq_zero fun b hb => ?_
  simp only [policyVerify, hacc, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨-, -, -, -, rfl⟩ := hb
  rfl

/-- **Theorem D (generic), relative to the reduction `nsReduction₂`.** For a perfectly complete
`sig₂` and any accepted-context policy `accepts`: every sNS adversary is bounded by the EUF-CMA
advantage of `nsReduction₂` if and only if `accepts ctx = false`. The direction `←` needs no
completeness (`snsAdvantage_policyVerify_le₂`); for `→`, the second stripping attack wins with
probability `1` while its reduction has advantage `0`. The left side is about one named reduction,
and the verifiers range only over context policies; perfect completeness is an idealisation (see
`forall_snsAdvantage_policyVerify_le_iff₂_of_complete`). -/
theorem forall_snsAdvantage_policyVerify_le_iff₂ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) (accepts : C → Bool) (h₂ : sig₂.PerfectlyComplete ProbCompRuntime.probComp) :
    (∀ A : NSAdversary (composite sig₁ sig₂ enc H ctx) (E × C) S₂,
      snsAdvantage (composite sig₁ sig₂ enc H ctx) Prod.snd (policyVerify accepts sig₂.verify) A ≤
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (nsReduction₂ sig₁ sig₂ enc H ctx A)) ↔ accepts ctx = false := by
  constructor
  · intro h
    cases hacc : accepts ctx
    · rfl
    · have := h (stripAdversary₂ sig₁ sig₂ enc H ctx q₀)
      rw [snsAdvantage_policyVerify_stripAdversary₂_eq_one sig₁ sig₂ enc H ctx q₀ accepts hacc h₂,
        unforgeableAdvantage_nsReduction₂_stripAdversary₂] at this
      exact absurd (le_zero_iff.mp this) one_ne_zero
  · intro hacc A
    exact snsAdvantage_policyVerify_le₂ sig₁ sig₂ enc H ctx accepts hacc A

/-- **Theorem C (generic), the failure of sNS, with completeness error.** If `sig₁` has
completeness error `δ < 1`, no bound of the form `Adv_sNS(A) ≤ Adv_EUF(nsReduction₁ A)` holds
against the plain `sig₁` verifier: the first stripping attack wins with probability at least
`1 - δ > 0` while its reduction has advantage `0`. -/
theorem not_forall_snsAdvantage_le₁_of_complete (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) {δ : ℝ≥0∞} (hδ : δ < 1) (h₁ : sig₁.Complete ProbCompRuntime.probComp δ) :
    ¬ ∀ A : NSAdversary (composite sig₁ sig₂ enc H ctx) E S₁,
      snsAdvantage (composite sig₁ sig₂ enc H ctx) Prod.fst sig₁.verify A ≤
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (nsReduction₁ sig₁ sig₂ enc H ctx A) := by
  intro h
  have h1 := one_sub_le_snsAdvantage_stripAdversary₁ sig₁ sig₂ enc H ctx q₀ h₁
  have h2 := h (stripAdversary₁ sig₁ sig₂ enc H ctx q₀)
  rw [unforgeableAdvantage_nsReduction₁_stripAdversary₁] at h2
  exact absurd (tsub_eq_zero_iff_le.mp (le_zero_iff.mp (h1.trans h2))) (not_le.mpr hδ)

/-- **Theorem D (generic), relative to `nsReduction₂`, with completeness error.** As
`forall_snsAdvantage_policyVerify_le_iff₂`, for a `sig₂` with completeness error `δ < 1` instead
of a perfectly complete one. -/
theorem forall_snsAdvantage_policyVerify_le_iff₂_of_complete
    (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) (accepts : C → Bool) {δ : ℝ≥0∞} (hδ : δ < 1)
    (h₂ : sig₂.Complete ProbCompRuntime.probComp δ) :
    (∀ A : NSAdversary (composite sig₁ sig₂ enc H ctx) (E × C) S₂,
      snsAdvantage (composite sig₁ sig₂ enc H ctx) Prod.snd (policyVerify accepts sig₂.verify) A ≤
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (nsReduction₂ sig₁ sig₂ enc H ctx A)) ↔ accepts ctx = false := by
  constructor
  · intro h
    cases hacc : accepts ctx
    · rfl
    · have h1 := one_sub_le_snsAdvantage_policyVerify_stripAdversary₂ sig₁ sig₂ enc H ctx q₀
        accepts hacc h₂
      have h2 := h (stripAdversary₂ sig₁ sig₂ enc H ctx q₀)
      rw [unforgeableAdvantage_nsReduction₂_stripAdversary₂] at h2
      exact absurd (tsub_eq_zero_iff_le.mp (le_zero_iff.mp (h1.trans h2))) (not_le.mpr hδ)
  · intro hacc A
    exact snsAdvantage_policyVerify_le₂ sig₁ sig₂ enc H ctx accepts hacc A

end composite

/-! ## RFC 10073 `MLDSA65-Ed25519-SHA512` -/

section rfc

variable {PKm SKm Sm PKe SKe Se : Type}
  (mldsa : SignatureAlg ProbComp (Bytes × Ctx) PKm SKm Sm)
  (ed : SignatureAlg ProbComp Bytes PKe SKe Se) (sha512 : Bytes → Digest)

/-- **The Prefix recognizer** (BHMS17's `R`; Ghinea et al.'s `U_label` complement; the test of
the RFC 10073 §9.4 guard): a byte string is flagged iff it starts with the 32-byte Prefix. -/
def Rprefix (m : Bytes) : Bool := rfcPrefix.isPrefixOf m

/-- Every message representative is flagged by `Rprefix`. -/
theorem Rprefix_mPrime (c : Ctx) (h : Digest) : Rprefix (mPrime c h) = true :=
  isPrefixOf_mPrime c h

/-- Non-triviality of `Rprefix` (BHMS17, §3): it does not flag everything; for example the empty
message, and every message not starting with the Prefix, is unflagged. -/
theorem Rprefix_nil : Rprefix [] = false := rfl

/-- Unflagged messages exist in abundance: every message whose first byte differs from the
Prefix's first byte `0x43`. -/
theorem Rprefix_cons_of_ne (b : UInt8) (m : Bytes) (hb : b ≠ 0x43) : Rprefix (b :: m) = false := by
  simp only [Rprefix, rfcPrefix, List.isPrefixOf, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  exact Or.inl (Ne.symm hb)

/-- The ML-DSA extraction `C.ExtPK(pk, ML-DSA)`: the abstract public key is `(pkEd, pkML)`. -/
abbrev extML : PKe × PKm → PKm := Prod.snd
/-- The Ed25519 extraction `C.ExtPK(pk, Ed25519)`. -/
abbrev extEd : PKe × PKm → PKe := Prod.fst

/-- The EUF-CMA forger against Ed25519 built from an Ed25519 non-separability adversary. -/
abbrev nsReductionEd (A : NSAdversary (scheme mldsa ed sha512) Bytes Se) :
    ed.UnforgeableAdversary :=
  nsReduction₁ ed mldsa mPrime sha512 labelCtx A

/-- The EUF-CMA forger against ML-DSA (over (message, context) pairs) built from an ML-DSA
non-separability adversary. -/
abbrev nsReductionML (A : NSAdversary (scheme mldsa ed sha512) (Bytes × Ctx) Sm) :
    mldsa.UnforgeableAdversary :=
  nsReduction₂ ed mldsa mPrime sha512 labelCtx A

/-! ### Theorem B: weak non-separability for both components -/

/-- **Paper 2, result 2, Theorem B1 (Ed25519 wNS).** RFC 10073 §9.2.3 ("WNS for both components"),
RFC 9955 §1.3.3, Janneck Def. 17 with the Prefix recognizer: for every classical adversary `A`,
`Adv_wNS(A) ≤ Adv_EUF(Ed25519, nsReductionEd A)`. No collision term, no injectivity, and no
hypothesis on ML-DSA or SHA-512. -/
theorem wnsAdvantage_ed25519_le (A : NSAdversary (scheme mldsa ed sha512) Bytes Se) :
    wnsAdvantage (scheme mldsa ed sha512) extEd ed.verify Rprefix A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (nsReductionEd mldsa ed sha512 A) :=
  wnsAdvantage_le₁ ed mldsa mPrime sha512 labelCtx Rprefix (fun q => Rprefix_mPrime q.1 _) A

/-- **Paper 2, result 2, Theorem B2 (ML-DSA wNS), Prefix recognizer** on the message of the
(message, context) pair: `Adv_wNS(A) ≤ Adv_EUF(ML-DSA, nsReductionML A)`. -/
theorem wnsAdvantage_mldsa_le (A : NSAdversary (scheme mldsa ed sha512) (Bytes × Ctx) Sm) :
    wnsAdvantage (scheme mldsa ed sha512) extML mldsa.verify (fun x => Rprefix x.1) A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (nsReductionML mldsa ed sha512 A) :=
  wnsAdvantage_le₂ ed mldsa mPrime sha512 labelCtx _ (fun q => Rprefix_mPrime q.1 _) A

/-- **Paper 2, result 2, Theorem B2′ (ML-DSA wNS), Label recognizer**: the recognizer flags the
ML-DSA context `Label` instead of the Prefix. -/
theorem wnsAdvantage_mldsa_le_label (A : NSAdversary (scheme mldsa ed sha512) (Bytes × Ctx) Sm) :
    wnsAdvantage (scheme mldsa ed sha512) extML mldsa.verify (fun x => decide (x.2 = labelCtx)) A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (nsReductionML mldsa ed sha512 A) :=
  wnsAdvantage_le₂ ed mldsa mPrime sha512 labelCtx _ (fun _ => decide_eq_true rfl) A

/-! ### Theorem C: strong non-separability for Ed25519 -/

/-- **The one-query Ed25519 stripping attack**: ask the composite signing oracle for a signature
on the empty message with the empty context, and output the Ed25519 half with
`M' = mPrime "" (SHA-512(""))`. -/
abbrev stripEd : NSAdversary (scheme mldsa ed sha512) Bytes Se :=
  stripAdversary₁ ed mldsa mPrime sha512 labelCtx (emptyCtx, [])

/-- The Ed25519 stripping attack against the plain RFC 8032 verifier succeeds exactly when an honest
Ed25519 signature on `M'` verifies (no hypothesis). -/
theorem snsAdvantage_stripEd :
    snsAdvantage (scheme mldsa ed sha512) extEd ed.verify (stripEd mldsa ed sha512) =
      𝒟[do
        let ks ← ed.keygen
        let σ ← ed.sign ks.1 ks.2 (mPrime emptyCtx (sha512 []))
        ed.verify ks.1 (mPrime emptyCtx (sha512 [])) σ] {true} :=
  snsAdvantage_stripAdversary₁ ed mldsa mPrime sha512 labelCtx (emptyCtx, []) ed.verify

/-- **Paper 2, result 2, Theorem C (Ed25519 sNS fails against plain RFC 8032 verifiers).** If
Ed25519 is perfectly complete (hypothesis H5: an honest Ed25519 signature always verifies, RFC 8032
§§5.1.6–5.1.7), the one-query attack `stripEd` wins the Ed25519 sNS game with probability exactly
`1`, for every ML-DSA and every SHA-512. Perfect completeness is an idealisation; the `δ`-version is
`one_sub_le_snsAdvantage_stripEd` (probability at least `1 - δ`), which the paper should cite. -/
theorem snsAdvantage_stripEd_eq_one (hed : ed.PerfectlyComplete ProbCompRuntime.probComp) :
    snsAdvantage (scheme mldsa ed sha512) extEd ed.verify (stripEd mldsa ed sha512) = 1 :=
  snsAdvantage_stripAdversary₁_eq_one ed mldsa mPrime sha512 labelCtx _ hed

/-- Theorem C with completeness error `δ`: success probability at least `1 - δ`. -/
theorem one_sub_le_snsAdvantage_stripEd {δ : ℝ≥0∞}
    (hed : ed.Complete ProbCompRuntime.probComp δ) :
    1 - δ ≤ snsAdvantage (scheme mldsa ed sha512) extEd ed.verify (stripEd mldsa ed sha512) :=
  one_sub_le_snsAdvantage_stripAdversary₁ ed mldsa mPrime sha512 labelCtx _ hed

/-- Theorem C, as the failure of the sNS bound: for a perfectly complete Ed25519, no bound
`Adv_sNS(A) ≤ Adv_EUF(Ed25519, nsReductionEd A)` holds against plain verifiers. This concerns one
named reduction and is weaker than the attack (`snsAdvantage_stripEd_eq_one`,
`one_sub_le_snsAdvantage_stripEd`); perfect completeness is an idealisation, see
`not_forall_snsAdvantage_ed25519_le_of_complete`. -/
theorem not_forall_snsAdvantage_ed25519_le (hed : ed.PerfectlyComplete ProbCompRuntime.probComp) :
    ¬ ∀ A : NSAdversary (scheme mldsa ed sha512) Bytes Se,
      snsAdvantage (scheme mldsa ed sha512) extEd ed.verify A ≤
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (nsReductionEd mldsa ed sha512 A) :=
  not_forall_snsAdvantage_le₁ ed mldsa mPrime sha512 labelCtx (emptyCtx, []) hed

/-- Theorem C, as the failure of the sNS bound, with completeness error: if Ed25519 has
completeness error `δ < 1`, no bound `Adv_sNS(A) ≤ Adv_EUF(Ed25519, nsReductionEd A)` holds
against plain verifiers. -/
theorem not_forall_snsAdvantage_ed25519_le_of_complete {δ : ℝ≥0∞} (hδ : δ < 1)
    (hed : ed.Complete ProbCompRuntime.probComp δ) :
    ¬ ∀ A : NSAdversary (scheme mldsa ed sha512) Bytes Se,
      snsAdvantage (scheme mldsa ed sha512) extEd ed.verify A ≤
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (nsReductionEd mldsa ed sha512 A) :=
  not_forall_snsAdvantage_le₁_of_complete ed mldsa mPrime sha512 labelCtx (emptyCtx, []) hδ hed

/-- Sanity check: the reduction built from `stripEd` has EUF-CMA advantage `0` (it replays). -/
theorem unforgeableAdvantage_nsReductionEd_stripEd :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
      (nsReductionEd mldsa ed sha512 (stripEd mldsa ed sha512)) = 0 :=
  unforgeableAdvantage_nsReduction₁_stripAdversary₁ ed mldsa mPrime sha512 labelCtx _

/-- Sanity check: `stripEd` never wins the Ed25519 wNS game (the Prefix recognizer flags its
output), so Theorem B1 is not contradicted by Theorem C. -/
theorem wnsAdvantage_ed25519_stripEd :
    wnsAdvantage (scheme mldsa ed sha512) extEd ed.verify Rprefix
      (stripEd mldsa ed sha512) = 0 := by
  rw [← snsAdvantage_guardVerify]
  exact snsAdvantage_guardVerify_stripAdversary₁ ed mldsa mPrime sha512 labelCtx _ Rprefix
    (Rprefix_mPrime _ _)

/-- **Paper 2, result 2, Theorem C′ (Ed25519 sNS against RFC 10073 §9.4-guarded verifiers).**
Against a stand-alone Ed25519 verifier that rejects every message starting with the Prefix, for
every classical adversary `A`, `Adv_sNS(A) ≤ Adv_EUF(Ed25519, nsReductionEd A)`. By definition
(`snsAdvantage_guardVerify`) this is Theorem B1, wNS with the Prefix recognizer: it is sNS relative
to the §9.4 verifier policy, not sNS against plain RFC 8032 verifiers (which fails, Theorem C). -/
theorem snsAdvantage_ed25519_guarded_le (A : NSAdversary (scheme mldsa ed sha512) Bytes Se) :
    snsAdvantage (scheme mldsa ed sha512) extEd (guardVerify Rprefix ed.verify) A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (nsReductionEd mldsa ed sha512 A) :=
  snsAdvantage_guardVerify_le₁ ed mldsa mPrime sha512 labelCtx Rprefix
    (fun q => Rprefix_mPrime q.1 _) A

/-- Sanity check: the §9.4 guard defeats `stripEd`. -/
theorem snsAdvantage_ed25519_guarded_stripEd :
    snsAdvantage (scheme mldsa ed sha512) extEd (guardVerify Rprefix ed.verify)
      (stripEd mldsa ed sha512) = 0 :=
  snsAdvantage_guardVerify_stripAdversary₁ ed mldsa mPrime sha512 labelCtx _ Rprefix
    (Rprefix_mPrime _ _)

/-! ### Theorem D: strong non-separability for ML-DSA, over context-policy verifiers

Over stand-alone verifiers that differ from ML-DSA.Verify only in their accepted-context set,
assuming ML-DSA EUF-CMA over (message, context) pairs and `δ`-completeness, sNS holds iff the
Label is refused (`snsSecure_mldsa_policy_iff` below). -/

/-- **The one-query ML-DSA stripping attack**: one composite query on `("", "")`, then output
the ML-DSA half as a stand-alone signature on `(M', Label)`. -/
abbrev stripML : NSAdversary (scheme mldsa ed sha512) (Bytes × Ctx) Sm :=
  stripAdversary₂ ed mldsa mPrime sha512 labelCtx (emptyCtx, [])

/-- **Paper 2, result 2, Theorem D1.** If the stand-alone ML-DSA verifier's accepted-context set
`accepts` refuses the Label (hypothesis H7), then for every classical adversary `A`,
`Adv_sNS(A) ≤ Adv_EUF(ML-DSA, nsReductionML A)`. By definition (`snsAdvantage_policyVerify`) this
is wNS with the recognizer "context refused": sNS relative to the verifier's context policy. -/
theorem snsAdvantage_mldsa_le_of_refuses (accepts : Ctx → Bool) (hacc : accepts labelCtx = false)
    (A : NSAdversary (scheme mldsa ed sha512) (Bytes × Ctx) Sm) :
    snsAdvantage (scheme mldsa ed sha512) extML (policyVerify accepts mldsa.verify) A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (nsReductionML mldsa ed sha512 A) :=
  snsAdvantage_policyVerify_le₂ ed mldsa mPrime sha512 labelCtx accepts hacc A

/-- **Paper 2, result 2, Theorem D2.** If the stand-alone ML-DSA verifier accepts the Label as a
context and ML-DSA is perfectly complete (hypothesis H6), the one-query attack `stripML` wins the
ML-DSA sNS game with probability exactly `1`. Perfect completeness of ML-DSA is an idealisation;
the paper should cite the `δ`-version `one_sub_le_snsAdvantage_stripML`. -/
theorem snsAdvantage_stripML_eq_one (accepts : Ctx → Bool) (hacc : accepts labelCtx = true)
    (hml : mldsa.PerfectlyComplete ProbCompRuntime.probComp) :
    snsAdvantage (scheme mldsa ed sha512) extML (policyVerify accepts mldsa.verify)
      (stripML mldsa ed sha512) = 1 :=
  snsAdvantage_policyVerify_stripAdversary₂_eq_one ed mldsa mPrime sha512 labelCtx _ accepts hacc
    hml

/-- Theorem D2 with completeness error `δ`: success probability at least `1 - δ`. -/
theorem one_sub_le_snsAdvantage_stripML (accepts : Ctx → Bool) (hacc : accepts labelCtx = true)
    {δ : ℝ≥0∞} (hml : mldsa.Complete ProbCompRuntime.probComp δ) :
    1 - δ ≤ snsAdvantage (scheme mldsa ed sha512) extML (policyVerify accepts mldsa.verify)
      (stripML mldsa ed sha512) :=
  one_sub_le_snsAdvantage_policyVerify_stripAdversary₂ ed mldsa mPrime sha512 labelCtx _ accepts
    hacc hml

/-- Sanity check: a verifier that refuses the Label defeats `stripML`. -/
theorem snsAdvantage_stripML_eq_zero (accepts : Ctx → Bool) (hacc : accepts labelCtx = false) :
    snsAdvantage (scheme mldsa ed sha512) extML (policyVerify accepts mldsa.verify)
      (stripML mldsa ed sha512) = 0 :=
  snsAdvantage_policyVerify_stripAdversary₂_eq_zero ed mldsa mPrime sha512 labelCtx _ accepts hacc

/-- Sanity check: the reduction built from `stripML` has EUF-CMA advantage `0` (it replays). -/
theorem unforgeableAdvantage_nsReductionML_stripML :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
      (nsReductionML mldsa ed sha512 (stripML mldsa ed sha512)) = 0 :=
  unforgeableAdvantage_nsReduction₂_stripAdversary₂ ed mldsa mPrime sha512 labelCtx _

/-- **Paper 2, result 2, Theorem D (both directions), relative to `nsReductionML`.** For a
perfectly complete ML-DSA and any accepted-context set `accepts` of the stand-alone verifier: the
sNS bound `Adv_sNS(A) ≤ Adv_EUF(ML-DSA, nsReductionML A)` holds for every adversary `A` if and only
if the verifier refuses the Label. Qualifiers: the left side is about the one named reduction
`nsReductionML`; the verifiers range only over context policies `policyVerify accepts`
(`guardedAllCtx` shows that outside this class a Label-accepting verifier can satisfy the bound);
perfect completeness is an idealisation (`forall_snsAdvantage_mldsa_le_iff_of_complete`). The
scheme-level iff is `snsSecure_mldsa_policy_iff`. -/
theorem forall_snsAdvantage_mldsa_le_iff (accepts : Ctx → Bool)
    (hml : mldsa.PerfectlyComplete ProbCompRuntime.probComp) :
    (∀ A : NSAdversary (scheme mldsa ed sha512) (Bytes × Ctx) Sm,
      snsAdvantage (scheme mldsa ed sha512) extML (policyVerify accepts mldsa.verify) A ≤
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (nsReductionML mldsa ed sha512 A)) ↔ accepts labelCtx = false :=
  forall_snsAdvantage_policyVerify_le_iff₂ ed mldsa mPrime sha512 labelCtx (emptyCtx, []) accepts
    hml

/-- **Theorem D (both directions), relative to `nsReductionML`, with completeness error**: as
`forall_snsAdvantage_mldsa_le_iff`, for an ML-DSA with completeness error `δ < 1`. -/
theorem forall_snsAdvantage_mldsa_le_iff_of_complete (accepts : Ctx → Bool) {δ : ℝ≥0∞}
    (hδ : δ < 1) (hml : mldsa.Complete ProbCompRuntime.probComp δ) :
    (∀ A : NSAdversary (scheme mldsa ed sha512) (Bytes × Ctx) Sm,
      snsAdvantage (scheme mldsa ed sha512) extML (policyVerify accepts mldsa.verify) A ≤
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (nsReductionML mldsa ed sha512 A)) ↔ accepts labelCtx = false :=
  forall_snsAdvantage_policyVerify_le_iff₂_of_complete ed mldsa mPrime sha512 labelCtx
    (emptyCtx, []) accepts hδ hml

/-- FIPS 204's default verifier policy: only the empty context. -/
def fipsDefaultCtx (c : Ctx) : Bool := c.1.isEmpty

/-- The FIPS 204 default policy refuses the Label. -/
theorem fipsDefaultCtx_labelCtx : fipsDefaultCtx labelCtx = false := rfl

/-- **RFC 10073 §9.2.3's "limited SNS" for ML-DSA**: against stand-alone ML-DSA verifiers that use
FIPS 204's default (empty) context, sNS holds up to ML-DSA EUF-CMA. This is D1 with `Γ = {""}`
(wNS by definition), and it is the reading of Janneck's context-free sNS game in which ML-DSA is
the context-free scheme with FIPS 204's default context: under that reading the literal sNS
holds. -/
theorem snsAdvantage_mldsa_fipsDefault_le
    (A : NSAdversary (scheme mldsa ed sha512) (Bytes × Ctx) Sm) :
    snsAdvantage (scheme mldsa ed sha512) extML (policyVerify fipsDefaultCtx mldsa.verify) A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (nsReductionML mldsa ed sha512 A) :=
  snsAdvantage_mldsa_le_of_refuses mldsa ed sha512 fipsDefaultCtx fipsDefaultCtx_labelCtx A

/-- A verifier that accepts every context is the plain ML-DSA verifier. -/
theorem policyVerify_true {PK' S' : Type} (ver : PK' → Bytes × Ctx → S' → ProbComp Bool) :
    policyVerify (fun _ => true) ver = ver := rfl

/-- **Janneck's literal sNS for ML-DSA with contexts fails** (the reading in which ML-DSA is the
scheme over (message, context) pairs and every context is accepted; under the other reading, a
context-free ML-DSA with FIPS 204's default context, it holds: `snsAdvantage_mldsa_fipsDefault_le`):
against the plain ML-DSA verifier, `stripML` wins with probability `1` if ML-DSA is perfectly
complete. Perfect completeness is an idealisation; see
`one_sub_le_snsAdvantage_mldsa_plain_stripML`. -/
theorem snsAdvantage_mldsa_plain_stripML (hml : mldsa.PerfectlyComplete ProbCompRuntime.probComp) :
    snsAdvantage (scheme mldsa ed sha512) extML mldsa.verify (stripML mldsa ed sha512) = 1 := by
  rw [← policyVerify_true mldsa.verify]
  exact snsAdvantage_stripML_eq_one mldsa ed sha512 _ rfl hml

/-- Janneck's literal sNS for ML-DSA with contexts fails, with completeness error: against the
plain ML-DSA verifier, `stripML` wins with probability at least `1 - δ` if ML-DSA has completeness
error `δ`. -/
theorem one_sub_le_snsAdvantage_mldsa_plain_stripML {δ : ℝ≥0∞}
    (hml : mldsa.Complete ProbCompRuntime.probComp δ) :
    1 - δ ≤ snsAdvantage (scheme mldsa ed sha512) extML mldsa.verify (stripML mldsa ed sha512) := by
  rw [← policyVerify_true mldsa.verify]
  exact one_sub_le_snsAdvantage_stripML mldsa ed sha512 _ rfl hml

/-! ### Non-vacuity of the RFC 10073 games -/

/-- Non-vacuity: the Ed25519 wNS game with the Prefix recognizer can be won (with probability one
by the constant adversary on the empty message, against a verifier that accepts everything). -/
theorem wnsAdvantage_ed25519_const (σ₀ : Se) (hver : ∀ pk x σ, ed.verify pk x σ = pure true) :
    wnsAdvantage (scheme mldsa ed sha512) extEd ed.verify Rprefix
      (NSAdversary.const (scheme mldsa ed sha512) [] σ₀) = 1 :=
  wnsAdvantage_const _ _ _ _ _ _ Rprefix_nil hver

/-- Non-vacuity: the ML-DSA sNS game under the FIPS 204 default policy can be won (with
probability one by the constant adversary on `("", "")`, against a verifier that accepts
everything). -/
theorem snsAdvantage_mldsa_fipsDefault_const (σ₀ : Sm)
    (hver : ∀ pk x σ, mldsa.verify pk x σ = pure true) :
    snsAdvantage (scheme mldsa ed sha512) extML (policyVerify fipsDefaultCtx mldsa.verify)
      (NSAdversary.const (scheme mldsa ed sha512) ([], emptyCtx) σ₀) = 1 := by
  rw [snsAdvantage_policyVerify]
  exact wnsAdvantage_const _ _ _ _ _ _ rfl hver

/-- A toy scheme that accepts everything. It witnesses that the completeness hypotheses H5 and H6
of the attacks are satisfiable (it is not a secure scheme). -/
def acceptAll (X : Type) : SignatureAlg ProbComp X Unit Unit Unit where
  keygen := pure ((), ())
  sign _ _ _ := pure ()
  verify _ _ _ := pure true

/-- Satisfiability of H5/H6: `acceptAll` is perfectly complete. -/
theorem perfectlyComplete_acceptAll (X : Type) :
    (acceptAll X).PerfectlyComplete ProbCompRuntime.probComp := by
  rw [perfectlyComplete_iff_forall_mem_support]
  intro _ _ _ _ _ _ v hv
  simpa [acceptAll] using hv

/-- Non-vacuity of Theorems C and D2 together: with perfectly complete components (here the toy
schemes) both stripping attacks succeed with probability one, for every SHA-512 stand-in. -/
theorem stripAttacks_nonvacuous (sha512 : Bytes → Digest) :
    snsAdvantage (scheme (acceptAll (Bytes × Ctx)) (acceptAll Bytes) sha512) extEd
        (acceptAll Bytes).verify (stripEd (acceptAll (Bytes × Ctx)) (acceptAll Bytes) sha512) = 1 ∧
      snsAdvantage (scheme (acceptAll (Bytes × Ctx)) (acceptAll Bytes) sha512) extML
        (acceptAll (Bytes × Ctx)).verify
        (stripML (acceptAll (Bytes × Ctx)) (acceptAll Bytes) sha512) = 1 :=
  ⟨snsAdvantage_stripEd_eq_one _ _ _ (perfectlyComplete_acceptAll _),
    snsAdvantage_mldsa_plain_stripML _ _ _ (perfectlyComplete_acceptAll _)⟩

/-! ### Theorem D as one statement: sNS for ML-DSA over context-policy verifiers

The paper's "iff" for ML-DSA, with its three qualifiers explicit:

* (a) the stand-alone verifier differs from FIPS 204 ML-DSA.Verify only in its set `Γ` of accepted
  contexts (`policyVerify Γ mldsa.verify`);
* (b) ML-DSA is EUF-CMA over (message, context) pairs, here as `ε`-security against a class `𝓑`
  of forgers that contains the reductions `nsReductionML A` of the adversaries `A ∈ 𝒜` (for
  instance, polynomial-time adversaries: the reduction adds only key generation and signing);
* (c) ML-DSA has completeness error `δ`, with `ε + δ < 1`, and `𝒜` contains the one-query attack
  `stripML`.

Then sNS for ML-DSA is `ε`-secure against `𝒜` iff `Label ∉ Γ` (`snsSecure_mldsa_policy_iff`). The
statement does not refer to one named reduction on its left side. Qualifier (a) cannot be dropped:
`guardedAllCtx` accepts the Label and is `ε`-secure all the same (`snsSecure_guardedAllCtx`). -/

/-- **Paper 2, result 2, Theorem D, D1 and D2 combined** (for one context policy `accepts`): if
the verifier refuses the Label, every adversary's sNS advantage is bounded by the EUF-CMA
advantage of its reduction against ML-DSA (over (message, context) pairs); if it accepts the Label,
the one-query attack `stripML` wins with probability at least `1 - δ` (ML-DSA with completeness
error `δ`), although its reduction has EUF-CMA advantage `0`. -/
theorem snsAdvantage_mldsa_policy_dichotomy (accepts : Ctx → Bool) {δ : ℝ≥0∞}
    (hml : mldsa.Complete ProbCompRuntime.probComp δ) :
    (accepts labelCtx = false → ∀ A : NSAdversary (scheme mldsa ed sha512) (Bytes × Ctx) Sm,
        snsAdvantage (scheme mldsa ed sha512) extML (policyVerify accepts mldsa.verify) A ≤
          SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
            (nsReductionML mldsa ed sha512 A)) ∧
      (accepts labelCtx = true →
        1 - δ ≤ snsAdvantage (scheme mldsa ed sha512) extML (policyVerify accepts mldsa.verify)
            (stripML mldsa ed sha512) ∧
          SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
            (nsReductionML mldsa ed sha512 (stripML mldsa ed sha512)) = 0) :=
  ⟨fun hacc A => snsAdvantage_mldsa_le_of_refuses mldsa ed sha512 accepts hacc A,
    fun hacc => ⟨one_sub_le_snsAdvantage_stripML mldsa ed sha512 accepts hacc hml,
      unforgeableAdvantage_nsReductionML_stripML mldsa ed sha512⟩⟩

/-- **Paper 2, result 2, Theorem D as an iff (scheme level).** Let the stand-alone ML-DSA verifier
be FIPS 204 ML-DSA.Verify restricted to the accepted-context set `accepts` (qualifier (a)). Let
`𝒜` be a class of sNS adversaries that contains the one-query attack `stripML`, and `𝓑` a class
of ML-DSA forgers (over (message, context) pairs) that contains the reduction `nsReductionML A` of
every `A ∈ 𝒜`, such that ML-DSA is `ε`-EUF-CMA against `𝓑` (qualifier (b)). Let ML-DSA have
completeness error `δ` (VCVio's `SignatureAlg.Complete`) with `ε + δ < 1` (qualifier (c)). Then
**every `A ∈ 𝒜` has ML-DSA sNS advantage at most `ε` if and only if the verifier refuses the
Label.** The direction `←` is D1 (no completeness needed); the direction `→` is D2 (`stripML`
wins with probability at least `1 - δ > ε`). -/
theorem snsSecure_mldsa_policy_iff (accepts : Ctx → Bool)
    (𝒜 : Set (NSAdversary (scheme mldsa ed sha512) (Bytes × Ctx) Sm))
    (𝓑 : Set mldsa.UnforgeableAdversary) {ε δ : ℝ≥0∞}
    (hred : ∀ A ∈ 𝒜, nsReductionML mldsa ed sha512 A ∈ 𝓑)
    (heuf : ∀ B ∈ 𝓑, SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp B ≤ ε)
    (hstrip : stripML mldsa ed sha512 ∈ 𝒜)
    (hml : mldsa.Complete ProbCompRuntime.probComp δ) (hεδ : ε + δ < 1) :
    (∀ A ∈ 𝒜,
      snsAdvantage (scheme mldsa ed sha512) extML (policyVerify accepts mldsa.verify) A ≤ ε) ↔
      accepts labelCtx = false := by
  constructor
  · intro h
    cases hacc : accepts labelCtx
    · rfl
    · have h1 := (one_sub_le_snsAdvantage_stripML mldsa ed sha512 accepts hacc hml).trans
        (h _ hstrip)
      exact absurd h1 (not_le.mpr (lt_tsub_iff_right.mpr hεδ))
  · intro hacc A hA
    exact (snsAdvantage_mldsa_le_of_refuses mldsa ed sha512 accepts hacc A).trans
      (heuf _ (hred A hA))

/-- Non-vacuity of `snsSecure_mldsa_policy_iff`: its hypotheses are jointly satisfiable (with
`ε = δ = 0`, the toy ML-DSA `acceptAll`, `𝒜 = {stripML}` and `𝓑` the singleton of its reduction),
so both sides of the iff are realised: true for `fipsDefaultCtx`, false for the all-accepting
policy. -/
theorem snsSecure_mldsa_policy_iff_nonvacuous (sha512 : Bytes → Digest) :
    ∃ (𝒜 : Set (NSAdversary (scheme (acceptAll (Bytes × Ctx)) (acceptAll Bytes) sha512)
        (Bytes × Ctx) Unit)) (𝓑 : Set (acceptAll (Bytes × Ctx)).UnforgeableAdversary),
      (∀ A ∈ 𝒜, nsReductionML (acceptAll (Bytes × Ctx)) (acceptAll Bytes) sha512 A ∈ 𝓑) ∧
      (∀ B ∈ 𝓑, SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp B ≤ 0) ∧
      stripML (acceptAll (Bytes × Ctx)) (acceptAll Bytes) sha512 ∈ 𝒜 ∧
      (acceptAll (Bytes × Ctx)).Complete ProbCompRuntime.probComp 0 ∧ (0 : ℝ≥0∞) + 0 < 1 := by
  refine ⟨{stripML (acceptAll (Bytes × Ctx)) (acceptAll Bytes) sha512},
    {nsReductionML (acceptAll (Bytes × Ctx)) (acceptAll Bytes) sha512
      (stripML (acceptAll (Bytes × Ctx)) (acceptAll Bytes) sha512)}, ?_, ?_, rfl, ?_, by simp⟩
  · intro A hA
    rw [Set.mem_singleton_iff] at hA
    subst hA
    rfl
  · intro B hB
    rw [Set.mem_singleton_iff] at hB
    subst hB
    rw [unforgeableAdvantage_nsReductionML_stripML]
  · exact (SignatureAlg.perfectlyComplete_iff_complete_zero _ _).1 (perfectlyComplete_acceptAll _)

/-- A stand-alone ML-DSA verifier outside the context-policy class (referee ref7): it accepts
**every** context, the Label included, but rejects messages that start with the Prefix (a
§9.4-style guard on the ML-DSA side). -/
def guardedAllCtx : PKm → Bytes × Ctx → Sm → ProbComp Bool :=
  guardVerify (fun x => Rprefix x.1) mldsa.verify

/-- `guardedAllCtx` accepts the Label as a context: on any message not starting with the Prefix it
is the plain verifier with context `Label`. -/
theorem guardedAllCtx_label (pk : PKm) (m : Bytes) (hm : Rprefix m = false) (σ : Sm) :
    guardedAllCtx mldsa pk (m, labelCtx) σ = mldsa.verify pk (m, labelCtx) σ := by
  simp [guardedAllCtx, guardVerify, hm]

/-- **The context-policy qualifier of Theorem D is necessary** (referee ref7): although
`guardedAllCtx` accepts the Label, the sNS bound `Adv_sNS(A) ≤ Adv_EUF(ML-DSA, nsReductionML A)`
holds against it for every adversary. By definition (`snsAdvantage_guardVerify`) this is Theorem
B2, wNS with the Prefix recognizer. -/
theorem snsAdvantage_guardedAllCtx_le (A : NSAdversary (scheme mldsa ed sha512) (Bytes × Ctx) Sm) :
    snsAdvantage (scheme mldsa ed sha512) extML (guardedAllCtx mldsa) A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (nsReductionML mldsa ed sha512 A) := by
  rw [guardedAllCtx, snsAdvantage_guardVerify]
  exact wnsAdvantage_mldsa_le mldsa ed sha512 A

/-- `stripML` never wins against `guardedAllCtx`. -/
theorem snsAdvantage_guardedAllCtx_stripML :
    snsAdvantage (scheme mldsa ed sha512) extML (guardedAllCtx mldsa)
      (stripML mldsa ed sha512) = 0 := by
  rw [guardedAllCtx, snsAdvantage_stripAdversary₂]
  refine evalDist_true_eq_zero fun b hb => ?_
  simp only [guardVerify, Rprefix_mPrime, prepare, ↓reduceIte, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨-, -, -, -, rfl⟩ := hb
  rfl

/-- The scheme-level form of `snsAdvantage_guardedAllCtx_le`: under the hypotheses (b) of
`snsSecure_mldsa_policy_iff`, sNS against the Label-accepting `guardedAllCtx` is `ε`-secure, so
the "only if" of `snsSecure_mldsa_policy_iff` fails outside the context-policy class. -/
theorem snsSecure_guardedAllCtx
    (𝒜 : Set (NSAdversary (scheme mldsa ed sha512) (Bytes × Ctx) Sm))
    (𝓑 : Set mldsa.UnforgeableAdversary) {ε : ℝ≥0∞}
    (hred : ∀ A ∈ 𝒜, nsReductionML mldsa ed sha512 A ∈ 𝓑)
    (heuf : ∀ B ∈ 𝓑, SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp B ≤ ε) :
    ∀ A ∈ 𝒜, snsAdvantage (scheme mldsa ed sha512) extML (guardedAllCtx mldsa) A ≤ ε :=
  fun A hA => (snsAdvantage_guardedAllCtx_le mldsa ed sha512 A).trans (heuf _ (hred A hA))

end rfc

end Rfc10073

end LeanRecords
