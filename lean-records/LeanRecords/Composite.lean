/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import LeanRecords.DualAnchor

/-!
# Composite signatures: paper 1, Section "Security of the hybrid construction"

This file machine-checks Theorem `thm:composite`, Proposition `prop:suf` (a), (b), (c) and
Proposition `prop:strip` of paper 1 (`paper/main.tex`), together with the injectivity of the
paper's byte encoding `Fmt`.

## Model

* **Components.** `sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁` signs byte strings `E` (Ed25519 in
  the paper). `sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂` signs pairs (message, context
  string), so its EUF-CMA and SUF-CMA games (VCVio's `SignatureAlg.unforgeableExperiment` and
  `SignatureAlg.strongUnforgeableExperiment`) are over (message, context) pairs, as for FIPS 204
  ML-DSA with a context string. Both are stateless and run in `ProbComp` (no random oracle).
* **Encoding.** The composite signs `(γ, m)` through `M' = enc γ (H m)` (`prepare`). The security
  theorems take any encoding `enc` that is injective in `(γ, δ)`; `Fmt_inj` proves that the
  paper's byte layout `"LatticeCore-Composite-v1" ‖ 0x00 ‖ len₈(s) ‖ s ‖ len₁₆(γ) ‖ γ ‖ δ` is
  injective under the paper's bounds `|s| < 256`, `|γ| ≤ 1024` (and 64-byte `δ`, which is not
  needed). `composite` is the LC-H1 construction; `single` is a single-component suite such as
  LC-C0.
* **Hash.** `H : M → Δ` is an unkeyed function. Collision resistance is used in the explicit
  reduction style: each bound contains `crAdvantage H C` (VCVio's
  `CollisionResistance.crAdvantage`, the probability that `C` outputs `x ≠ x'` with
  `H x = H x'`) for a concretely defined collision finder `C`, exactly as described in the
  paper's proofs (`collisionFinder`, `stripCollisionFinder`).
* **Adversaries are classical.** Adversaries and reductions are `OracleComp` programs with
  uniform coins and classical signing oracles (VCVio's model). Nothing here covers quantum
  adversaries or quantum oracle access, so the remark after `thm:composite` (quantum adversaries
  with classical signing queries) is not mechanised.
* **Resources.** Reductions are explicit and black-box in the adversary (`reduction₁`,
  `reduction₂`, `collisionFinder`, `stripReduction`, `stripCollisionFinder`). Query counts are
  preserved exactly (`queryCount_main₁`, `queryCount_main₂`, `queryCount_stripMain`): the number of
  signing queries of `B_i` has the same distribution as the number of signing queries of `A` in
  the simulated run. Running times are not mechanised.

## Main statements

* `unforgeableAdvantage_le` (Theorem `thm:composite`): for every EUF-CMA adversary `A` against
  the composite, `Adv(A) ≤ min (Adv_Sig₁(reduction₁ A)) (Adv_Sig₂(reduction₂ A)) +
  crAdvantage H (collisionFinder A)`. `lcH1_unforgeableAdvantage_le` is the case `enc = Fmt LC-H1`.
* `strongUnforgeableAdvantage_le` (`prop:suf` (a)): if `sig₁` signs deterministically
  (`SignsDeterministically`), the SUF-CMA advantage is at most the sum of the SUF-CMA advantages of
  the same two reductions plus the same collision term.
* `recoveryProb_le_strongUnforgeableAdvantage_add` and
  `recoveryProb_sub_le_strongUnforgeableAdvantage`, with `unforgeableAdvantage_recoveryAdversary`
  and `length_log_recoveryAdversary` (`prop:suf` (b)): from a key-recovery algorithm and the
  re-signing fact for `sig₁`, an adversary with one signing query wins SUF-CMA with probability at
  least the key-recovery probability minus the completeness error `δ₂` of `sig₂`, while its own
  EUF-CMA advantage is `0`. `recoveryProb_le_strongUnforgeableAdvantage` is the idealised case
  `δ₂ = 0` (`sig₂` perfectly complete).
* `mixAndMatch_le_strongUnforgeableAdvantage_add`, `mixAndMatch_sub_le_strongUnforgeableAdvantage`
  and `mixAndMatch_le_strongUnforgeableAdvantage_add'` (`prop:suf` (c)): if two independent
  signatures differ with probability at least `1 - ε₁` (resp. `1 - ε₂`) and the components have
  completeness errors `δ₁`, `δ₂`, the two-query mix-and-match adversary wins SUF-CMA with
  probability at least `(1 - ε₁) * (1 - ε₂) - (δ₁ + δ₂) ≥ 1 - (ε₁ + ε₂) - (δ₁ + δ₂)`.
  `mixAndMatch_le_strongUnforgeableAdvantage` and `mixAndMatch_le_strongUnforgeableAdvantage'` are
  the idealised case `δ₁ = δ₂ = 0` (both components perfectly complete).
* `stripAdvantage_le` (`prop:strip`, generic), `stripAdvantageEd_le` (Ed25519 component),
  `stripAdvantageML_le` (ML-DSA component with its context string), and the byte-level instances
  `lcC0_stripAdvantage_le` and `mlDSA_stripAdvantage_le`. `lcP1_stripAdvantage_le` is a
  hypothetical ML-DSA-65-only suite labelled LC-P1 that shares LC-H1's ML-DSA-65 key; the
  prototype's LC-P1 uses ML-DSA-87 and cannot share that key.
* Non-vacuity: `perfectlyComplete_composite`, `perfectlyComplete_single`,
  `perfectlyComplete_lcH1Scheme`, `perfectlyComplete_lcC0Scheme`; replaying an oracle answer never
  wins (`unforgeableAdvantage_replayAdversary`, `strongUnforgeableAdvantage_replayAdversary`,
  `stripAdvantage_stripReplayAdversary`); the EUF-CMA game is won with probability one when both
  components accept everything (`unforgeableAdvantage_trivialForger`). `LeanRecords.CompositeSanity`
  shows that the (b) hypotheses are jointly satisfiable (also with `δ₂ > 0` for a component that is
  not perfectly complete), that the stripping game can be won, and that the hypotheses `hdisj` of
  `stripAdvantage_le` and `SignsDeterministically` of `strongUnforgeableAdvantage_le` cannot be
  dropped.

## Hypotheses that stand in for facts about Ed25519 and ML-DSA

* `SignsDeterministically sig₁` (`prop:suf` (a)): Ed25519 signing (RFC 8032) is deterministic.
* In `prop:suf` (b): a key-recovery algorithm `recover` with a success predicate `good` (any
  classical probabilistic algorithm, with no running time modelled; Shor's algorithm in the paper
  only motivates it; recovering the secret scalar suffices) and `hreSign`: from good key material
  and an honest `σ₁` on `M'`, `reSign` computes a different `σ₁'` that verifies on `M'` (Ed25519
  with another nonce). ML-DSA correctness: `sig₂` has completeness error `δ₂`
  (VCVio's `SignatureAlg.Complete`).
* In `prop:suf` (c): `hd₁`, `hd₂`, two independent signatures on the same message differ with
  probability at least `1 - εᵢ` (hedged/randomised signing), and the components have completeness
  errors `δ₁`, `δ₂`.
* Perfect completeness (`δ = 0`) of ML-DSA is an idealisation: a finite `ProbComp` model of FIPS
  204 signing must cap its rejection loop (VCVio's ML-DSA model aborts after `maxAttempts`), so it
  rejects honest signatures with a small probability. The theorems with perfectly complete
  components are therefore stated as the idealised `δ = 0` case of the `δ` versions.
  `CompleteForAllKeys` is the per-key form of the completeness error; it implies VCVio's
  `SignatureAlg.Complete` (`CompleteForAllKeys.complete`), and its `δ = 0` case is perfect
  completeness (`completeForAllKeys_zero_iff`).
-/

open OracleSpec OracleComp ENNReal CollisionResistance

namespace LeanRecords

namespace Composite

/-! ## Encoding -/

/-- One-byte length prefix `len₈(s)`, the length of `s` as one byte (exact for `|s| < 256`). -/
def len8 (s : List UInt8) : List UInt8 := [UInt8.ofNat s.length]

/-- Two-byte big-endian length prefix `len₁₆(s)` (exact for `|s| < 2 ^ 16`), as in the
prototype's `wire.Builder.U16`. -/
def len16 (s : List UInt8) : List UInt8 :=
  [UInt8.ofNat (s.length / 256), UInt8.ofNat (s.length % 256)]

/-- The 24 ASCII bytes of `"LatticeCore-Composite-v1"`. -/
def domainPrefix : List UInt8 :=
  [0x4C, 0x61, 0x74, 0x74, 0x69, 0x63, 0x65, 0x43, 0x6F, 0x72, 0x65, 0x2D,
   0x43, 0x6F, 0x6D, 0x70, 0x6F, 0x73, 0x69, 0x74, 0x65, 0x2D, 0x76, 0x31]

/-- The paper's encoding on raw byte strings:
`Fmt(s, γ, δ) = "LatticeCore-Composite-v1" ‖ 0x00 ‖ len₈(s) ‖ s ‖ len₁₆(γ) ‖ γ ‖ δ`. -/
def fmtBytes (s γ δ : List UInt8) : List UInt8 :=
  domainPrefix ++ [0x00] ++ len8 s ++ s ++ len16 γ ++ γ ++ δ

/-- Equal one-byte prefixes of strings shorter than 256 bytes give equal lengths. -/
theorem length_eq_of_len8_eq {s s' : List UInt8} (hs : s.length < 256) (hs' : s'.length < 256)
    (h : len8 s = len8 s') : s.length = s'.length := by
  simp only [len8, List.cons.injEq, and_true] at h
  have := congrArg UInt8.toNat h
  rwa [UInt8.toNat_ofNat_of_lt' (by simpa [UInt8.size] using hs),
    UInt8.toNat_ofNat_of_lt' (by simpa [UInt8.size] using hs')] at this

/-- Equal two-byte prefixes of strings shorter than `2 ^ 16` bytes give equal lengths. -/
theorem length_eq_of_len16_eq {s s' : List UInt8} (hs : s.length < 65536)
    (hs' : s'.length < 65536) (h : len16 s = len16 s') : s.length = s'.length := by
  simp only [len16, List.cons.injEq, and_true] at h
  obtain ⟨h₁, h₂⟩ := h
  have e₁ := congrArg UInt8.toNat h₁
  have e₂ := congrArg UInt8.toNat h₂
  rw [UInt8.toNat_ofNat_of_lt' (by simp [UInt8.size]; omega),
    UInt8.toNat_ofNat_of_lt' (by simp [UInt8.size]; omega)] at e₁
  rw [UInt8.toNat_ofNat_of_lt' (by simp [UInt8.size]; omega),
    UInt8.toNat_ofNat_of_lt' (by simp [UInt8.size]; omega)] at e₂
  omega

/-- **Injectivity of the byte layout** for `|s| < 256` and `|γ| < 2 ^ 16`. This is stronger than
the paper's claim: it needs neither `|γ| ≤ 1024` nor a fixed length of `δ` (the last field). -/
theorem fmtBytes_inj {s γ δ s' γ' δ' : List UInt8} (hs : s.length < 256) (hs' : s'.length < 256)
    (hγ : γ.length < 65536) (hγ' : γ'.length < 65536)
    (h : fmtBytes s γ δ = fmtBytes s' γ' δ') : s = s' ∧ γ = γ' ∧ δ = δ' := by
  simp only [fmtBytes, List.append_assoc] at h
  have h₁ := List.append_cancel_left (List.append_cancel_left h)
  obtain ⟨h₂, h₃⟩ := List.append_inj h₁ (by simp [len8])
  obtain ⟨rfl, h₄⟩ := List.append_inj h₃ (length_eq_of_len8_eq hs hs' h₂)
  obtain ⟨h₅, h₆⟩ := List.append_inj h₄ (by simp [len16])
  obtain ⟨rfl, rfl⟩ := List.append_inj h₆ (length_eq_of_len16_eq hγ hγ' h₅)
  exact ⟨rfl, rfl, rfl⟩

/-- Suite identifiers: byte strings of length below 256. -/
abbrev SuiteId : Type := {s : List UInt8 // s.length < 256}
/-- Application contexts: byte strings of at most 1024 bytes, the paper's bound. -/
abbrev AppContext : Type := {γ : List UInt8 // γ.length ≤ 1024}
/-- 64-byte digests (SHA3-512 outputs). -/
abbrev Digest : Type := {δ : List UInt8 // δ.length = 64}

/-- The paper's `Fmt` on its typed domain. -/
def Fmt (s : SuiteId) (γ : AppContext) (δ : Digest) : List UInt8 := fmtBytes s.1 γ.1 δ.1

/-- Paper 1, Section "Composite signatures": **`Fmt` is injective** under the paper's length
bounds (`|s| < 256`, `|γ| ≤ 1024`, `|δ| = 64`). -/
theorem Fmt_inj {s s' : SuiteId} {γ γ' : AppContext} {δ δ' : Digest}
    (h : Fmt s γ δ = Fmt s' γ' δ') : s = s' ∧ γ = γ' ∧ δ = δ' := by
  obtain ⟨h₁, h₂, h₃⟩ := fmtBytes_inj s.2 s'.2 (by have := γ.2; omega) (by have := γ'.2; omega) h
  exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃⟩

/-- The ASCII bytes of the suite identifier `"LC-H1"`. -/
def lcH1 : SuiteId := ⟨[0x4C, 0x43, 0x2D, 0x48, 0x31], by decide⟩
/-- The ASCII bytes of the suite identifier `"LC-C0"`. -/
def lcC0 : SuiteId := ⟨[0x4C, 0x43, 0x2D, 0x43, 0x30], by decide⟩

/-- The suite identifiers of LC-C0 and LC-H1 differ. -/
theorem lcC0_ne_lcH1 : lcC0 ≠ lcH1 := by decide

/-! ## The composite scheme -/

variable {Γ M Δ E C PK₁ SK₁ S₁ PK₂ SK₂ S₂ : Type}

/-- The encoded message `M' = enc γ (H m)` of `(γ, m)`. For LC-H1, `enc = Fmt LC-H1`. -/
def prepare (enc : Γ → Δ → E) (H : M → Δ) (q : Γ × M) : E := enc q.1 (H q.2)

/-- **The LC-H1 composite** (paper 1, Definition "LC-H1 composite signature"), for generic
components and any encoding: key generation runs both key generators; `(γ, m)` is signed by
`σ₁ ← sig₁.sign sk₁ M'` and `σ₂ ← sig₂.sign sk₂ (M', ctx)` with `M' = enc γ (H m)`; verification
accepts iff both components accept. -/
def composite (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C) :
    SignatureAlg ProbComp (Γ × M) (PK₁ × PK₂) (SK₁ × SK₂) (S₁ × S₂) where
  keygen := do
    let ks₁ ← sig₁.keygen
    let ks₂ ← sig₂.keygen
    return ((ks₁.1, ks₂.1), (ks₁.2, ks₂.2))
  sign pk sk q := do
    let σ₁ ← sig₁.sign pk.1 sk.1 (prepare enc H q)
    let σ₂ ← sig₂.sign pk.2 sk.2 (prepare enc H q, ctx)
    return (σ₁, σ₂)
  verify pk q σ := do
    let v₁ ← sig₁.verify pk.1 (prepare enc H q) σ.1
    let v₂ ← sig₂.verify pk.2 (prepare enc H q, ctx) σ.2
    return (v₁ && v₂)

/-- Oracle interface of a forger against the composite: uniform coins and the signing oracle. -/
abbrev CompositeSpec (Γ M S₁ S₂ : Type) := unifSpec + ((Γ × M) →ₒ (S₁ × S₂))

/-- How `B₁` answers the forger: coins pass through; a signing query `q` is answered with
`B₁`'s own `sig₁` oracle on `M'` and a `sig₂` signature on `(M', ctx)` under `B₁`'s own key. -/
def handler₁ (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ)
    (ctx : C) (pk₂ : PK₂) (sk₂ : SK₂) :
    QueryImpl (CompositeSpec Γ M S₁ S₂) (OracleComp (unifSpec + (E →ₒ S₁))) where
  toFun
  | .inl n => liftM ((unifSpec + (E →ₒ S₁)).query (.inl n))
  | .inr q => do
      let σ₁ ← liftM ((unifSpec + (E →ₒ S₁)).query (.inr (prepare enc H q)))
      let σ₂ ← (liftM (sig₂.sign pk₂ sk₂ (prepare enc H q, ctx)) :
        OracleComp (unifSpec + (E →ₒ S₁)) S₂)
      return (σ₁, σ₂)

/-- A composite signing-log entry seen by `B₁`: the encoded message and the first signature. -/
def proj₁ (enc : Γ → Δ → E) (H : M → Δ) (e : (_ : Γ × M) × (S₁ × S₂)) : (_ : E) × S₁ :=
  ⟨prepare enc H e.1, e.2.1⟩

/-- Running the forger through `handler₁` against `sig₁`'s signing oracle is running it against
the composite signing oracle, with the log projected by `proj₁`. -/
theorem run_simulateQ_handler₁ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (pk₁ : PK₁) (sk₁ : SK₁) (pk₂ : PK₂) (sk₂ : SK₂) {α : Type}
    (oa : OracleComp (CompositeSpec Γ M S₁ S₂) α) :
    (simulateQ (unifSpec.passthrough + sig₁.signingOracle pk₁ sk₁)
        (simulateQ (handler₁ sig₂ enc H ctx pk₂ sk₂) oa)).run =
      Prod.map id (List.map (proj₁ enc H)) <$>
        (composite sig₁ sig₂ enc H ctx).runWithSigningOracle (pk₁, pk₂) (sk₁, sk₂) oa := by
  rw [← QueryImpl.simulateQ_compose, SignatureAlg.runWithSigningOracle_def]
  refine QueryImpl.run_simulateQ_map_log _ _ _ (fun t => ?_) oa
  rcases t with n | x
  · simp [handler₁]
  · have hlift := QueryImpl.run_simulateQ_passthrough_add_liftM
      (QueryImpl.withLogging ⟨sig₁.sign pk₁ sk₁⟩) (sig₂.sign pk₂ sk₂ (prepare enc H x, ctx))
    rw [QueryImpl.passthrough_add] at hlift
    simp [handler₁, composite, SignatureAlg.signingOracle, proj₁, hlift]

/-- The program of `B₁`: sample a `sig₂` key pair, run the forger through `handler₁`, and output
`(M'*, σ₁*)`. -/
def main₁ (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ)
    (ctx : C) (main : PK₁ × PK₂ → OracleComp (CompositeSpec Γ M S₁ S₂) ((Γ × M) × (S₁ × S₂)))
    (pk₁ : PK₁) : OracleComp (unifSpec + (E →ₒ S₁)) (E × S₁) := do
  let ks ← sig₂.keygen
  let r ← simulateQ (handler₁ sig₂ enc H ctx ks.1 ks.2) (main (pk₁, ks.1))
  return (prepare enc H r.1, r.2.1)

/-- **Simulation for `B₁`**: its run is the forger's run in the composite game, with outputs and
signing log projected to the first component. -/
theorem runWithSigningOracle_main₁ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (main : PK₁ × PK₂ → OracleComp (CompositeSpec Γ M S₁ S₂) ((Γ × M) × (S₁ × S₂)))
    (pk₁ : PK₁) (sk₁ : SK₁) :
    sig₁.runWithSigningOracle pk₁ sk₁ (main₁ sig₂ enc H ctx main pk₁) = (do
      let ks ← sig₂.keygen
      let r ← (composite sig₁ sig₂ enc H ctx).runWithSigningOracle (pk₁, ks.1) (sk₁, ks.2)
        (main (pk₁, ks.1))
      return ((prepare enc H r.1.1, r.1.2.1), r.2.map (proj₁ enc H))) := by
  have hkey := QueryImpl.run_simulateQ_passthrough_add_liftM
    (QueryImpl.withLogging ⟨sig₁.sign pk₁ sk₁⟩) sig₂.keygen
  simp only [SignatureAlg.runWithSigningOracle_def, main₁, SignatureAlg.signingOracle,
    simulateQ_bind, WriterT.run_bind']
  erw [hkey]
  simp only [bind_map_left]
  refine bind_congr fun ks => ?_
  have h := run_simulateQ_handler₁ sig₁ sig₂ enc H ctx pk₁ sk₁ ks.1 ks.2 (main (pk₁, ks.1))
  simp only [SignatureAlg.signingOracle] at h
  rw [h]
  simp [SignatureAlg.runWithSigningOracle_def, SignatureAlg.signingOracle, map_eq_bind_pure_comp,
    Prod.map, List.empty_eq]


/-- How `B₂` answers the forger: a signing query `q` is answered with a `sig₁` signature under
`B₂`'s own key and `B₂`'s `sig₂` oracle on `(M', ctx)`. -/
def handler₂ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁) (enc : Γ → Δ → E) (H : M → Δ)
    (ctx : C) (pk₁ : PK₁) (sk₁ : SK₁) :
    QueryImpl (CompositeSpec Γ M S₁ S₂) (OracleComp (unifSpec + ((E × C) →ₒ S₂))) where
  toFun
  | .inl n => liftM ((unifSpec + ((E × C) →ₒ S₂)).query (.inl n))
  | .inr q => do
      let σ₁ ← (liftM (sig₁.sign pk₁ sk₁ (prepare enc H q)) :
        OracleComp (unifSpec + ((E × C) →ₒ S₂)) S₁)
      let σ₂ ← liftM ((unifSpec + ((E × C) →ₒ S₂)).query (.inr (prepare enc H q, ctx)))
      return (σ₁, σ₂)

/-- A composite signing-log entry seen by `B₂`: `(M', ctx)` and the second signature. -/
def proj₂ (enc : Γ → Δ → E) (H : M → Δ) (ctx : C) (e : (_ : Γ × M) × (S₁ × S₂)) :
    (_ : E × C) × S₂ :=
  ⟨(prepare enc H e.1, ctx), e.2.2⟩

/-- Running the forger through `handler₂` against `sig₂`'s signing oracle is running it against
the composite signing oracle, with the log projected by `proj₂`. -/
theorem run_simulateQ_handler₂ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (pk₁ : PK₁) (sk₁ : SK₁) (pk₂ : PK₂) (sk₂ : SK₂) {α : Type}
    (oa : OracleComp (CompositeSpec Γ M S₁ S₂) α) :
    (simulateQ (unifSpec.passthrough + sig₂.signingOracle pk₂ sk₂)
        (simulateQ (handler₂ sig₁ enc H ctx pk₁ sk₁) oa)).run =
      Prod.map id (List.map (proj₂ enc H ctx)) <$>
        (composite sig₁ sig₂ enc H ctx).runWithSigningOracle (pk₁, pk₂) (sk₁, sk₂) oa := by
  rw [← QueryImpl.simulateQ_compose, SignatureAlg.runWithSigningOracle_def]
  refine QueryImpl.run_simulateQ_map_log _ _ _ (fun t => ?_) oa
  rcases t with n | x
  · simp [handler₂]
  · have hlift := QueryImpl.run_simulateQ_passthrough_add_liftM
      (QueryImpl.withLogging ⟨sig₂.sign pk₂ sk₂⟩) (sig₁.sign pk₁ sk₁ (prepare enc H x))
    rw [QueryImpl.passthrough_add] at hlift
    simp [handler₂, composite, SignatureAlg.signingOracle, proj₂, hlift]

/-- The program of `B₂`: sample a `sig₁` key pair, run the forger through `handler₂`, and output
`((M'*, ctx), σ₂*)`. -/
def main₂ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁) (enc : Γ → Δ → E) (H : M → Δ)
    (ctx : C) (main : PK₁ × PK₂ → OracleComp (CompositeSpec Γ M S₁ S₂) ((Γ × M) × (S₁ × S₂)))
    (pk₂ : PK₂) : OracleComp (unifSpec + ((E × C) →ₒ S₂)) ((E × C) × S₂) := do
  let ks ← sig₁.keygen
  let r ← simulateQ (handler₂ sig₁ enc H ctx ks.1 ks.2) (main (ks.1, pk₂))
  return ((prepare enc H r.1, ctx), r.2.2)

/-- **Simulation for `B₂`**: its run is the forger's run in the composite game, with outputs and
signing log projected to the second component. -/
theorem runWithSigningOracle_main₂ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (main : PK₁ × PK₂ → OracleComp (CompositeSpec Γ M S₁ S₂) ((Γ × M) × (S₁ × S₂)))
    (pk₂ : PK₂) (sk₂ : SK₂) :
    sig₂.runWithSigningOracle pk₂ sk₂ (main₂ sig₁ enc H ctx main pk₂) = (do
      let ks ← sig₁.keygen
      let r ← (composite sig₁ sig₂ enc H ctx).runWithSigningOracle (ks.1, pk₂) (ks.2, sk₂)
        (main (ks.1, pk₂))
      return (((prepare enc H r.1.1, ctx), r.1.2.2), r.2.map (proj₂ enc H ctx))) := by
  have hkey := QueryImpl.run_simulateQ_passthrough_add_liftM
    (QueryImpl.withLogging ⟨sig₂.sign pk₂ sk₂⟩) sig₁.keygen
  simp only [SignatureAlg.runWithSigningOracle_def, main₂, SignatureAlg.signingOracle,
    simulateQ_bind, WriterT.run_bind']
  erw [hkey]
  simp only [bind_map_left]
  refine bind_congr fun ks => ?_
  have h := run_simulateQ_handler₂ sig₁ sig₂ enc H ctx ks.1 ks.2 pk₂ sk₂ (main (ks.1, pk₂))
  simp only [SignatureAlg.signingOracle] at h
  rw [h]
  simp [SignatureAlg.runWithSigningOracle_def, SignatureAlg.signingOracle, map_eq_bind_pure_comp,
    Prod.map, List.empty_eq]

/-- **The EUF-CMA forger `B₁` against `sig₁`** of the proof of `thm:composite`. -/
def reduction₁ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (A : (composite sig₁ sig₂ enc H ctx).UnforgeableAdversary) : sig₁.UnforgeableAdversary where
  main := main₁ sig₂ enc H ctx A.main

/-- **The EUF-CMA forger `B₂` against `sig₂`** (over (message, context) pairs). -/
def reduction₂ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (A : (composite sig₁ sig₂ enc H ctx).UnforgeableAdversary) : sig₂.UnforgeableAdversary where
  main := main₂ sig₁ enc H ctx A.main

/-- Data of one run of the composite game: both key pairs, the forgery and the signing log. -/
abbrev RunData (Γ M PK₁ SK₁ S₁ PK₂ SK₂ S₂ : Type) : Type :=
  (PK₁ × SK₁) × (PK₂ × SK₂) × (((Γ × M) × (S₁ × S₂)) × QueryLog ((Γ × M) →ₒ (S₁ × S₂)))

/-- The run shared by all experiments: sample both key pairs and run the forger against the
composite signing oracle. -/
def compositeRun (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (main : PK₁ × PK₂ → OracleComp (CompositeSpec Γ M S₁ S₂) ((Γ × M) × (S₁ × S₂))) :
    ProbComp (RunData Γ M PK₁ SK₁ S₁ PK₂ SK₂ S₂) := do
  let ks₁ ← sig₁.keygen
  let ks₂ ← sig₂.keygen
  let r ← (composite sig₁ sig₂ enc H ctx).runWithSigningOracle (ks₁.1, ks₂.1) (ks₁.2, ks₂.2)
    (main (ks₁.1, ks₂.1))
  return (ks₁, ks₂, r)

open scoped Classical in
/-- The EUF-CMA experiment against the composite, over the shared run. -/
theorem experiment_eq (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (A : (composite sig₁ sig₂ enc H ctx).UnforgeableAdversary) :
    SignatureAlg.unforgeableExperiment A = compositeRun sig₁ sig₂ enc H ctx A.main >>= fun a => do
      let v₁ ← sig₁.verify a.1.1 (prepare enc H a.2.2.1.1) a.2.2.1.2.1
      let v₂ ← sig₂.verify a.2.1.1 (prepare enc H a.2.2.1.1, ctx) a.2.2.1.2.2
      return (!a.2.2.2.wasQueried a.2.2.1.1 && (v₁ && v₂)) := by
  simp only [SignatureAlg.unforgeableExperiment, composite, compositeRun, bind_assoc, pure_bind]
  congr!

open scoped Classical in
/-- The EUF-CMA experiment against `B₁`, over the shared run. -/
theorem experiment₁_eq (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (A : (composite sig₁ sig₂ enc H ctx).UnforgeableAdversary) :
    SignatureAlg.unforgeableExperiment (reduction₁ sig₁ sig₂ enc H ctx A) =
      compositeRun sig₁ sig₂ enc H ctx A.main >>= fun a => do
        let v₁ ← sig₁.verify a.1.1 (prepare enc H a.2.2.1.1) a.2.2.1.2.1
        return (!QueryLog.wasQueried (spec := E →ₒ S₁) (a.2.2.2.map (proj₁ enc H))
          (prepare enc H a.2.2.1.1) && v₁) := by
  simp only [SignatureAlg.unforgeableExperiment, reduction₁, runWithSigningOracle_main₁,
    compositeRun, bind_assoc, pure_bind]

open scoped Classical in
/-- The EUF-CMA experiment against `B₂` has the distribution of the shared run followed by
`sig₂` verification (its key generations run in the other order). -/
theorem evalDist_experiment₂_eq (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (A : (composite sig₁ sig₂ enc H ctx).UnforgeableAdversary) :
    𝒟[SignatureAlg.unforgeableExperiment (reduction₂ sig₁ sig₂ enc H ctx A)] =
      𝒟[compositeRun sig₁ sig₂ enc H ctx A.main >>= fun a => (do
        let v₂ ← sig₂.verify a.2.1.1 (prepare enc H a.2.2.1.1, ctx) a.2.2.1.2.2
        return (!QueryLog.wasQueried (spec := (E × C) →ₒ S₂) (a.2.2.2.map (proj₂ enc H ctx))
          (prepare enc H a.2.2.1.1, ctx) && v₂) : ProbComp Bool)] := by
  simp only [SignatureAlg.unforgeableExperiment, reduction₂, runWithSigningOracle_main₂,
    compositeRun, bind_assoc, pure_bind]
  rw [OracleComp.evalDist_bind_bind_swap (spec := unifSpec) sig₂.keygen sig₁.keygen]
  congr!

open scoped Classical in
/-- Dropping the `sig₂` verification can only increase the success probability. -/
theorem advantage_le_verify₁ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (A : (composite sig₁ sig₂ enc H ctx).UnforgeableAdversary) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp A ≤
      𝒟[compositeRun sig₁ sig₂ enc H ctx A.main >>= fun a => do
        let v₁ ← sig₁.verify a.1.1 (prepare enc H a.2.2.1.1) a.2.2.1.2.1
        return (!a.2.2.2.wasQueried a.2.2.1.1 && v₁)] {true} := by
  rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.probComp_evalDist, experiment_eq]
  refine evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true) fun a _ => ?_
  exact DualAnchor.evalDist_and_and_le_left _ _ _

open scoped Classical in
/-- Dropping the `sig₁` verification can only increase the success probability. -/
theorem advantage_le_verify₂ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (A : (composite sig₁ sig₂ enc H ctx).UnforgeableAdversary) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp A ≤
      𝒟[compositeRun sig₁ sig₂ enc H ctx A.main >>= fun a => do
        let v₂ ← sig₂.verify a.2.1.1 (prepare enc H a.2.2.1.1, ctx) a.2.2.1.2.2
        return (!a.2.2.2.wasQueried a.2.2.1.1 && v₂)] {true} := by
  rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.probComp_evalDist, experiment_eq]
  refine evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true) fun a _ => ?_
  exact DualAnchor.evalDist_and_and_le_right _ _ _

section collision

variable [DecidableEq Γ] [DecidableEq M] [DecidableEq Δ]

/-- The candidate collision of `C`: a queried `(γ_i, m_i)` with `γ_i = γ*`, `m_i ≠ m*` and
`H m_i = H m*`, paired with `m*`; the trivial pair `(m*, m*)` if there is none. -/
def collisionPair (H : M → Δ) (q : Γ × M) (qs : List (Γ × M)) : M × M :=
  match qs.find? (fun q' => decide (q'.1 = q.1 ∧ q'.2 ≠ q.2 ∧ H q'.2 = H q.2)) with
  | some q' => (q'.2, q.2)
  | none => (q.2, q.2)

/-- Whether `collisionPair` is a collision of `H` (the event `Coll` of the paper). -/
def collides (H : M → Δ) (q : Γ × M) (qs : List (Γ × M)) : Bool :=
  decide ((collisionPair H q qs).1 ≠ (collisionPair H q qs).2 ∧
    H (collisionPair H q qs).1 = H (collisionPair H q qs).2)

/-- Any queried `(γ_i, m_i)` with `γ_i = γ*`, `m_i ≠ m*` and `H m_i = H m*` makes `collides`
true. -/
theorem collides_of_mem (H : M → Δ) (q : Γ × M) (qs : List (Γ × M)) {q' : Γ × M}
    (hq' : q' ∈ qs) (h₁ : q'.1 = q.1) (h₂ : q'.2 ≠ q.2) (h₃ : H q'.2 = H q.2) :
    collides H q qs = true := by
  rw [collides, decide_eq_true_eq]
  unfold collisionPair
  cases hfind : qs.find? (fun q' => decide (q'.1 = q.1 ∧ q'.2 ≠ q.2 ∧ H q'.2 = H q.2)) with
  | none =>
    rw [List.find?_eq_none] at hfind
    exact absurd (decide_eq_true ⟨h₁, h₂, h₃⟩) (hfind q' hq')
  | some e' =>
    have hp := List.find?_some hfind
    simp only [decide_eq_true_eq] at hp
    exact ⟨hp.2.1, hp.2.2⟩

/-- Without a collision, a queried message with the same encoding as `q` is `q` itself
(injectivity of `enc`). -/
theorem eq_of_prepare_eq (enc : Γ → Δ → E) (H : M → Δ)
    (henc : ∀ γ δ γ' δ', enc γ δ = enc γ' δ' → γ = γ' ∧ δ = δ') (q : Γ × M)
    (qs : List (Γ × M)) (hc : collides H q qs = false) {q' : Γ × M}
    (hq' : q' ∈ qs) (hprep : prepare enc H q' = prepare enc H q) : q' = q := by
  obtain ⟨h₁, h₂⟩ := henc _ _ _ _ hprep
  by_contra hne
  have h₃ : q'.2 ≠ q.2 := fun h => hne (Prod.ext h₁ h)
  rw [collides_of_mem H q qs hq' h₁ h₃ h₂] at hc
  exact Bool.noConfusion hc

/-- **The collision finder `C`** of the proof of `thm:composite`: run `KG₁` and `KG₂`, run the
forger against the honest composite signing oracle, and return `collisionPair` on the recorded
queries. -/
def collisionFinder (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (main : PK₁ × PK₂ → OracleComp (CompositeSpec Γ M S₁ S₂) ((Γ × M) × (S₁ × S₂))) :
    CRAdversary M :=
  show ProbComp (M × M) from do
    let ks₁ ← sig₁.keygen
    let ks₂ ← sig₂.keygen
    let r ← (composite sig₁ sig₂ enc H ctx).runWithSigningOracle (ks₁.1, ks₂.1) (ks₁.2, ks₂.2)
      (main (ks₁.1, ks₂.1))
    return collisionPair H r.1.1 (r.2.map Sigma.fst)

/-- The collision experiment against `C` is the shared run followed by the test `Coll`. -/
theorem crExperiment_collisionFinder (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (main : PK₁ × PK₂ → OracleComp (CompositeSpec Γ M S₁ S₂) ((Γ × M) × (S₁ × S₂))) :
    crExperiment H (collisionFinder sig₁ sig₂ enc H ctx main) =
      compositeRun sig₁ sig₂ enc H ctx main >>= fun a =>
        pure (collides H a.2.2.1.1 (a.2.2.2.map Sigma.fst)) := by
  simp only [crExperiment, collisionFinder, compositeRun, bind_assoc, pure_bind, collides]

end collision

open scoped Classical in
/-- The bad-event step for `B₁`, for any bad event that covers the collision. -/
theorem unforgeableAdvantage_le_left_of_bad (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (A : (composite sig₁ sig₂ enc H ctx).UnforgeableAdversary)
    (bad : RunData Γ M PK₁ SK₁ S₁ PK₂ SK₂ S₂ → Bool)
    (hbad : ∀ a : RunData Γ M PK₁ SK₁ S₁ PK₂ SK₂ S₂, bad a = false →
      (∀ e ∈ a.2.2.2, e.1 ≠ a.2.2.1.1) →
        ∀ e ∈ a.2.2.2, prepare enc H e.1 ≠ prepare enc H a.2.2.1.1) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (reduction₁ sig₁ sig₂ enc H ctx A) +
        𝒟[compositeRun sig₁ sig₂ enc H ctx A.main >>= fun a => pure (bad a)] {true} := by
  refine (advantage_le_verify₁ sig₁ sig₂ enc H ctx A).trans ?_
  rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.probComp_evalDist, experiment₁_eq]
  refine OracleComp.evalDist_bind_and_le_add_of_not_bad _ _ bad _ _ fun a _ hc hw => ?_
  simp only [Bool.not_eq_true', QueryLog.wasQueried_eq_decide_mem_map_fst,
    decide_eq_false_iff_not, List.map_map, List.mem_map, Function.comp_apply, not_exists,
    not_and] at hw ⊢
  exact hbad a hc (fun e he h => hw e he h)


open scoped Classical in
/-- The bad-event step for `B₂`. -/
theorem unforgeableAdvantage_le_right_of_bad (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (A : (composite sig₁ sig₂ enc H ctx).UnforgeableAdversary)
    (bad : RunData Γ M PK₁ SK₁ S₁ PK₂ SK₂ S₂ → Bool)
    (hbad : ∀ a : RunData Γ M PK₁ SK₁ S₁ PK₂ SK₂ S₂, bad a = false →
      (∀ e ∈ a.2.2.2, e.1 ≠ a.2.2.1.1) →
        ∀ e ∈ a.2.2.2, prepare enc H e.1 ≠ prepare enc H a.2.2.1.1) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (reduction₂ sig₁ sig₂ enc H ctx A) +
        𝒟[compositeRun sig₁ sig₂ enc H ctx A.main >>= fun a => pure (bad a)] {true} := by
  refine (advantage_le_verify₂ sig₁ sig₂ enc H ctx A).trans ?_
  rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.probComp_evalDist,
    evalDist_experiment₂_eq]
  refine OracleComp.evalDist_bind_and_le_add_of_not_bad _ _ bad _ _ fun a _ hc hw => ?_
  simp only [Bool.not_eq_true', QueryLog.wasQueried_eq_decide_mem_map_fst,
    decide_eq_false_iff_not, List.map_map, List.mem_map, Function.comp_apply, not_exists,
    not_and] at hw ⊢
  exact fun e he h => hbad a hc (fun e he h => hw e he h) e he (congrArg Prod.fst h)

section main

variable [DecidableEq Γ] [DecidableEq M] [DecidableEq Δ]

/-- `Adv_cr_H(C) = Pr[Coll]`: the paper's "the simulation is perfect". -/
theorem crAdvantage_collisionFinder_eq (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (main : PK₁ × PK₂ → OracleComp (CompositeSpec Γ M S₁ S₂) ((Γ × M) × (S₁ × S₂))) :
    crAdvantage H (collisionFinder sig₁ sig₂ enc H ctx main) =
      𝒟[compositeRun sig₁ sig₂ enc H ctx main >>= fun a =>
        pure (collides H a.2.2.1.1 (a.2.2.2.map Sigma.fst))] {true} := by
  rw [crAdvantage, crExperiment_collisionFinder]

/-- Without a collision, a fresh composite message has a fresh encoding. -/
theorem not_collides_fresh (enc : Γ → Δ → E) (H : M → Δ)
    (henc : ∀ γ δ γ' δ', enc γ δ = enc γ' δ' → γ = γ' ∧ δ = δ') :
    ∀ a : RunData Γ M PK₁ SK₁ S₁ PK₂ SK₂ S₂, collides H a.2.2.1.1 (a.2.2.2.map Sigma.fst) = false →
      (∀ e ∈ a.2.2.2, e.1 ≠ a.2.2.1.1) →
        ∀ e ∈ a.2.2.2, prepare enc H e.1 ≠ prepare enc H a.2.2.1.1 :=
  fun _ hc hq e he hprep =>
    hq e he (eq_of_prepare_eq enc H henc _ _ hc (List.mem_map_of_mem he) hprep)

/-- Paper 1, Theorem `thm:composite`, the bound through `B₁`:
`Adv_C(A) ≤ Adv_Sig₁(B₁) + Adv_cr_H(C)`. -/
theorem unforgeableAdvantage_le_left (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (henc : ∀ γ δ γ' δ', enc γ δ = enc γ' δ' → γ = γ' ∧ δ = δ')
    (A : (composite sig₁ sig₂ enc H ctx).UnforgeableAdversary) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (reduction₁ sig₁ sig₂ enc H ctx A) +
        crAdvantage H (collisionFinder sig₁ sig₂ enc H ctx A.main) := by
  rw [crAdvantage_collisionFinder_eq]
  exact unforgeableAdvantage_le_left_of_bad sig₁ sig₂ enc H ctx A _
    (not_collides_fresh enc H henc)

/-- Paper 1, Theorem `thm:composite`, the bound through `B₂`:
`Adv_C(A) ≤ Adv_Sig₂(B₂) + Adv_cr_H(C)`, with `sig₂`'s EUF-CMA game over (message, context)
pairs. -/
theorem unforgeableAdvantage_le_right (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (henc : ∀ γ δ γ' δ', enc γ δ = enc γ' δ' → γ = γ' ∧ δ = δ')
    (A : (composite sig₁ sig₂ enc H ctx).UnforgeableAdversary) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (reduction₂ sig₁ sig₂ enc H ctx A) +
        crAdvantage H (collisionFinder sig₁ sig₂ enc H ctx A.main) := by
  rw [crAdvantage_collisionFinder_eq]
  exact unforgeableAdvantage_le_right_of_bad sig₁ sig₂ enc H ctx A _
    (not_collides_fresh enc H henc)

/-- **Paper 1, Theorem `thm:composite`.** For every (classical) EUF-CMA adversary `A` against the
composite and any injective encoding, the explicit black-box reductions `B₁ = reduction₁ A`,
`B₂ = reduction₂ A` and the explicit collision finder `C = collisionFinder A` satisfy
`Adv_C(A) ≤ min {Adv_Sig₁(B₁), Adv_Sig₂(B₂)} + Adv_cr_H(C)`. Each `B_i` makes as many signing
queries as `A` (`queryCount_main₁`, `queryCount_main₂`). -/
theorem unforgeableAdvantage_le (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (henc : ∀ γ δ γ' δ', enc γ δ = enc γ' δ' → γ = γ' ∧ δ = δ')
    (A : (composite sig₁ sig₂ enc H ctx).UnforgeableAdversary) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp A ≤
      min (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (reduction₁ sig₁ sig₂ enc H ctx A))
        (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (reduction₂ sig₁ sig₂ enc H ctx A)) +
        crAdvantage H (collisionFinder sig₁ sig₂ enc H ctx A.main) := by
  rw [← min_add_add_right]
  exact le_min (unforgeableAdvantage_le_left sig₁ sig₂ enc H ctx henc A)
    (unforgeableAdvantage_le_right sig₁ sig₂ enc H ctx henc A)

end main

/-- Every entry of a signing log is a possible output of the signing algorithm on its message. -/
theorem mem_support_sign_of_mem_log {X PK SK S α : Type} (sig : SignatureAlg ProbComp X PK SK S)
    (pk : PK) (sk : SK) (oa : OracleComp (unifSpec + (X →ₒ S)) α) :
    ∀ z ∈ support (sig.runWithSigningOracle pk sk oa), ∀ e ∈ z.2,
      e.2 ∈ support (sig.sign pk sk e.1) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro z hz e he
    simp [SignatureAlg.runWithSigningOracle_def] at hz
    subst hz
    simp at he
  | query_bind t k ih =>
    intro z hz e he
    rcases t with n | x
    · simp [SignatureAlg.runWithSigningOracle_def, SignatureAlg.signingOracle] at hz
      obtain ⟨i, hi⟩ := hz
      exact ih i z (by simpa [SignatureAlg.runWithSigningOracle_def,
        SignatureAlg.signingOracle] using hi) e he
    · simp [SignatureAlg.runWithSigningOracle_def, SignatureAlg.signingOracle] at hz
      obtain ⟨i, hi, a, b, hab, rfl⟩ := hz
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · simpa using hi
      · exact ih i (a, b) (by simpa [SignatureAlg.runWithSigningOracle_def,
          SignatureAlg.signingOracle] using hab) e he

/-- What a possible run of the composite game contains: honestly generated keys, and logged
signatures whose components are possible outputs of the component signers. -/
theorem mem_support_compositeRun (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (main : PK₁ × PK₂ → OracleComp (CompositeSpec Γ M S₁ S₂) ((Γ × M) × (S₁ × S₂)))
    {a : RunData Γ M PK₁ SK₁ S₁ PK₂ SK₂ S₂}
    (ha : a ∈ support (compositeRun sig₁ sig₂ enc H ctx main)) :
    a.1 ∈ support sig₁.keygen ∧ a.2.1 ∈ support sig₂.keygen ∧
      ∀ e ∈ a.2.2.2, e.2.1 ∈ support (sig₁.sign a.1.1 a.1.2 (prepare enc H e.1)) ∧
        e.2.2 ∈ support (sig₂.sign a.2.1.1 a.2.1.2 (prepare enc H e.1, ctx)) := by
  simp only [compositeRun, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ha
  obtain ⟨ks₁, h₁, ks₂, h₂, r, hr, rfl⟩ := ha
  refine ⟨h₁, h₂, fun e he => ?_⟩
  have := mem_support_sign_of_mem_log _ _ _ _ r hr e he
  simp only [composite, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at this
  obtain ⟨σ₁, hσ₁, σ₂, hσ₂, he'⟩ := this
  rw [he']
  exact ⟨hσ₁, hσ₂⟩

/-! ## Strong unforgeability (`prop:suf` (a)) -/

/-- **"`sig` signs deterministically"**: under every key pair that key generation can output, any
two possible signatures of the same message are equal (the signing distribution is a point mass). -/
def SignsDeterministically {X PK SK S : Type} (sig : SignatureAlg ProbComp X PK SK S) : Prop :=
  ∀ pk sk, (pk, sk) ∈ support sig.keygen → ∀ x, ∀ σ ∈ support (sig.sign pk sk x),
    ∀ σ' ∈ support (sig.sign pk sk x), σ = σ'

/-- `B₁` as a SUF-CMA forger against `sig₁`: the same program as `reduction₁`. -/
def strongReduction₁ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (A : (composite sig₁ sig₂ enc H ctx).StrongUnforgeableAdversary) :
    sig₁.StrongUnforgeableAdversary where
  main := main₁ sig₂ enc H ctx A.main

/-- `B₂` as a SUF-CMA forger against `sig₂`: the same program as `reduction₂`. -/
def strongReduction₂ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (A : (composite sig₁ sig₂ enc H ctx).StrongUnforgeableAdversary) :
    sig₂.StrongUnforgeableAdversary where
  main := main₂ sig₁ enc H ctx A.main

open scoped Classical in
/-- The SUF-CMA experiment against the composite, over the shared run. -/
theorem strongExperiment_eq (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (A : (composite sig₁ sig₂ enc H ctx).StrongUnforgeableAdversary) :
    SignatureAlg.strongUnforgeableExperiment A =
      compositeRun sig₁ sig₂ enc H ctx A.main >>= fun a => do
        let v₁ ← sig₁.verify a.1.1 (prepare enc H a.2.2.1.1) a.2.2.1.2.1
        let v₂ ← sig₂.verify a.2.1.1 (prepare enc H a.2.2.1.1, ctx) a.2.2.1.2.2
        return (!SignatureAlg.signingLogContains a.2.2.2 a.2.2.1.1 a.2.2.1.2 && (v₁ && v₂)) := by
  simp only [SignatureAlg.strongUnforgeableExperiment, composite, compositeRun, bind_assoc,
    pure_bind]
  congr!

open scoped Classical in
/-- The SUF-CMA experiment against `B₁`, over the shared run. -/
theorem strongExperiment₁_eq (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (A : (composite sig₁ sig₂ enc H ctx).StrongUnforgeableAdversary) :
    SignatureAlg.strongUnforgeableExperiment (strongReduction₁ sig₁ sig₂ enc H ctx A) =
      compositeRun sig₁ sig₂ enc H ctx A.main >>= fun a => do
        let v₁ ← sig₁.verify a.1.1 (prepare enc H a.2.2.1.1) a.2.2.1.2.1
        return (!SignatureAlg.signingLogContains (M := E) (S := S₁)
          (a.2.2.2.map (proj₁ enc H)) (prepare enc H a.2.2.1.1) a.2.2.1.2.1 && v₁) := by
  simp only [SignatureAlg.strongUnforgeableExperiment, strongReduction₁,
    runWithSigningOracle_main₁, compositeRun, bind_assoc, pure_bind]

open scoped Classical in
/-- The SUF-CMA experiment against `B₂` has the distribution of the shared run followed by
`sig₂` verification. -/
theorem evalDist_strongExperiment₂_eq (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (A : (composite sig₁ sig₂ enc H ctx).StrongUnforgeableAdversary) :
    𝒟[SignatureAlg.strongUnforgeableExperiment (strongReduction₂ sig₁ sig₂ enc H ctx A)] =
      𝒟[compositeRun sig₁ sig₂ enc H ctx A.main >>= fun a => (do
        let v₂ ← sig₂.verify a.2.1.1 (prepare enc H a.2.2.1.1, ctx) a.2.2.1.2.2
        return (!SignatureAlg.signingLogContains (M := E × C) (S := S₂)
          (a.2.2.2.map (proj₂ enc H ctx)) (prepare enc H a.2.2.1.1, ctx) a.2.2.1.2.2 && v₂) :
            ProbComp Bool)] := by
  simp only [SignatureAlg.strongUnforgeableExperiment, strongReduction₂,
    runWithSigningOracle_main₂, compositeRun, bind_assoc, pure_bind]
  rw [OracleComp.evalDist_bind_bind_swap (spec := unifSpec) sig₂.keygen sig₁.keygen]
  congr!

/-- If accepting `w` forces `w₁` or `w₂`, then accepting `w` and both verifications is at most
accepting `w₁` and the first plus accepting `w₂` and the second. -/
theorem evalDist_and_and_le_add (c₁ c₂ : ProbComp Bool) (w w₁ w₂ : Bool)
    (h : w = true → w₁ = true ∨ w₂ = true) :
    𝒟[do let v₁ ← c₁; let v₂ ← c₂; return (w && (v₁ && v₂))] {true} ≤
      𝒟[do let v₁ ← c₁; return (w₁ && v₁)] {true} +
        𝒟[do let v₂ ← c₂; return (w₂ && v₂)] {true} := by
  cases w
  · refine (le_of_eq ?_).trans zero_le
    simp
  · rcases h rfl with h₁ | h₂
    · subst h₁
      exact (DualAnchor.evalDist_and_and_le_left c₁ c₂ true).trans le_self_add
    · subst h₂
      exact (DualAnchor.evalDist_and_and_le_right c₁ c₂ true).trans le_add_self

open scoped Classical in
/-- The union bound behind `prop:suf` (a), for any bad event under which a fresh composite pair
is fresh for `B₁` or for `B₂`. -/
theorem strongUnforgeableAdvantage_le_of_bad (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (A : (composite sig₁ sig₂ enc H ctx).StrongUnforgeableAdversary)
    (bad : RunData Γ M PK₁ SK₁ S₁ PK₂ SK₂ S₂ → Bool)
    (hpt : ∀ a ∈ support (compositeRun sig₁ sig₂ enc H ctx A.main), bad a = false →
      (⟨a.2.2.1.1, a.2.2.1.2⟩ : (_ : Γ × M) × (S₁ × S₂)) ∉ a.2.2.2 →
        (⟨prepare enc H a.2.2.1.1, a.2.2.1.2.1⟩ : (_ : E) × S₁) ∉ a.2.2.2.map (proj₁ enc H) ∨
          (⟨(prepare enc H a.2.2.1.1, ctx), a.2.2.1.2.2⟩ : (_ : E × C) × S₂) ∉
            a.2.2.2.map (proj₂ enc H ctx)) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp A ≤
      SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
          (strongReduction₁ sig₁ sig₂ enc H ctx A) +
        SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
          (strongReduction₂ sig₁ sig₂ enc H ctx A) +
        𝒟[compositeRun sig₁ sig₂ enc H ctx A.main >>= fun a => pure (bad a)] {true} := by
  rw [SignatureAlg.strongUnforgeableAdvantage, SignatureAlg.strongUnforgeableAdvantage,
    SignatureAlg.strongUnforgeableAdvantage, ProbCompRuntime.probComp_evalDist,
    ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_evalDist, strongExperiment_eq,
    strongExperiment₁_eq, evalDist_strongExperiment₂_eq]
  have step₁ := evalDist_bind_apply_le_add_of_support (compositeRun sig₁ sig₂ enc H ctx A.main)
    (fun a => do
      let v₁ ← sig₁.verify a.1.1 (prepare enc H a.2.2.1.1) a.2.2.1.2.1
      let v₂ ← sig₂.verify a.2.1.1 (prepare enc H a.2.2.1.1, ctx) a.2.2.1.2.2
      return (!SignatureAlg.signingLogContains a.2.2.2 a.2.2.1.1 a.2.2.1.2 && (v₁ && v₂)))
    (fun a => do
      let v₁ ← sig₁.verify a.1.1 (prepare enc H a.2.2.1.1) a.2.2.1.2.1
      let v₂ ← sig₂.verify a.2.1.1 (prepare enc H a.2.2.1.1, ctx) a.2.2.1.2.2
      return ((!SignatureAlg.signingLogContains a.2.2.2 a.2.2.1.1 a.2.2.1.2 && !bad a) &&
        (v₁ && v₂)))
    (fun a => pure (bad a)) (measurableSet_singleton true) (fun a _ => by
      cases hb : bad a
      · simp only [Bool.not_false, Bool.and_true]
        exact le_self_add
      · rw [evalDist_pure, MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_singleton _)]
        exact MeasureTheory.prob_le_one.trans le_add_self)
  refine step₁.trans (add_le_add ?_ le_rfl)
  refine evalDist_bind_apply_le_add_of_support _ _ _ _ (measurableSet_singleton true)
    fun a ha => evalDist_and_and_le_add _ _ _ _ _ fun hw => ?_
  simp only [Bool.and_eq_true, Bool.not_eq_true', SignatureAlg.signingLogContains,
    decide_eq_false_iff_not] at hw ⊢
  exact hpt a ha hw.2 hw.1


section suf

variable [DecidableEq Γ] [DecidableEq M] [DecidableEq Δ]

/-- The combinatorial core of `prop:suf` (a): without a collision, and with `sig₁` deterministic,
a pair that the composite signing oracle never returned is fresh for `B₁` or for `B₂`. -/
theorem strong_fresh_of_not_collides (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (main : PK₁ × PK₂ → OracleComp (CompositeSpec Γ M S₁ S₂) ((Γ × M) × (S₁ × S₂)))
    (henc : ∀ γ δ γ' δ', enc γ δ = enc γ' δ' → γ = γ' ∧ δ = δ')
    (hdet : SignsDeterministically sig₁) :
    ∀ a ∈ support (compositeRun sig₁ sig₂ enc H ctx main),
      collides H a.2.2.1.1 (a.2.2.2.map Sigma.fst) = false →
      (⟨a.2.2.1.1, a.2.2.1.2⟩ : (_ : Γ × M) × (S₁ × S₂)) ∉ a.2.2.2 →
        (⟨prepare enc H a.2.2.1.1, a.2.2.1.2.1⟩ : (_ : E) × S₁) ∉ a.2.2.2.map (proj₁ enc H) ∨
          (⟨(prepare enc H a.2.2.1.1, ctx), a.2.2.1.2.2⟩ : (_ : E × C) × S₂) ∉
            a.2.2.2.map (proj₂ enc H ctx) := by
  intro a ha hc hfresh
  obtain ⟨hk₁, -, hlog⟩ := mem_support_compositeRun sig₁ sig₂ enc H ctx main ha
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨h₁, h₂⟩ := hcon
  obtain ⟨e, he, he₁⟩ := List.mem_map.1 h₁
  obtain ⟨e', he', he₂⟩ := List.mem_map.1 h₂
  simp only [proj₁, proj₂, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, and_true] at he₁ he₂
  have hq : e.1 = a.2.2.1.1 :=
    eq_of_prepare_eq enc H henc _ _ hc (List.mem_map_of_mem he) he₁.1
  have hq' : e'.1 = a.2.2.1.1 :=
    eq_of_prepare_eq enc H henc _ _ hc (List.mem_map_of_mem he') he₂.1
  have hee : e.1 = e'.1 := hq.trans hq'.symm
  have hσ₁ : e'.2.1 = e.2.1 :=
    hdet a.1.1 a.1.2 hk₁ (prepare enc H e'.1) e'.2.1 (hlog e' he').1 e.2.1
      (hee ▸ (hlog e he).1)
  apply hfresh
  obtain ⟨q', σ₁', σ₂'⟩ := e'
  subst hq'
  have : ((σ₁', σ₂') : S₁ × S₂) = a.2.2.1.2 := Prod.ext (hσ₁.trans he₁.2) he₂.2
  rw [← this]
  exact he'

/-- **Paper 1, Proposition `prop:suf` (a).** If `sig₁` signs deterministically, then for every
(classical) SUF-CMA adversary `A` against the composite and any injective encoding,
`Adv^suf_C(A) ≤ Adv^suf_Sig₁(B₁) + Adv^suf_Sig₂(B₂) + Adv_cr_H(C)` with the reductions and the
collision finder of `thm:composite`. (SUF-CMA of the components is what makes the bound useful; it
is not a hypothesis.) -/
theorem strongUnforgeableAdvantage_le (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (henc : ∀ γ δ γ' δ', enc γ δ = enc γ' δ' → γ = γ' ∧ δ = δ')
    (hdet : SignsDeterministically sig₁)
    (A : (composite sig₁ sig₂ enc H ctx).StrongUnforgeableAdversary) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp A ≤
      SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
          (strongReduction₁ sig₁ sig₂ enc H ctx A) +
        SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
          (strongReduction₂ sig₁ sig₂ enc H ctx A) +
        crAdvantage H (collisionFinder sig₁ sig₂ enc H ctx A.main) := by
  rw [crAdvantage_collisionFinder_eq]
  exact strongUnforgeableAdvantage_le_of_bad sig₁ sig₂ enc H ctx A _
    (strong_fresh_of_not_collides sig₁ sig₂ enc H ctx A.main henc hdet)

end suf

/-! ## Strong unforgeability needs both components: (b) key recovery -/

/-- The adversary of `prop:suf` (b): one signing query on `q₀` returns `(σ₁, σ₂)`; recover key
material `k` for `pk₁`; output `(q₀, (σ₁', σ₂))` with `σ₁' ← reSign pk₁ k M' σ₁`. -/
def recoveryAdversary (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    {K : Type} (recover : PK₁ → ProbComp K) (reSign : PK₁ → K → E → S₁ → ProbComp S₁)
    (q₀ : Γ × M) : (composite sig₁ sig₂ enc H ctx).StrongUnforgeableAdversary where
  main pk := do
    let σ ← (CompositeSpec Γ M S₁ S₂).query (.inr q₀)
    let k ← (liftM (recover pk.1) : OracleComp (CompositeSpec Γ M S₁ S₂) K)
    let σ₁' ← (liftM (reSign pk.1 k (prepare enc H q₀) σ.1) :
      OracleComp (CompositeSpec Γ M S₁ S₂) S₁)
    return (q₀, (σ₁', σ.2))

/-- The run of `recoveryAdversary`: one signing query, then key recovery and re-signing. -/
theorem run_recoveryAdversary (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    {K : Type} (recover : PK₁ → ProbComp K) (reSign : PK₁ → K → E → S₁ → ProbComp S₁)
    (q₀ : Γ × M) (pk : PK₁ × PK₂) (sk : SK₁ × SK₂) :
    (composite sig₁ sig₂ enc H ctx).runWithSigningOracle pk sk
        ((recoveryAdversary sig₁ sig₂ enc H ctx recover reSign q₀).main pk) = (do
      let σ ← (composite sig₁ sig₂ enc H ctx).sign pk sk q₀
      let k ← recover pk.1
      let σ₁' ← reSign pk.1 k (prepare enc H q₀) σ.1
      return ((q₀, (σ₁', σ.2)), [⟨q₀, σ⟩])) := by
  have hlift := fun {β : Type} (oa : ProbComp β) => QueryImpl.run_simulateQ_passthrough_add_liftM
    (QueryImpl.withLogging ⟨(composite sig₁ sig₂ enc H ctx).sign pk sk⟩) oa
  simp only [QueryImpl.passthrough_add] at hlift
  simp [SignatureAlg.runWithSigningOracle_def, SignatureAlg.signingOracle, recoveryAdversary, hlift]


/-- A Boolean computation that can only return `false` returns `true` with probability zero. -/
theorem evalDist_true_eq_zero {mx : ProbComp Bool} (h : ∀ x ∈ support mx, x = false) :
    𝒟[mx] {true} = 0 := by
  have h0 := (OracleComp.prEvent_eq_zero_iff mx (fun x => x = true)).2
    (fun x hx hx' => by simp [h x hx] at hx')
  rw [prEvent_eq_evalDist_of_discrete] at h0
  exact h0

/-- A Boolean computation that can only return `true` returns `true` with probability one. -/
theorem evalDist_true_eq_one {mx : ProbComp Bool} (h : ∀ x ∈ support mx, x = true) :
    𝒟[mx] {true} = 1 :=
  (evalDist_apply_setOf_eq_one_iff_forall_mem_support mx (· = true)).2 h

/-- A multiplicative comparison of continuations at every possible output of a common prefix
gives the same comparison after the prefix. -/
theorem evalDist_bind_mul_le {α β γ : Type} [MeasurableSpace β] [MeasurableSpace γ]
    (mx : ProbComp α) (f : α → ProbComp β) (g : α → ProbComp γ) {s : Set β} {t : Set γ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (c : ℝ≥0∞)
    (h : ∀ a ∈ support mx, 𝒟[f a] s * c ≤ 𝒟[g a] t) :
    𝒟[mx >>= f] s * c ≤ 𝒟[mx >>= g] t := by
  induction mx using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using h a (by simp)
  | query_bind q k ih =>
    let : MeasurableSpace (unifSpec.Range q) := ⊤
    rw [bind_assoc, bind_assoc, evalDist_bind_of_discrete, evalDist_bind_of_discrete,
      MeasureTheory.Measure.bind_apply hs Measurable.of_discrete.aemeasurable,
      MeasureTheory.Measure.bind_apply ht Measurable.of_discrete.aemeasurable,
      ← MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
    exact MeasureTheory.lintegral_mono fun u => ih u fun a ha =>
      h a (MonadAttach.mem_support_bind.mpr ⟨u, by simp, ha⟩)


open scoped Classical in
/-- The key-recovery probability: `Pr[(pk₁, sk₁) ← KG₁; k ← recover pk₁ : good pk₁ sk₁ k]`. -/
noncomputable def recoveryProb (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁) {K : Type}
    (recover : PK₁ → ProbComp K) (good : PK₁ → SK₁ → K → Prop) : ℝ≥0∞ :=
  𝒟[do
    let ks ← sig₁.keygen
    let k ← recover ks.1
    return decide (good ks.1 ks.2 k)] {true}

open scoped Classical in
/-- **Paper 1, Proposition `prop:suf` (b), the attack, idealised case `δ₂ = 0`.** Let `recover`
compute key material from `pk₁`: here `recover` is any classical probabilistic algorithm, and no
running time is modelled (Shor's algorithm in the paper only motivates it). Suppose the Ed25519
fact `hreSign`: from good key material and an honest `σ₁` on `M'`, `reSign` computes a different
`σ₁'` that verifies on `M'`. If `sig₂` is perfectly complete, the one-query adversary
`recoveryAdversary` wins SUF-CMA against the composite with probability at least the key-recovery
probability. Its EUF-CMA advantage is `0` (`unforgeableAdvantage_recoveryAdversary`), and EUF-CMA
of the composite still holds by `unforgeableAdvantage_le`.

Perfect completeness of `sig₂` idealises ML-DSA: no finite `ProbComp` model of FIPS 204 signing
satisfies it (the rejection loop must be capped). For an ML-DSA model with completeness error
`δ₂`, use `recoveryProb_le_strongUnforgeableAdvantage_add` (bound `recoveryProb - δ₂`). -/
theorem recoveryProb_le_strongUnforgeableAdvantage (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    {K : Type} (recover : PK₁ → ProbComp K) (reSign : PK₁ → K → E → S₁ → ProbComp S₁)
    (good : PK₁ → SK₁ → K → Prop) (q₀ : Γ × M)
    (hreSign : ∀ pk₁ sk₁, (pk₁, sk₁) ∈ support sig₁.keygen → ∀ k, good pk₁ sk₁ k →
      ∀ x σ₁, σ₁ ∈ support (sig₁.sign pk₁ sk₁ x) → ∀ σ₁' ∈ support (reSign pk₁ k x σ₁),
        σ₁' ≠ σ₁ ∧ ∀ v ∈ support (sig₁.verify pk₁ x σ₁'), v = true)
    (h₂ : sig₂.PerfectlyComplete ProbCompRuntime.probComp) :
    recoveryProb sig₁ recover good ≤
      SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
        (recoveryAdversary sig₁ sig₂ enc H ctx recover reSign q₀) := by
  rw [perfectlyComplete_iff_forall_mem_support] at h₂
  rw [SignatureAlg.strongUnforgeableAdvantage, ProbCompRuntime.probComp_evalDist, recoveryProb]
  simp only [SignatureAlg.strongUnforgeableExperiment, run_recoveryAdversary]
  simp only [composite, bind_assoc, pure_bind]
  refine evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true)
    fun ks₁ hks₁ => ?_
  refine le_evalDist_bind_apply_of_support _ _ (measurableSet_singleton true) fun ks₂ hks₂ => ?_
  refine le_evalDist_bind_apply_of_support _ _ (measurableSet_singleton true) fun σ₁ hσ₁ => ?_
  refine le_evalDist_bind_apply_of_support _ _ (measurableSet_singleton true) fun σ₂ hσ₂ => ?_
  refine evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true) fun k _ => ?_
  by_cases hg : good ks₁.1 ks₁.2 k
  · refine MeasureTheory.prob_le_one.trans (le_of_eq (evalDist_true_eq_one ?_).symm)
    intro b hb
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
    obtain ⟨σ₁', hσ₁', v₁, hv₁, v₂, hv₂, rfl⟩ := hb
    obtain ⟨hne, hver⟩ := hreSign ks₁.1 ks₁.2 hks₁ k hg _ σ₁ hσ₁ σ₁' hσ₁'
    simp [SignatureAlg.signingLogContains, hne, hver v₁ hv₁, h₂ ks₂.1 ks₂.2 hks₂ _ σ₂ hσ₂ v₂ hv₂]
  · simp [hg]

/-- Paper 1, Proposition `prop:suf` (b): the key-recovery adversary never wins EUF-CMA, since it
forges on its queried message. -/
theorem unforgeableAdvantage_recoveryAdversary (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    {K : Type} (recover : PK₁ → ProbComp K) (reSign : PK₁ → K → E → S₁ → ProbComp S₁)
    (q₀ : Γ × M) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
      (recoveryAdversary sig₁ sig₂ enc H ctx recover reSign q₀).toUnforgeableAdversary = 0 := by
  rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.probComp_evalDist]
  refine evalDist_true_eq_zero fun b hb => ?_
  simp only [SignatureAlg.unforgeableExperiment,
    SignatureAlg.StrongUnforgeableAdversary.toUnforgeableAdversary, run_recoveryAdversary,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨ks, -, r, hr, v, -, rfl⟩ := hb
  obtain ⟨σ, -, k, -, σ₁', -, rfl⟩ := hr
  simp [QueryLog.wasQueried_eq_decide_mem_map_fst]

/-- Paper 1, Proposition `prop:suf` (b): the key-recovery adversary makes exactly one signing
query. -/
theorem length_log_recoveryAdversary (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    {K : Type} (recover : PK₁ → ProbComp K) (reSign : PK₁ → K → E → S₁ → ProbComp S₁)
    (q₀ : Γ × M) (pk : PK₁ × PK₂) (sk : SK₁ × SK₂) :
    ∀ z ∈ support ((composite sig₁ sig₂ enc H ctx).runWithSigningOracle pk sk
        ((recoveryAdversary sig₁ sig₂ enc H ctx recover reSign q₀).main pk)), z.2.length = 1 := by
  intro z hz
  rw [run_recoveryAdversary] at hz
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨_, _, _, _, _, _, rfl⟩ := hz
  rfl

/-! ## Strong unforgeability needs both components: (c) mix and match -/

/-- The adversary of `prop:suf` (c): query `q₀` twice and output `(q₀, (σ₁, σ₂'))`. -/
def mixAndMatchAdversary (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) : (composite sig₁ sig₂ enc H ctx).StrongUnforgeableAdversary where
  main _ := do
    let σ ← (CompositeSpec Γ M S₁ S₂).query (.inr q₀)
    let σ' ← (CompositeSpec Γ M S₁ S₂).query (.inr q₀)
    return (q₀, (σ.1, σ'.2))

/-- The run of `mixAndMatchAdversary`: two signing queries on `q₀`. -/
theorem run_mixAndMatchAdversary (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) (pk : PK₁ × PK₂) (sk : SK₁ × SK₂) :
    (composite sig₁ sig₂ enc H ctx).runWithSigningOracle pk sk
        ((mixAndMatchAdversary sig₁ sig₂ enc H ctx q₀).main pk) = (do
      let σ ← (composite sig₁ sig₂ enc H ctx).sign pk sk q₀
      let σ' ← (composite sig₁ sig₂ enc H ctx).sign pk sk q₀
      return ((q₀, (σ.1, σ'.2)), [⟨q₀, σ⟩, ⟨q₀, σ'⟩])) := by
  simp [SignatureAlg.runWithSigningOracle_def, SignatureAlg.signingOracle, mixAndMatchAdversary]

open scoped Classical in
/-- **Paper 1, Proposition `prop:suf` (c), idealised case `δ₁ = δ₂ = 0`.** If both components
are perfectly complete and, for every honest key pair and message, two independent signatures
differ with probability at least `1 - ε₁` (for `sig₁`) and `1 - ε₂` (for `sig₂`), the two-query
mix-and-match adversary wins SUF-CMA against the composite with probability at least
`(1 - ε₁) * (1 - ε₂)`.

Perfect completeness idealises ML-DSA (no finite `ProbComp` model of FIPS 204 signing satisfies
it). For components with completeness errors `δ₁`, `δ₂`, use
`mixAndMatch_le_strongUnforgeableAdvantage_add` (bound `(1 - ε₁) * (1 - ε₂) - (δ₁ + δ₂)`). -/
theorem mixAndMatch_le_strongUnforgeableAdvantage (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) (ε₁ ε₂ : ℝ≥0∞)
    (h₁ : sig₁.PerfectlyComplete ProbCompRuntime.probComp)
    (h₂ : sig₂.PerfectlyComplete ProbCompRuntime.probComp)
    (hd₁ : ∀ pk sk, (pk, sk) ∈ support sig₁.keygen → ∀ x,
      1 - ε₁ ≤ 𝒟[do
        let σ ← sig₁.sign pk sk x
        let σ' ← sig₁.sign pk sk x
        return decide (σ ≠ σ')] {true})
    (hd₂ : ∀ pk sk, (pk, sk) ∈ support sig₂.keygen → ∀ y,
      1 - ε₂ ≤ 𝒟[do
        let σ ← sig₂.sign pk sk y
        let σ' ← sig₂.sign pk sk y
        return decide (σ ≠ σ')] {true}) :
    (1 - ε₁) * (1 - ε₂) ≤
      SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
        (mixAndMatchAdversary sig₁ sig₂ enc H ctx q₀) := by
  rw [perfectlyComplete_iff_forall_mem_support] at h₁ h₂
  rw [SignatureAlg.strongUnforgeableAdvantage, ProbCompRuntime.probComp_evalDist]
  simp only [SignatureAlg.strongUnforgeableExperiment, run_mixAndMatchAdversary]
  simp only [composite, bind_assoc, pure_bind]
  refine le_evalDist_bind_apply_of_support _ _ (measurableSet_singleton true) fun ks₁ hks₁ => ?_
  refine le_evalDist_bind_apply_of_support _ _ (measurableSet_singleton true) fun ks₂ hks₂ => ?_
  calc (1 - ε₁) * (1 - ε₂)
      ≤ 𝒟[do
          let s₁ ← sig₁.sign ks₁.1 ks₁.2 (prepare enc H q₀)
          let s₁' ← sig₁.sign ks₁.1 ks₁.2 (prepare enc H q₀)
          return decide (s₁ ≠ s₁')] {true} * (1 - ε₂) := by
        gcongr
        exact hd₁ ks₁.1 ks₁.2 hks₁ _
    _ ≤ 𝒟[do
          let s₁ ← sig₁.sign ks₁.1 ks₁.2 (prepare enc H q₀)
          let s₁' ← sig₁.sign ks₁.1 ks₁.2 (prepare enc H q₀)
          let s₂ ← sig₂.sign ks₂.1 ks₂.2 (prepare enc H q₀, ctx)
          let s₂' ← sig₂.sign ks₂.1 ks₂.2 (prepare enc H q₀, ctx)
          return decide (s₁ ≠ s₁' ∧ s₂ ≠ s₂')] {true} := by
        refine evalDist_bind_mul_le _ _ _ (measurableSet_singleton true)
          (measurableSet_singleton true) _ fun s₁ _ => ?_
        refine evalDist_bind_mul_le _ _ _ (measurableSet_singleton true)
          (measurableSet_singleton true) _ fun s₁' _ => ?_
        by_cases hne : s₁ = s₁'
        · simp [hne]
        · rw [evalDist_pure, MeasureTheory.Measure.dirac_apply_of_mem (by simpa using hne),
            one_mul]
          refine (hd₂ ks₂.1 ks₂.2 hks₂ (prepare enc H q₀, ctx)).trans (le_of_eq ?_)
          simp [hne]
    _ = 𝒟[do
          let s₁ ← sig₁.sign ks₁.1 ks₁.2 (prepare enc H q₀)
          let s₂ ← sig₂.sign ks₂.1 ks₂.2 (prepare enc H q₀, ctx)
          let s₁' ← sig₁.sign ks₁.1 ks₁.2 (prepare enc H q₀)
          let s₂' ← sig₂.sign ks₂.1 ks₂.2 (prepare enc H q₀, ctx)
          return decide (s₁ ≠ s₁' ∧ s₂ ≠ s₂')] {true} := by
        apply congrArg (fun μ : MeasureTheory.Measure Bool => μ {true})
        exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun s₁ _ =>
          OracleComp.evalDist_bind_bind_swap _ _ _
    _ ≤ _ := by
        refine evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true)
          fun s₁ hs₁ => ?_
        refine evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true)
          fun s₂ _ => ?_
        refine evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true)
          fun s₁' _ => ?_
        refine evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true)
          fun s₂' hs₂' => ?_
        by_cases hfr : s₁ ≠ s₁' ∧ s₂ ≠ s₂'
        · refine MeasureTheory.prob_le_one.trans (le_of_eq (evalDist_true_eq_one ?_).symm)
          intro b hb
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
          obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := hb
          have e₁ := h₁ ks₁.1 ks₁.2 hks₁ _ s₁ hs₁ v₁ hv₁
          have e₂ := h₂ ks₂.1 ks₂.2 hks₂ _ s₂' hs₂' v₂ hv₂
          simp [SignatureAlg.signingLogContains, e₁, e₂, hfr.1, Ne.symm hfr.2]
        · simp [hfr]

/-- `1 - (a + b) ≤ (1 - a) * (1 - b)` in `ℝ≥0∞`. -/
theorem one_sub_add_le_mul (a b : ℝ≥0∞) : 1 - (a + b) ≤ (1 - a) * (1 - b) := by
  have hfin : (1 : ℝ≥0∞) - a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  rw [ENNReal.mul_sub (fun _ _ => hfin), mul_one, tsub_add_eq_tsub_tsub]
  exact tsub_le_tsub_left (mul_le_of_le_one_left zero_le tsub_le_self) _

open scoped Classical in
/-- Paper 1, Proposition `prop:suf` (c), additive form, idealised case `δ₁ = δ₂ = 0` (both
components perfectly complete): the mix-and-match adversary wins with probability at least
`1 - (ε₁ + ε₂)`. With completeness errors, use `mixAndMatch_le_strongUnforgeableAdvantage_add'`. -/
theorem mixAndMatch_le_strongUnforgeableAdvantage' (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) (ε₁ ε₂ : ℝ≥0∞)
    (h₁ : sig₁.PerfectlyComplete ProbCompRuntime.probComp)
    (h₂ : sig₂.PerfectlyComplete ProbCompRuntime.probComp)
    (hd₁ : ∀ pk sk, (pk, sk) ∈ support sig₁.keygen → ∀ x,
      1 - ε₁ ≤ 𝒟[do
        let σ ← sig₁.sign pk sk x
        let σ' ← sig₁.sign pk sk x
        return decide (σ ≠ σ')] {true})
    (hd₂ : ∀ pk sk, (pk, sk) ∈ support sig₂.keygen → ∀ y,
      1 - ε₂ ≤ 𝒟[do
        let σ ← sig₂.sign pk sk y
        let σ' ← sig₂.sign pk sk y
        return decide (σ ≠ σ')] {true}) :
    1 - (ε₁ + ε₂) ≤
      SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
        (mixAndMatchAdversary sig₁ sig₂ enc H ctx q₀) :=
  (one_sub_add_le_mul ε₁ ε₂).trans
    (mixAndMatch_le_strongUnforgeableAdvantage sig₁ sig₂ enc H ctx q₀ ε₁ ε₂ h₁ h₂ hd₁ hd₂)

/-- Paper 1, Proposition `prop:suf` (c): the mix-and-match adversary makes exactly two signing
queries. -/
theorem length_log_mixAndMatchAdversary (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) (pk : PK₁ × PK₂) (sk : SK₁ × SK₂) :
    ∀ z ∈ support ((composite sig₁ sig₂ enc H ctx).runWithSigningOracle pk sk
        ((mixAndMatchAdversary sig₁ sig₂ enc H ctx q₀).main pk)), z.2.length = 2 := by
  intro z hz
  rw [run_mixAndMatchAdversary] at hz
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨_, _, _, _, rfl⟩ := hz
  rfl

/-! ## Completeness error: (b) and (c) for components that are not perfectly complete

`recoveryProb_le_strongUnforgeableAdvantage` and `mixAndMatch_le_strongUnforgeableAdvantage(')`
assume perfectly complete components, which no finite `ProbComp` model of FIPS 204 ML-DSA signing
satisfies: a finite model must cap the rejection loop and abort after finitely many attempts (as
VCVio's own ML-DSA model does), so honest signatures are rejected with a small probability `δ`.
The theorems below replace perfect completeness by VCVio's `SignatureAlg.Complete … δ` (an honest
signature on any fixed message, under freshly generated keys, verifies with probability at least
`1 - δ`) and lose exactly `δ` per component. The per-key notion `CompleteForAllKeys` implies it
(`CompleteForAllKeys.complete`), and `δ = 0` is perfect completeness
(`completeForAllKeys_zero_iff`, VCVio's `perfectlyComplete_iff_complete_zero`). -/

/-- A Boolean computation returns `true` or `false` with total probability one. -/
theorem evalDist_true_add_false (c : ProbComp Bool) : 𝒟[c] {true} + 𝒟[c] {false} = 1 := by
  rw [MeasureTheory.Measure.apply_true_add_apply_false, OracleComp.evalDist_apply_univ_eq_one]

/-- Negating the output swaps the probabilities of `true` and `false`. -/
theorem evalDist_bind_not_true (c : ProbComp Bool) :
    𝒟[c >>= fun v => pure (!v)] {true} = 𝒟[c] {false} := by
  rw [show (c >>= fun v => pure (!v)) = (fun v => !v) <$> c from
      (map_eq_bind_pure_comp _ _ _).symm,
    evalDist_map c Measurable.of_discrete,
    MeasureTheory.Measure.map_apply Measurable.of_discrete (measurableSet_singleton true)]
  congr 1
  ext v
  cases v <;> simp

/-- `evalDist_bind_not_true` after a prefix. -/
theorem evalDist_bind_bind_not_true {α : Type} (mx : ProbComp α) (f : α → ProbComp Bool) :
    𝒟[mx >>= fun a => f a >>= fun v => pure (!v)] {true} = 𝒟[mx >>= f] {false} := by
  rw [← bind_assoc, evalDist_bind_not_true]

/-- The rejection experiment of completeness: generate keys, sign `x` honestly, and report whether
verification **rejects**. -/
def honestReject {X PK SK S : Type} (sig : SignatureAlg ProbComp X PK SK S) (x : X) :
    ProbComp Bool := do
  let ks ← sig.keygen
  let σ ← sig.sign ks.1 ks.2 x
  let v ← sig.verify ks.1 x σ
  return !v

/-- Under VCVio's `SignatureAlg.Complete` with error `δ`, an honest signature on a fixed message is
rejected with probability at most `δ`. -/
theorem evalDist_honestReject_le {X PK SK S : Type} {sig : SignatureAlg ProbComp X PK SK S}
    {δ : ℝ≥0∞} (h : sig.Complete ProbCompRuntime.probComp δ) (x : X) :
    𝒟[honestReject sig x] {true} ≤ δ := by
  have hc := h x
  rw [ProbCompRuntime.probComp_evalDist] at hc
  have e : honestReject sig x = (do
      let ks ← sig.keygen
      let σ ← sig.sign ks.1 ks.2 x
      sig.verify ks.1 x σ) >>= fun v => pure (!v) := by
    simp [honestReject]
  rw [e, evalDist_bind_not_true]
  set c : ProbComp Bool := (do
      let ks ← sig.keygen
      let σ ← sig.sign ks.1 ks.2 x
      sig.verify ks.1 x σ) with hcdef
  have hc' : 1 - δ ≤ 𝒟[c] {true} := hc
  have hsum := evalDist_true_add_false c
  rw [add_comm] at hsum
  rw [ENNReal.eq_sub_of_add_eq (MeasureTheory.measure_ne_top _ _) hsum]
  calc 1 - 𝒟[c] {true} ≤ 1 - (1 - δ) := tsub_le_tsub_left hc' 1
    _ ≤ δ := tsub_le_iff_right.2 le_add_tsub

/-- **Completeness error at most `δ` for every key pair**: for every key pair that key generation
can output and every message, verification rejects an honest signature with probability at most
`δ`. (VCVio's `SignatureAlg.Complete` is the weaker average over key generation.) -/
def CompleteForAllKeys {X PK SK S : Type} (sig : SignatureAlg ProbComp X PK SK S)
    (δ : ℝ≥0∞) : Prop :=
  ∀ pk sk, (pk, sk) ∈ support sig.keygen → ∀ x,
    𝒟[do let σ ← sig.sign pk sk x; sig.verify pk x σ] {false} ≤ δ

/-- The per-key completeness error implies VCVio's `SignatureAlg.Complete` (completeness error
averaged over key generation) with the same `δ`. -/
theorem CompleteForAllKeys.complete {X PK SK S : Type} {sig : SignatureAlg ProbComp X PK SK S}
    {δ : ℝ≥0∞} (h : CompleteForAllKeys sig δ) : sig.Complete ProbCompRuntime.probComp δ := by
  intro x
  rw [ProbCompRuntime.probComp_evalDist]
  refine le_evalDist_bind_apply_of_support _ _ (measurableSet_singleton true) fun ks hks => ?_
  obtain ⟨pk, sk⟩ := ks
  have h1 := evalDist_true_add_false (do let σ ← sig.sign pk sk x; sig.verify pk x σ)
  refine (tsub_le_tsub_left (h pk sk hks x) 1).trans (le_of_eq ?_)
  exact (ENNReal.eq_sub_of_add_eq (MeasureTheory.measure_ne_top _ _) h1).symm

/-- Completeness error `0` for every key pair is perfect completeness. -/
theorem completeForAllKeys_zero_iff {X PK SK S : Type} (sig : SignatureAlg ProbComp X PK SK S) :
    CompleteForAllKeys sig 0 ↔ sig.PerfectlyComplete ProbCompRuntime.probComp := by
  refine ⟨fun h => (SignatureAlg.perfectlyComplete_iff_complete_zero _ _).2 h.complete,
    fun h => ?_⟩
  rw [perfectlyComplete_iff_forall_mem_support] at h
  intro pk sk hk x
  refine le_of_eq ?_
  have h0 := (OracleComp.prEvent_eq_zero_iff
    (do let σ ← sig.sign pk sk x; sig.verify pk x σ) (fun v => v = false)).2 (fun v hv hv' => by
      simp only [mem_support_bind_iff] at hv
      obtain ⟨σ, hσ, hv⟩ := hv
      simp [h pk sk hk x σ hσ v hv] at hv')
  rw [prEvent_eq_evalDist_of_discrete] at h0
  exact h0

/-- Every scheme has completeness error at most `1` for every key pair. -/
theorem completeForAllKeys_one {X PK SK S : Type} (sig : SignatureAlg ProbComp X PK SK S) :
    CompleteForAllKeys sig 1 := fun _ _ _ _ => MeasureTheory.prob_le_one

/-! Union bounds through a bind in which some of the three computations ignore the bound value. -/

section unionBound

variable {α β : Type} [MeasurableSpace β] {s : Set β}

/-- Union bound through a bind, the last summand not depending on the bound value. -/
theorem evalDist_bind_le_add_const (mx : ProbComp α) (f g : α → ProbComp β) (y : ProbComp β)
    (hs : MeasurableSet s) (h : ∀ a ∈ support mx, 𝒟[f a] s ≤ 𝒟[g a] s + 𝒟[y] s) :
    𝒟[mx >>= f] s ≤ 𝒟[mx >>= g] s + 𝒟[y] s := by
  have := evalDist_bind_apply_le_add_of_support mx f g (fun _ => y) hs h
  rwa [OracleComp.evalDist_bind_const] at this

/-- Union bound through a bind, the left-hand side not depending on the bound value. -/
theorem evalDist_le_bind_add (mx : ProbComp α) (x : ProbComp β) (g h : α → ProbComp β)
    (hs : MeasurableSet s) (hpt : ∀ a ∈ support mx, 𝒟[x] s ≤ 𝒟[g a] s + 𝒟[h a] s) :
    𝒟[x] s ≤ 𝒟[mx >>= g] s + 𝒟[mx >>= h] s := by
  have := evalDist_bind_apply_le_add_of_support mx (fun _ => x) g h hs hpt
  rwa [OracleComp.evalDist_bind_const] at this

/-- Union bound through a bind, only the first summand depending on the bound value. -/
theorem evalDist_le_bind_add_const (mx : ProbComp α) (x y : ProbComp β) (g : α → ProbComp β)
    (hs : MeasurableSet s) (hpt : ∀ a ∈ support mx, 𝒟[x] s ≤ 𝒟[g a] s + 𝒟[y] s) :
    𝒟[x] s ≤ 𝒟[mx >>= g] s + 𝒟[y] s := by
  have := evalDist_bind_apply_le_add_of_support mx (fun _ => x) g (fun _ => y) hs hpt
  rwa [OracleComp.evalDist_bind_const, OracleComp.evalDist_bind_const] at this

end unionBound

open scoped Classical in
/-- **Paper 1, Proposition `prop:suf` (b), the attack, with an ML-DSA completeness error.** As
`recoveryProb_le_strongUnforgeableAdvantage`, but `sig₂` only needs completeness error `δ₂`
(VCVio's `SignatureAlg.Complete`, averaged over key generation; `CompleteForAllKeys` implies it):
`recoveryProb ≤ Adv^suf(recoveryAdversary) + δ₂`. `recover` is any classical probabilistic
algorithm (Shor's algorithm only motivates it; no running time is modelled). -/
theorem recoveryProb_le_strongUnforgeableAdvantage_add (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    {K : Type} (recover : PK₁ → ProbComp K) (reSign : PK₁ → K → E → S₁ → ProbComp S₁)
    (good : PK₁ → SK₁ → K → Prop) (q₀ : Γ × M)
    (hreSign : ∀ pk₁ sk₁, (pk₁, sk₁) ∈ support sig₁.keygen → ∀ k, good pk₁ sk₁ k →
      ∀ x σ₁, σ₁ ∈ support (sig₁.sign pk₁ sk₁ x) → ∀ σ₁' ∈ support (reSign pk₁ k x σ₁),
        σ₁' ≠ σ₁ ∧ ∀ v ∈ support (sig₁.verify pk₁ x σ₁'), v = true)
    {δ₂ : ℝ≥0∞} (h₂ : sig₂.Complete ProbCompRuntime.probComp δ₂) :
    recoveryProb sig₁ recover good ≤
      SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
        (recoveryAdversary sig₁ sig₂ enc H ctx recover reSign q₀) + δ₂ := by
  refine le_trans ?_ (add_le_add le_rfl (evalDist_honestReject_le h₂ (prepare enc H q₀, ctx)))
  rw [SignatureAlg.strongUnforgeableAdvantage, ProbCompRuntime.probComp_evalDist, recoveryProb]
  simp only [SignatureAlg.strongUnforgeableExperiment, run_recoveryAdversary]
  simp only [composite, bind_assoc, pure_bind]
  unfold honestReject
  refine evalDist_bind_le_add_const _ _ _ _ (measurableSet_singleton true) fun ks₁ hks₁ => ?_
  refine evalDist_le_bind_add _ _ _ _ (measurableSet_singleton true) fun ks₂ hks₂ => ?_
  refine evalDist_le_bind_add_const _ _ _ _ (measurableSet_singleton true) fun σ₁ hσ₁ => ?_
  refine evalDist_le_bind_add _ _ _ _ (measurableSet_singleton true) fun σ₂ hσ₂ => ?_
  refine evalDist_bind_le_add_const _ _ _ _ (measurableSet_singleton true) fun k hk => ?_
  by_cases hg : good ks₁.1 ks₁.2 k
  · have hsum := evalDist_true_add_false (sig₂.verify ks₂.1 (prepare enc H q₀, ctx) σ₂)
    rw [← evalDist_bind_not_true] at hsum
    rw [show 𝒟[(pure (decide (good ks₁.1 ks₁.2 k)) : ProbComp Bool)] {true} = 1 by simp [hg],
      ← hsum]
    refine add_le_add ?_ le_rfl
    refine le_evalDist_bind_apply_of_support _ _ (measurableSet_singleton true)
      fun σ₁' hσ₁' => ?_
    obtain ⟨hne, hver⟩ := hreSign ks₁.1 ks₁.2 hks₁ k hg _ σ₁ hσ₁ σ₁' hσ₁'
    refine le_evalDist_bind_apply_of_support _ _ (measurableSet_singleton true)
      fun v₁ hv₁ => ?_
    obtain rfl := hver v₁ hv₁
    conv_lhs => rw [← bind_pure (sig₂.verify ks₂.1 (prepare enc H q₀, ctx) σ₂)]
    refine evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true)
      fun v₂ _ => ?_
    cases v₂ <;> simp [SignatureAlg.signingLogContains, hne]
  · simp [hg]

open scoped Classical in
/-- **Paper 1, Proposition `prop:suf` (b), with an ML-DSA completeness error, subtraction form**:
`recoveryProb - δ₂ ≤ Adv^suf(recoveryAdversary)`. -/
theorem recoveryProb_sub_le_strongUnforgeableAdvantage (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    {K : Type} (recover : PK₁ → ProbComp K) (reSign : PK₁ → K → E → S₁ → ProbComp S₁)
    (good : PK₁ → SK₁ → K → Prop) (q₀ : Γ × M)
    (hreSign : ∀ pk₁ sk₁, (pk₁, sk₁) ∈ support sig₁.keygen → ∀ k, good pk₁ sk₁ k →
      ∀ x σ₁, σ₁ ∈ support (sig₁.sign pk₁ sk₁ x) → ∀ σ₁' ∈ support (reSign pk₁ k x σ₁),
        σ₁' ≠ σ₁ ∧ ∀ v ∈ support (sig₁.verify pk₁ x σ₁'), v = true)
    {δ₂ : ℝ≥0∞} (h₂ : sig₂.Complete ProbCompRuntime.probComp δ₂) :
    recoveryProb sig₁ recover good - δ₂ ≤
      SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
        (recoveryAdversary sig₁ sig₂ enc H ctx recover reSign q₀) :=
  tsub_le_iff_right.2 (recoveryProb_le_strongUnforgeableAdvantage_add sig₁ sig₂ enc H ctx recover
    reSign good q₀ hreSign h₂)

/-- The union bound behind the δ-version of `prop:suf` (c): the probability that the two pairs of
honest signatures are mixed freshly is at most the probability that, in addition, both mixed
components verify, plus the probability that an honest `sig₁` signature is rejected, plus the
probability that an honest `sig₂` signature is rejected. -/
theorem mixAndMatch_union {A₁ A₂ B₁ B₂ : Type} (K₁ : ProbComp A₁) (K₂ : ProbComp A₂)
    (S₁ : A₁ → ProbComp B₁) (S₂ : A₂ → ProbComp B₂)
    (V₁ : A₁ → B₁ → ProbComp Bool) (V₂ : A₂ → B₂ → ProbComp Bool)
    (w : B₁ → B₂ → B₁ → B₂ → Bool) :
    𝒟[do
        let k₁ ← K₁
        let k₂ ← K₂
        let s₁ ← S₁ k₁
        let s₂ ← S₂ k₂
        let s₁' ← S₁ k₁
        let s₂' ← S₂ k₂
        return w s₁ s₂ s₁' s₂'] {true} ≤
      𝒟[do
          let k₁ ← K₁
          let k₂ ← K₂
          let s₁ ← S₁ k₁
          let s₂ ← S₂ k₂
          let s₁' ← S₁ k₁
          let s₂' ← S₂ k₂
          let v₁ ← V₁ k₁ s₁
          let v₂ ← V₂ k₂ s₂'
          return (w s₁ s₂ s₁' s₂' && (v₁ && v₂))] {true} +
        𝒟[do let k₁ ← K₁; let s ← S₁ k₁; let v ← V₁ k₁ s; return !v] {true} +
        𝒟[do let k₂ ← K₂; let s ← S₂ k₂; let v ← V₂ k₂ s; return !v] {true} := by
  have hs := measurableSet_singleton true
  -- Pass 1: freshness alone is at most freshness with the second verification, plus rejection of
  -- an honest `sig₂` signature.
  have pass₁ : 𝒟[do
        let k₁ ← K₁
        let k₂ ← K₂
        let s₁ ← S₁ k₁
        let s₂ ← S₂ k₂
        let s₁' ← S₁ k₁
        let s₂' ← S₂ k₂
        return w s₁ s₂ s₁' s₂'] {true} ≤
      𝒟[do
          let k₁ ← K₁
          let k₂ ← K₂
          let s₁ ← S₁ k₁
          let s₂ ← S₂ k₂
          let s₁' ← S₁ k₁
          let s₂' ← S₂ k₂
          let v₂ ← V₂ k₂ s₂'
          return (w s₁ s₂ s₁' s₂' && v₂)] {true} +
        𝒟[do let k₂ ← K₂; let s ← S₂ k₂; let v ← V₂ k₂ s; return !v] {true} := by
    refine evalDist_bind_le_add_const _ _ _ _ hs fun k₁ _ => ?_
    refine evalDist_bind_apply_le_add_of_support _ _ _ _ hs fun k₂ _ => ?_
    refine evalDist_bind_le_add_const _ _ _ _ hs fun s₁ _ => ?_
    refine evalDist_bind_le_add_const _ _ _ _ hs fun s₂ _ => ?_
    refine evalDist_bind_le_add_const _ _ _ _ hs fun s₁' _ => ?_
    refine evalDist_bind_apply_le_add_of_support _ _ _ _ hs fun s₂' _ => ?_
    cases w s₁ s₂ s₁' s₂'
    · simp
    · have hsum := evalDist_true_add_false (V₂ k₂ s₂')
      rw [← evalDist_bind_not_true] at hsum
      simp only [Bool.true_and, bind_pure, evalDist_pure,
        MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_singleton true)]
      exact hsum.ge
  refine pass₁.trans (add_le_add ?_ le_rfl)
  -- Pass 2: add the first verification, at the price of rejection of an honest `sig₁` signature.
  refine evalDist_bind_apply_le_add_of_support _ _ _ _ hs fun k₁ _ => ?_
  refine evalDist_bind_le_add_const _ _ _ _ hs fun k₂ _ => ?_
  refine evalDist_bind_apply_le_add_of_support _ _ _ _ hs fun s₁ _ => ?_
  refine evalDist_bind_le_add_const _ _ _ _ hs fun s₂ _ => ?_
  refine evalDist_bind_le_add_const _ _ _ _ hs fun s₁' _ => ?_
  refine evalDist_bind_le_add_const _ _ _ _ hs fun s₂' _ => ?_
  refine evalDist_le_bind_add _ _ _ _ hs fun v₁ _ => ?_
  cases v₁
  · simp only [Bool.not_false, evalDist_pure,
      MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_singleton true)]
    exact MeasureTheory.prob_le_one.trans le_add_self
  · simp

open scoped Classical in
/-- The freshness part of `prop:suf` (c) under fixed honest keys: the mixed pair `(σ₁, σ₂')` is
outside the two-entry signing log with probability at least `(1 - ε₁) * (1 - ε₂)`. -/
theorem mixAndMatch_fresh_ge (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (x : E) (y : E × C) (q₀ : Γ × M)
    (ε₁ ε₂ : ℝ≥0∞) (pk₁ : PK₁) (sk₁ : SK₁) (pk₂ : PK₂) (sk₂ : SK₂)
    (hd₁ : 1 - ε₁ ≤ 𝒟[do
        let σ ← sig₁.sign pk₁ sk₁ x
        let σ' ← sig₁.sign pk₁ sk₁ x
        return decide (σ ≠ σ')] {true})
    (hd₂ : 1 - ε₂ ≤ 𝒟[do
        let σ ← sig₂.sign pk₂ sk₂ y
        let σ' ← sig₂.sign pk₂ sk₂ y
        return decide (σ ≠ σ')] {true}) :
    (1 - ε₁) * (1 - ε₂) ≤ 𝒟[do
        let s₁ ← sig₁.sign pk₁ sk₁ x
        let s₂ ← sig₂.sign pk₂ sk₂ y
        let s₁' ← sig₁.sign pk₁ sk₁ x
        let s₂' ← sig₂.sign pk₂ sk₂ y
        return !SignatureAlg.signingLogContains
          [(⟨q₀, (s₁, s₂)⟩ : (_ : Γ × M) × (S₁ × S₂)), ⟨q₀, (s₁', s₂')⟩] q₀ (s₁, s₂')] {true} := by
  calc (1 - ε₁) * (1 - ε₂)
      ≤ 𝒟[do
          let s₁ ← sig₁.sign pk₁ sk₁ x
          let s₁' ← sig₁.sign pk₁ sk₁ x
          return decide (s₁ ≠ s₁')] {true} * (1 - ε₂) := by
        gcongr
    _ ≤ 𝒟[do
          let s₁ ← sig₁.sign pk₁ sk₁ x
          let s₁' ← sig₁.sign pk₁ sk₁ x
          let s₂ ← sig₂.sign pk₂ sk₂ y
          let s₂' ← sig₂.sign pk₂ sk₂ y
          return decide (s₁ ≠ s₁' ∧ s₂ ≠ s₂')] {true} := by
        refine evalDist_bind_mul_le _ _ _ (measurableSet_singleton true)
          (measurableSet_singleton true) _ fun s₁ _ => ?_
        refine evalDist_bind_mul_le _ _ _ (measurableSet_singleton true)
          (measurableSet_singleton true) _ fun s₁' _ => ?_
        by_cases hne : s₁ = s₁'
        · simp [hne]
        · rw [evalDist_pure, MeasureTheory.Measure.dirac_apply_of_mem (by simpa using hne),
            one_mul]
          refine hd₂.trans (le_of_eq ?_)
          simp [hne]
    _ = 𝒟[do
          let s₁ ← sig₁.sign pk₁ sk₁ x
          let s₂ ← sig₂.sign pk₂ sk₂ y
          let s₁' ← sig₁.sign pk₁ sk₁ x
          let s₂' ← sig₂.sign pk₂ sk₂ y
          return decide (s₁ ≠ s₁' ∧ s₂ ≠ s₂')] {true} := by
        apply congrArg (fun μ : MeasureTheory.Measure Bool => μ {true})
        exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun s₁ _ =>
          OracleComp.evalDist_bind_bind_swap _ _ _
    _ = _ := by
        refine evalDist_bind_apply_congr_of_support _ _ _ (measurableSet_singleton true)
          fun s₁ _ => ?_
        refine evalDist_bind_apply_congr_of_support _ _ _ (measurableSet_singleton true)
          fun s₂ _ => ?_
        refine evalDist_bind_apply_congr_of_support _ _ _ (measurableSet_singleton true)
          fun s₁' _ => ?_
        refine evalDist_bind_apply_congr_of_support _ _ _ (measurableSet_singleton true)
          fun s₂' _ => ?_
        by_cases h₁ : s₁ = s₁' <;> by_cases h₂ : s₂ = s₂' <;>
          simp [SignatureAlg.signingLogContains, h₁, h₂, eq_comm]

open scoped Classical in
/-- **Paper 1, Proposition `prop:suf` (c), with completeness errors.** As
`mixAndMatch_le_strongUnforgeableAdvantage`, but the components only need completeness errors `δ₁`
and `δ₂` (VCVio's `SignatureAlg.Complete`, averaged over key generation; `CompleteForAllKeys`
implies it): `(1 - ε₁) * (1 - ε₂) ≤ Adv^suf(mixAndMatchAdversary) + (δ₁ + δ₂)`. -/
theorem mixAndMatch_le_strongUnforgeableAdvantage_add (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) (ε₁ ε₂ δ₁ δ₂ : ℝ≥0∞)
    (h₁ : sig₁.Complete ProbCompRuntime.probComp δ₁)
    (h₂ : sig₂.Complete ProbCompRuntime.probComp δ₂)
    (hd₁ : ∀ pk sk, (pk, sk) ∈ support sig₁.keygen → ∀ x,
      1 - ε₁ ≤ 𝒟[do
        let σ ← sig₁.sign pk sk x
        let σ' ← sig₁.sign pk sk x
        return decide (σ ≠ σ')] {true})
    (hd₂ : ∀ pk sk, (pk, sk) ∈ support sig₂.keygen → ∀ y,
      1 - ε₂ ≤ 𝒟[do
        let σ ← sig₂.sign pk sk y
        let σ' ← sig₂.sign pk sk y
        return decide (σ ≠ σ')] {true}) :
    (1 - ε₁) * (1 - ε₂) ≤
      SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
        (mixAndMatchAdversary sig₁ sig₂ enc H ctx q₀) + (δ₁ + δ₂) := by
  refine le_trans ?_ ((mixAndMatch_union sig₁.keygen sig₂.keygen
    (fun k => sig₁.sign k.1 k.2 (prepare enc H q₀))
    (fun k => sig₂.sign k.1 k.2 (prepare enc H q₀, ctx))
    (fun k s => sig₁.verify k.1 (prepare enc H q₀) s)
    (fun k s => sig₂.verify k.1 (prepare enc H q₀, ctx) s)
    (fun s₁ s₂ s₁' s₂' => !SignatureAlg.signingLogContains
      [(⟨q₀, (s₁, s₂)⟩ : (_ : Γ × M) × (S₁ × S₂)), ⟨q₀, (s₁', s₂')⟩] q₀ (s₁, s₂'))).trans ?_)
  · refine le_evalDist_bind_apply_of_support _ _ (measurableSet_singleton true)
      fun ks₁ hks₁ => ?_
    refine le_evalDist_bind_apply_of_support _ _ (measurableSet_singleton true)
      fun ks₂ hks₂ => ?_
    exact mixAndMatch_fresh_ge sig₁ sig₂ (prepare enc H q₀) (prepare enc H q₀, ctx) q₀ ε₁ ε₂
      ks₁.1 ks₁.2 ks₂.1 ks₂.2 (hd₁ _ _ hks₁ _) (hd₂ _ _ hks₂ _)
  rw [add_assoc]
  refine add_le_add ?_ (add_le_add (evalDist_honestReject_le h₁ (prepare enc H q₀))
    (evalDist_honestReject_le h₂ (prepare enc H q₀, ctx)))
  rw [SignatureAlg.strongUnforgeableAdvantage, ProbCompRuntime.probComp_evalDist]
  simp only [SignatureAlg.strongUnforgeableExperiment, run_mixAndMatchAdversary]
  simp only [composite, bind_assoc, pure_bind]
  exact le_of_eq (by congr!)

open scoped Classical in
/-- **Paper 1, Proposition `prop:suf` (c), with completeness errors, subtraction form**:
`(1 - ε₁) * (1 - ε₂) - (δ₁ + δ₂) ≤ Adv^suf(mixAndMatchAdversary)`. -/
theorem mixAndMatch_sub_le_strongUnforgeableAdvantage (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) (ε₁ ε₂ δ₁ δ₂ : ℝ≥0∞)
    (h₁ : sig₁.Complete ProbCompRuntime.probComp δ₁)
    (h₂ : sig₂.Complete ProbCompRuntime.probComp δ₂)
    (hd₁ : ∀ pk sk, (pk, sk) ∈ support sig₁.keygen → ∀ x,
      1 - ε₁ ≤ 𝒟[do
        let σ ← sig₁.sign pk sk x
        let σ' ← sig₁.sign pk sk x
        return decide (σ ≠ σ')] {true})
    (hd₂ : ∀ pk sk, (pk, sk) ∈ support sig₂.keygen → ∀ y,
      1 - ε₂ ≤ 𝒟[do
        let σ ← sig₂.sign pk sk y
        let σ' ← sig₂.sign pk sk y
        return decide (σ ≠ σ')] {true}) :
    (1 - ε₁) * (1 - ε₂) - (δ₁ + δ₂) ≤
      SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
        (mixAndMatchAdversary sig₁ sig₂ enc H ctx q₀) :=
  tsub_le_iff_right.2 (mixAndMatch_le_strongUnforgeableAdvantage_add sig₁ sig₂ enc H ctx q₀
    ε₁ ε₂ δ₁ δ₂ h₁ h₂ hd₁ hd₂)

open scoped Classical in
/-- Paper 1, Proposition `prop:suf` (c), with completeness errors, additive form:
`1 - (ε₁ + ε₂) ≤ Adv^suf(mixAndMatchAdversary) + (δ₁ + δ₂)`. -/
theorem mixAndMatch_le_strongUnforgeableAdvantage_add' (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) (ε₁ ε₂ δ₁ δ₂ : ℝ≥0∞)
    (h₁ : sig₁.Complete ProbCompRuntime.probComp δ₁)
    (h₂ : sig₂.Complete ProbCompRuntime.probComp δ₂)
    (hd₁ : ∀ pk sk, (pk, sk) ∈ support sig₁.keygen → ∀ x,
      1 - ε₁ ≤ 𝒟[do
        let σ ← sig₁.sign pk sk x
        let σ' ← sig₁.sign pk sk x
        return decide (σ ≠ σ')] {true})
    (hd₂ : ∀ pk sk, (pk, sk) ∈ support sig₂.keygen → ∀ y,
      1 - ε₂ ≤ 𝒟[do
        let σ ← sig₂.sign pk sk y
        let σ' ← sig₂.sign pk sk y
        return decide (σ ≠ σ')] {true}) :
    1 - (ε₁ + ε₂) ≤
      SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
        (mixAndMatchAdversary sig₁ sig₂ enc H ctx q₀) + (δ₁ + δ₂) :=
  (one_sub_add_le_mul ε₁ ε₂).trans
    (mixAndMatch_le_strongUnforgeableAdvantage_add sig₁ sig₂ enc H ctx q₀ ε₁ ε₂ δ₁ δ₂ h₁ h₂
      hd₁ hd₂)


/-! ## Stripping and cross-suite attacks (`prop:strip`) -/

/-- Two logging handlers whose logs agree on every query after projecting them to a common type
give runs whose projected logs agree. -/
theorem map_run_simulateQ_eq_of_forall {ι' : Type} {spec' : OracleSpec ι'} {A B C α : Type}
    (implA : QueryImpl spec' (WriterT (List A) ProbComp))
    (implB : QueryImpl spec' (WriterT (List B) ProbComp)) (eA : A → C) (eB : B → C)
    (h : ∀ t, Prod.map id (List.map eA) <$> (implA t).run =
      Prod.map id (List.map eB) <$> (implB t).run)
    (oa : OracleComp spec' α) :
    Prod.map id (List.map eA) <$> (simulateQ implA oa).run =
      Prod.map id (List.map eB) <$> (simulateQ implB oa).run := by
  let implC : QueryImpl spec' (WriterT (List C) ProbComp) :=
    ⟨fun t => WriterT.mk (Prod.map id (List.map eA) <$> (implA t).run)⟩
  have hA := QueryImpl.run_simulateQ_map_log eA implA implC (fun t => rfl) oa
  have hB := QueryImpl.run_simulateQ_map_log eB implB implC (fun t => h t) oa
  rw [← hA, ← hB]

/-- Oracle interface of a stripping adversary: coins, the signing oracle of the hybrid suite
(LC-H1) and the signing oracle of the target suite (LC-C0). -/
abbrev StripSpec (Q Sh S : Type) := unifSpec + ((Q →ₒ Sh) + (Q →ₒ S))

section strip

variable {X PK SK S PKo SKo Sh P Aux : Type}

/-- The two signing oracles of the stripping game under a shared key `(pk, sk)` of `sig` and the
other component's key `(pko, sko)`: `hybSign` (the hybrid suite) and `sig.sign` on `tgt q` (the
target suite). -/
def stripOracles (sig : SignatureAlg ProbComp X PK SK S)
    (hybSign : PK → SK → PKo → SKo → Γ × M → ProbComp Sh) (tgt : Γ × M → X)
    (pk : PK) (sk : SK) (pko : PKo) (sko : SKo) :
    QueryImpl (((Γ × M) →ₒ Sh) + ((Γ × M) →ₒ S)) ProbComp where
  toFun
  | .inl q => hybSign pk sk pko sko q
  | .inr q => sig.sign pk sk (tgt q)

/-- Data of one run of the stripping game. -/
abbrev StripData (Γ M PK SK PKo SKo Sh S : Type) : Type :=
  (PK × SK) × (PKo × SKo) × (((Γ × M) × S) × QueryLog (((Γ × M) →ₒ Sh) + ((Γ × M) →ₒ S)))

/-- The run shared by the stripping experiments. -/
def stripRun (sig : SignatureAlg ProbComp X PK SK S) (KGo : ProbComp (PKo × SKo))
    (pub : PK → PKo → P) (hybSign : PK → SK → PKo → SKo → Γ × M → ProbComp Sh)
    (tgt : Γ × M → X) (adv : P → OracleComp (StripSpec (Γ × M) Sh S) ((Γ × M) × S)) :
    ProbComp (StripData Γ M PK SK PKo SKo Sh S) := do
  let ks ← sig.keygen
  let ko ← KGo
  let r ← (simulateQ (unifSpec.passthrough +
    (stripOracles sig hybSign tgt ks.1 ks.2 ko.1 ko.2).withLogging) (adv (pub ks.1 ko.1))).run
  return (ks, ko, r)

open scoped Classical in
/-- **The stripping game of `prop:strip`.** Sample the shared key pair of `sig` and the other
component's key pair; run the (classical) adversary on the public keys with both signing
oracles, logging every query; it wins if it outputs `(q', σ)` such that `σ` is a valid
target-suite signature on `q'` (`sig.verify pk (tgt q') σ`, i.e. `single sig tgt`) and `q'` was
never queried to the target-suite oracle. Queries of `q'` to the hybrid oracle are allowed. -/
noncomputable def stripExperiment (sig : SignatureAlg ProbComp X PK SK S)
    (KGo : ProbComp (PKo × SKo)) (pub : PK → PKo → P)
    (hybSign : PK → SK → PKo → SKo → Γ × M → ProbComp Sh) (tgt : Γ × M → X)
    (adv : P → OracleComp (StripSpec (Γ × M) Sh S) ((Γ × M) × S)) : ProbComp Bool := do
  let ks ← sig.keygen
  let ko ← KGo
  let ((q, σ), log) ← (simulateQ (unifSpec.passthrough +
    (stripOracles sig hybSign tgt ks.1 ks.2 ko.1 ko.2).withLogging) (adv (pub ks.1 ko.1))).run
  let v ← sig.verify ks.1 (tgt q) σ
  return (!log.wasQueried (Sum.inr q) && v)

/-- The success probability in the stripping game. -/
noncomputable def stripAdvantage (sig : SignatureAlg ProbComp X PK SK S)
    (KGo : ProbComp (PKo × SKo)) (pub : PK → PKo → P)
    (hybSign : PK → SK → PKo → SKo → Γ × M → ProbComp Sh) (tgt : Γ × M → X)
    (adv : P → OracleComp (StripSpec (Γ × M) Sh S) ((Γ × M) × S)) : ℝ≥0∞ :=
  𝒟[stripExperiment sig KGo pub hybSign tgt adv] {true}

/-- How the stripping reduction `B` answers the adversary: coins pass through; a hybrid query is
answered with `B`'s signing oracle on `hyb q` and the other component signed with `B`'s own key
(`before`/`after`); a target query `q` is forwarded as `tgt q`. -/
def stripHandler (before : PKo → SKo → Γ × M → ProbComp Aux) (hyb : Γ × M → X)
    (after : PKo → SKo → Γ × M → Aux → S → ProbComp Sh) (tgt : Γ × M → X) (pko : PKo)
    (sko : SKo) : QueryImpl (StripSpec (Γ × M) Sh S) (OracleComp (unifSpec + (X →ₒ S))) where
  toFun
  | .inl n => liftM ((unifSpec + (X →ₒ S)).query (.inl n))
  | .inr (.inl q) => do
      let a ← (liftM (before pko sko q) : OracleComp (unifSpec + (X →ₒ S)) Aux)
      let σ ← liftM ((unifSpec + (X →ₒ S)).query (.inr (hyb q)))
      (liftM (after pko sko q a σ) : OracleComp (unifSpec + (X →ₒ S)) Sh)
  | .inr (.inr q) => liftM ((unifSpec + (X →ₒ S)).query (.inr (tgt q)))

/-- The program of the stripping reduction `B`. -/
def stripMain (KGo : ProbComp (PKo × SKo)) (pub : PK → PKo → P)
    (before : PKo → SKo → Γ × M → ProbComp Aux) (hyb : Γ × M → X)
    (after : PKo → SKo → Γ × M → Aux → S → ProbComp Sh) (tgt : Γ × M → X)
    (adv : P → OracleComp (StripSpec (Γ × M) Sh S) ((Γ × M) × S)) (pk : PK) :
    OracleComp (unifSpec + (X →ₒ S)) (X × S) := do
  let ko ← KGo
  let r ← simulateQ (stripHandler before hyb after tgt ko.1 ko.2) (adv (pub pk ko.1))
  return (tgt r.1, r.2)

/-- **The EUF-CMA forger `B` of `prop:strip`** against the shared component. -/
def stripReduction (sig : SignatureAlg ProbComp X PK SK S) (KGo : ProbComp (PKo × SKo))
    (pub : PK → PKo → P) (before : PKo → SKo → Γ × M → ProbComp Aux) (hyb : Γ × M → X)
    (after : PKo → SKo → Γ × M → Aux → S → ProbComp Sh) (tgt : Γ × M → X)
    (adv : P → OracleComp (StripSpec (Γ × M) Sh S) ((Γ × M) × S)) :
    sig.UnforgeableAdversary where
  main := stripMain KGo pub before hyb after tgt adv

/-- Simulation for the stripping reduction, query by query and then for a whole run. -/
theorem map_run_simulateQ_stripHandler (sig : SignatureAlg ProbComp X PK SK S)
    (hybSign : PK → SK → PKo → SKo → Γ × M → ProbComp Sh)
    (before : PKo → SKo → Γ × M → ProbComp Aux) (hyb : Γ × M → X)
    (after : PKo → SKo → Γ × M → Aux → S → ProbComp Sh) (tgt : Γ × M → X)
    (hdecomp : ∀ pk sk pko sko q, hybSign pk sk pko sko q = do
      let a ← before pko sko q
      let σ ← sig.sign pk sk (hyb q)
      after pko sko q a σ)
    (pk : PK) (sk : SK) (pko : PKo) (sko : SKo) {α : Type}
    (oa : OracleComp (StripSpec (Γ × M) Sh S) α) :
    Prod.map id (List.map Sigma.fst) <$>
        (simulateQ (unifSpec.passthrough + sig.signingOracle pk sk)
          (simulateQ (stripHandler before hyb after tgt pko sko) oa)).run =
      Prod.map id (List.map fun e => Sum.elim hyb tgt e.1) <$>
        (simulateQ (unifSpec.passthrough +
          (stripOracles sig hybSign tgt pk sk pko sko).withLogging) oa).run := by
  rw [← QueryImpl.simulateQ_compose]
  refine map_run_simulateQ_eq_of_forall _ _ _ _ (fun t => ?_) oa
  have hlift := fun {β : Type} (ob : ProbComp β) =>
    QueryImpl.run_simulateQ_passthrough_add_liftM (QueryImpl.withLogging ⟨sig.sign pk sk⟩) ob
  simp only [QueryImpl.passthrough_add] at hlift
  rcases t with n | q | q
  · simp [stripHandler]
  · simp [stripHandler, stripOracles, SignatureAlg.signingOracle, hdecomp, hlift]
  · simp [stripHandler, stripOracles, SignatureAlg.signingOracle]

/-- **Simulation for `B`**: its run is the stripping game's run, and the messages it signed are the
encodings of the adversary's queries to both oracles. -/
theorem map_runWithSigningOracle_stripMain (sig : SignatureAlg ProbComp X PK SK S)
    (KGo : ProbComp (PKo × SKo)) (pub : PK → PKo → P)
    (hybSign : PK → SK → PKo → SKo → Γ × M → ProbComp Sh)
    (before : PKo → SKo → Γ × M → ProbComp Aux) (hyb : Γ × M → X)
    (after : PKo → SKo → Γ × M → Aux → S → ProbComp Sh) (tgt : Γ × M → X)
    (hdecomp : ∀ pk sk pko sko q, hybSign pk sk pko sko q = do
      let a ← before pko sko q
      let σ ← sig.sign pk sk (hyb q)
      after pko sko q a σ)
    (adv : P → OracleComp (StripSpec (Γ × M) Sh S) ((Γ × M) × S)) (pk : PK) (sk : SK) :
    Prod.map id (List.map Sigma.fst) <$>
        sig.runWithSigningOracle pk sk (stripMain KGo pub before hyb after tgt adv pk) =
      (do
        let ko ← KGo
        let r ← (simulateQ (unifSpec.passthrough +
          (stripOracles sig hybSign tgt pk sk ko.1 ko.2).withLogging) (adv (pub pk ko.1))).run
        return ((tgt r.1.1, r.1.2), r.2.map fun e => Sum.elim hyb tgt e.1)) := by
  have hkey := QueryImpl.run_simulateQ_passthrough_add_liftM
    (QueryImpl.withLogging ⟨sig.sign pk sk⟩) KGo
  simp only [SignatureAlg.runWithSigningOracle_def, stripMain, SignatureAlg.signingOracle,
    simulateQ_bind, WriterT.run_bind']
  erw [hkey]
  simp only [bind_map_left, map_bind]
  refine bind_congr fun ko => ?_
  have h := congrArg (fun z => (fun y : ((Γ × M) × S) × List X =>
      ((tgt y.1.1, y.1.2), y.2)) <$> z)
    (map_run_simulateQ_stripHandler sig hybSign before hyb after tgt hdecomp pk sk ko.1 ko.2
      (adv (pub pk ko.1)))
  simp only [Functor.map_map] at h
  simp only [simulateQ_pure, WriterT.run_pure', map_pure, bind_pure_comp, List.nil_append]
  simpa [Prod.map, List.empty_eq, SignatureAlg.signingOracle] using h

open scoped Classical in
/-- The stripping experiment over its shared run. -/
theorem stripExperiment_eq (sig : SignatureAlg ProbComp X PK SK S)
    (KGo : ProbComp (PKo × SKo)) (pub : PK → PKo → P)
    (hybSign : PK → SK → PKo → SKo → Γ × M → ProbComp Sh) (tgt : Γ × M → X)
    (adv : P → OracleComp (StripSpec (Γ × M) Sh S) ((Γ × M) × S)) :
    stripExperiment sig KGo pub hybSign tgt adv =
      stripRun sig KGo pub hybSign tgt adv >>= fun a => do
        let v ← sig.verify a.1.1 (tgt a.2.2.1.1) a.2.2.1.2
        return (!a.2.2.2.wasQueried (Sum.inr a.2.2.1.1) && v) := by
  simp only [stripExperiment, stripRun, bind_assoc, pure_bind]

open scoped Classical in
/-- The EUF-CMA experiment against the stripping reduction over the shared run. -/
theorem stripReductionExperiment_eq (sig : SignatureAlg ProbComp X PK SK S)
    (KGo : ProbComp (PKo × SKo)) (pub : PK → PKo → P)
    (hybSign : PK → SK → PKo → SKo → Γ × M → ProbComp Sh)
    (before : PKo → SKo → Γ × M → ProbComp Aux) (hyb : Γ × M → X)
    (after : PKo → SKo → Γ × M → Aux → S → ProbComp Sh) (tgt : Γ × M → X)
    (hdecomp : ∀ pk sk pko sko q, hybSign pk sk pko sko q = do
      let a ← before pko sko q
      let σ ← sig.sign pk sk (hyb q)
      after pko sko q a σ)
    (adv : P → OracleComp (StripSpec (Γ × M) Sh S) ((Γ × M) × S)) :
    SignatureAlg.unforgeableExperiment (stripReduction sig KGo pub before hyb after tgt adv) =
      stripRun sig KGo pub hybSign tgt adv >>= fun a => do
        let v ← sig.verify a.1.1 (tgt a.2.2.1.1) a.2.2.1.2
        return (!decide (tgt a.2.2.1.1 ∈ a.2.2.2.map fun e => Sum.elim hyb tgt e.1) && v) := by
  have hexp : SignatureAlg.unforgeableExperiment
      (stripReduction sig KGo pub before hyb after tgt adv) =
      sig.keygen >>= fun ks =>
        (Prod.map id (List.map Sigma.fst) <$> sig.runWithSigningOracle ks.1 ks.2
          (stripMain KGo pub before hyb after tgt adv ks.1)) >>= fun y => do
            let v ← sig.verify ks.1 y.1.1 y.1.2
            return (!decide (y.1.1 ∈ y.2) && v) := by
    simp only [SignatureAlg.unforgeableExperiment, stripReduction, bind_map_left,
      QueryLog.wasQueried_eq_decide_mem_map_fst]
    congr!
  rw [hexp]
  simp only [map_runWithSigningOracle_stripMain sig KGo pub hybSign before hyb after tgt hdecomp,
    stripRun, bind_assoc, pure_bind]

open scoped Classical in
/-- The bad-event step of `prop:strip`, for any bad event under which a fresh target query has a
fresh encoding. -/
theorem stripAdvantage_le_of_bad (sig : SignatureAlg ProbComp X PK SK S)
    (KGo : ProbComp (PKo × SKo)) (pub : PK → PKo → P)
    (hybSign : PK → SK → PKo → SKo → Γ × M → ProbComp Sh)
    (before : PKo → SKo → Γ × M → ProbComp Aux) (hyb : Γ × M → X)
    (after : PKo → SKo → Γ × M → Aux → S → ProbComp Sh) (tgt : Γ × M → X)
    (hdecomp : ∀ pk sk pko sko q, hybSign pk sk pko sko q = do
      let a ← before pko sko q
      let σ ← sig.sign pk sk (hyb q)
      after pko sko q a σ)
    (adv : P → OracleComp (StripSpec (Γ × M) Sh S) ((Γ × M) × S))
    (bad : StripData Γ M PK SK PKo SKo Sh S → Bool)
    (hbad : ∀ a : StripData Γ M PK SK PKo SKo Sh S, bad a = false →
      (∀ e ∈ a.2.2.2, e.1 ≠ Sum.inr a.2.2.1.1) →
        ∀ e ∈ a.2.2.2, Sum.elim hyb tgt e.1 ≠ tgt a.2.2.1.1) :
    stripAdvantage sig KGo pub hybSign tgt adv ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (stripReduction sig KGo pub before hyb after tgt adv) +
        𝒟[stripRun sig KGo pub hybSign tgt adv >>= fun a => pure (bad a)] {true} := by
  rw [stripAdvantage, stripExperiment_eq, SignatureAlg.unforgeableAdvantage,
    ProbCompRuntime.probComp_evalDist,
    stripReductionExperiment_eq sig KGo pub hybSign before hyb after tgt hdecomp]
  refine OracleComp.evalDist_bind_and_le_add_of_not_bad _ _ bad _ _ fun a _ hc hw => ?_
  simp only [Bool.not_eq_true', QueryLog.wasQueried_eq_decide_mem_map_fst,
    decide_eq_false_iff_not, List.mem_map, not_exists, not_and] at hw ⊢
  exact fun e he h => hbad a hc (fun e he h' => hw e he h') e he h

/-- The queries of a stripping log that went to the target-suite oracle. -/
def targetQueries (log : QueryLog (((Γ × M) →ₒ Sh) + ((Γ × M) →ₒ S))) : List (Γ × M) :=
  log.filterMap fun e => e.1.getRight?

/-- A logged target-suite query is in `targetQueries`. -/
theorem mem_targetQueries {log : QueryLog (((Γ × M) →ₒ Sh) + ((Γ × M) →ₒ S))}
    {e : (t : (((Γ × M) →ₒ Sh) + ((Γ × M) →ₒ S)).Domain) ×
      (((Γ × M) →ₒ Sh) + ((Γ × M) →ₒ S)).Range t}
    (he : e ∈ log) {q : Γ × M} (hq : e.1 = Sum.inr q) : q ∈ targetQueries log := by
  simp only [targetQueries, List.mem_filterMap]
  exact ⟨e, he, by simp [hq]⟩

section stripMain

variable [DecidableEq Γ] [DecidableEq M] [DecidableEq Δ]

/-- **The collision finder `C` of `prop:strip`**: run the same simulation with honest keys and
oracles, and return a collision of `H` among the target-suite queries and the forgery, if any. -/
def stripCollisionFinder (sig : SignatureAlg ProbComp X PK SK S) (KGo : ProbComp (PKo × SKo))
    (pub : PK → PKo → P) (hybSign : PK → SK → PKo → SKo → Γ × M → ProbComp Sh)
    (tenc : Γ → Δ → X) (H : M → Δ)
    (adv : P → OracleComp (StripSpec (Γ × M) Sh S) ((Γ × M) × S)) : CRAdversary M :=
  show ProbComp (M × M) from do
    let ks ← sig.keygen
    let ko ← KGo
    let r ← (simulateQ (unifSpec.passthrough +
      (stripOracles sig hybSign (prepare tenc H) ks.1 ks.2 ko.1 ko.2).withLogging)
        (adv (pub ks.1 ko.1))).run
    return collisionPair H r.1.1 (targetQueries r.2)

/-- `Adv_cr_H(C)` is the probability of the collision event in the stripping run. -/
theorem crAdvantage_stripCollisionFinder_eq (sig : SignatureAlg ProbComp X PK SK S)
    (KGo : ProbComp (PKo × SKo)) (pub : PK → PKo → P)
    (hybSign : PK → SK → PKo → SKo → Γ × M → ProbComp Sh) (tenc : Γ → Δ → X) (H : M → Δ)
    (adv : P → OracleComp (StripSpec (Γ × M) Sh S) ((Γ × M) × S)) :
    crAdvantage H (stripCollisionFinder sig KGo pub hybSign tenc H adv) =
      𝒟[stripRun sig KGo pub hybSign (prepare tenc H) adv >>= fun a =>
        pure (collides H a.2.2.1.1 (targetQueries a.2.2.2))] {true} := by
  simp only [crAdvantage, crExperiment, stripCollisionFinder, stripRun, bind_assoc, pure_bind,
    collides]

/-- Without a collision, a target query never asked to the target oracle has an encoding that no
query to either oracle produced: hybrid encodings differ from target encodings (`hdisj`), and
`tenc` is injective. -/
theorem strip_fresh_of_not_collides (tenc : Γ → Δ → X) (H : M → Δ)
    (henc : ∀ γ δ γ' δ', tenc γ δ = tenc γ' δ' → γ = γ' ∧ δ = δ') (hyb : Γ × M → X)
    (hdisj : ∀ q q', hyb q ≠ prepare tenc H q') :
    ∀ a : StripData Γ M PK SK PKo SKo Sh S,
      collides H a.2.2.1.1 (targetQueries a.2.2.2) = false →
      (∀ e ∈ a.2.2.2, e.1 ≠ Sum.inr a.2.2.1.1) →
        ∀ e ∈ a.2.2.2, Sum.elim hyb (prepare tenc H) e.1 ≠ prepare tenc H a.2.2.1.1 := by
  intro a hc hq e he h
  rcases he' : e.1 with q | q
  · rw [he'] at h
    exact hdisj q _ h
  · rw [he'] at h
    have := eq_of_prepare_eq tenc H henc _ _ hc (mem_targetQueries he he') h
    exact hq e he (by rw [he', this])

/-- **Paper 1, Proposition `prop:strip`, generic form.** If the hybrid signer first runs `before`,
then `sig.sign` on `hyb q`, then `after` (`hdecomp`, true by construction for LC-H1), the target
encoding `tenc` is injective and hybrid encodings never equal target encodings (`hdisj`), then
`Pr[A succeeds] ≤ Adv_sig(B) + Adv_cr_H(C)` for the explicit `B = stripReduction` and
`C = stripCollisionFinder`. -/
theorem stripAdvantage_le (sig : SignatureAlg ProbComp X PK SK S) (KGo : ProbComp (PKo × SKo))
    (pub : PK → PKo → P) (hybSign : PK → SK → PKo → SKo → Γ × M → ProbComp Sh)
    (before : PKo → SKo → Γ × M → ProbComp Aux) (hyb : Γ × M → X)
    (after : PKo → SKo → Γ × M → Aux → S → ProbComp Sh) (tenc : Γ → Δ → X) (H : M → Δ)
    (hdecomp : ∀ pk sk pko sko q, hybSign pk sk pko sko q = do
      let a ← before pko sko q
      let σ ← sig.sign pk sk (hyb q)
      after pko sko q a σ)
    (henc : ∀ γ δ γ' δ', tenc γ δ = tenc γ' δ' → γ = γ' ∧ δ = δ')
    (hdisj : ∀ q q', hyb q ≠ prepare tenc H q')
    (adv : P → OracleComp (StripSpec (Γ × M) Sh S) ((Γ × M) × S)) :
    stripAdvantage sig KGo pub hybSign (prepare tenc H) adv ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (stripReduction sig KGo pub before hyb after (prepare tenc H) adv) +
        crAdvantage H (stripCollisionFinder sig KGo pub hybSign tenc H adv) := by
  rw [crAdvantage_stripCollisionFinder_eq]
  exact stripAdvantage_le_of_bad sig KGo pub hybSign before hyb after (prepare tenc H) hdecomp
    adv _ (strip_fresh_of_not_collides tenc H henc hyb hdisj)

end stripMain

/-- The stripping reduction makes one signing query per query of the adversary to either oracle. -/
theorem queryCount_stripMain (sig : SignatureAlg ProbComp X PK SK S)
    (KGo : ProbComp (PKo × SKo)) (pub : PK → PKo → P)
    (hybSign : PK → SK → PKo → SKo → Γ × M → ProbComp Sh)
    (before : PKo → SKo → Γ × M → ProbComp Aux) (hyb : Γ × M → X)
    (after : PKo → SKo → Γ × M → Aux → S → ProbComp Sh) (tgt : Γ × M → X)
    (hdecomp : ∀ pk sk pko sko q, hybSign pk sk pko sko q = do
      let a ← before pko sko q
      let σ ← sig.sign pk sk (hyb q)
      after pko sko q a σ)
    (adv : P → OracleComp (StripSpec (Γ × M) Sh S) ((Γ × M) × S)) (pk : PK) (sk : SK) :
    (fun z => z.2.length) <$>
        sig.runWithSigningOracle pk sk (stripMain KGo pub before hyb after tgt adv pk) =
      (do
        let ko ← KGo
        let r ← (simulateQ (unifSpec.passthrough +
          (stripOracles sig hybSign tgt pk sk ko.1 ko.2).withLogging) (adv (pub pk ko.1))).run
        return r.2.length) := by
  have h := congrArg (fun z => (fun y : (X × S) × List X => y.2.length) <$> z)
    (map_runWithSigningOracle_stripMain sig KGo pub hybSign before hyb after tgt hdecomp adv pk sk)
  simpa using h

/-- Non-vacuity: query the target oracle on `q₀` and replay its answer. -/
def stripReplayAdversary {P : Type} (q₀ : Γ × M) :
    P → OracleComp (StripSpec (Γ × M) Sh S) ((Γ × M) × S) := fun _ => do
  let σ ← (StripSpec (Γ × M) Sh S).query (.inr (.inr q₀))
  return (q₀, σ)

/-- Non-vacuity: replaying a target-suite signature never wins the stripping game. -/
theorem stripAdvantage_stripReplayAdversary (sig : SignatureAlg ProbComp X PK SK S)
    (KGo : ProbComp (PKo × SKo)) (pub : PK → PKo → P)
    (hybSign : PK → SK → PKo → SKo → Γ × M → ProbComp Sh) (tgt : Γ × M → X) (q₀ : Γ × M) :
    stripAdvantage sig KGo pub hybSign tgt (stripReplayAdversary q₀) = 0 := by
  rw [stripAdvantage]
  refine evalDist_true_eq_zero fun b hb => ?_
  simp only [stripExperiment, stripReplayAdversary, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hb
  obtain ⟨ks, -, ko, -, r, hr, v, -, rfl⟩ := hb
  simp [stripOracles] at hr
  obtain ⟨σ, -, rfl⟩ := hr
  simp [QueryLog.wasQueried_eq_decide_mem_map_fst]

end strip

/-! ## Instances and non-vacuity -/

/-- A single-component suite (such as LC-C0): sign and verify `enc q` with `sig`. -/
def single {X PK SK S : Type} (sig : SignatureAlg ProbComp X PK SK S) (enc : Γ × M → X) :
    SignatureAlg ProbComp (Γ × M) PK SK S where
  keygen := sig.keygen
  sign pk sk q := sig.sign pk sk (enc q)
  verify pk q σ := sig.verify pk (enc q) σ

/-- A single-component suite is perfectly complete if its component is. -/
theorem perfectlyComplete_single {X PK SK S : Type} (sig : SignatureAlg ProbComp X PK SK S)
    (enc : Γ × M → X) (h : sig.PerfectlyComplete ProbCompRuntime.probComp) :
    (single sig enc).PerfectlyComplete ProbCompRuntime.probComp := by
  rw [perfectlyComplete_iff_forall_mem_support] at h ⊢
  intro pk sk hk q σ hσ v hv
  exact h pk sk hk _ σ hσ v hv

/-- **Correctness of the composite**: it is perfectly complete if both components are. -/
theorem perfectlyComplete_composite (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (h₁ : sig₁.PerfectlyComplete ProbCompRuntime.probComp)
    (h₂ : sig₂.PerfectlyComplete ProbCompRuntime.probComp) :
    (composite sig₁ sig₂ enc H ctx).PerfectlyComplete ProbCompRuntime.probComp := by
  rw [perfectlyComplete_iff_forall_mem_support] at h₁ h₂ ⊢
  rintro ⟨pk₁, pk₂⟩ ⟨sk₁, sk₂⟩ hk q ⟨σ₁, σ₂⟩ hσ v hv
  simp only [composite, mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hk hσ hv
  obtain ⟨ks₁, hks₁, ks₂, hks₂, ⟨rfl, rfl⟩, rfl, rfl⟩ := hk
  obtain ⟨τ₁, hτ₁, τ₂, hτ₂, rfl, rfl⟩ := hσ
  obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := hv
  simp [h₁ _ _ hks₁ _ _ hτ₁ v₁ hv₁, h₂ _ _ hks₂ _ _ hτ₂ v₂ hv₂]

/-- Paper 1, Theorem `thm:composite`, query count: the number of signing queries of `B₁` has
the distribution of the number of signing queries of `A` in the simulated run (on each run they
are equal, since `B₁`'s log is `A`'s log mapped by `proj₁`). -/
theorem queryCount_main₁ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (main : PK₁ × PK₂ → OracleComp (CompositeSpec Γ M S₁ S₂) ((Γ × M) × (S₁ × S₂)))
    (pk₁ : PK₁) (sk₁ : SK₁) :
    (fun z => z.2.length) <$> sig₁.runWithSigningOracle pk₁ sk₁ (main₁ sig₂ enc H ctx main pk₁) =
      (do
        let ks ← sig₂.keygen
        let r ← (composite sig₁ sig₂ enc H ctx).runWithSigningOracle (pk₁, ks.1) (sk₁, ks.2)
          (main (pk₁, ks.1))
        return r.2.length) := by
  rw [runWithSigningOracle_main₁]
  simp

/-- Paper 1, Theorem `thm:composite`, query count for `B₂`. -/
theorem queryCount_main₂ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (main : PK₁ × PK₂ → OracleComp (CompositeSpec Γ M S₁ S₂) ((Γ × M) × (S₁ × S₂)))
    (pk₂ : PK₂) (sk₂ : SK₂) :
    (fun z => z.2.length) <$> sig₂.runWithSigningOracle pk₂ sk₂ (main₂ sig₁ enc H ctx main pk₂) =
      (do
        let ks ← sig₁.keygen
        let r ← (composite sig₁ sig₂ enc H ctx).runWithSigningOracle (ks.1, pk₂) (ks.2, sk₂)
          (main (ks.1, pk₂))
        return r.2.length) := by
  rw [runWithSigningOracle_main₂]
  simp

/-- Non-vacuity: query `q₀` and replay the answer. -/
def replayAdversary (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) : (composite sig₁ sig₂ enc H ctx).StrongUnforgeableAdversary where
  main _ := do
    let σ ← (CompositeSpec Γ M S₁ S₂).query (.inr q₀)
    return (q₀, σ)

/-- The run of the replay adversary. -/
theorem run_replayAdversary (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) (pk : PK₁ × PK₂) (sk : SK₁ × SK₂) :
    (composite sig₁ sig₂ enc H ctx).runWithSigningOracle pk sk
        ((replayAdversary sig₁ sig₂ enc H ctx q₀).main pk) = (do
      let σ ← (composite sig₁ sig₂ enc H ctx).sign pk sk q₀
      return ((q₀, σ), [⟨q₀, σ⟩])) := by
  simp [SignatureAlg.runWithSigningOracle_def, SignatureAlg.signingOracle, replayAdversary]

/-- Non-vacuity: replaying a composite signature never wins SUF-CMA. -/
theorem strongUnforgeableAdvantage_replayAdversary (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
      (replayAdversary sig₁ sig₂ enc H ctx q₀) = 0 := by
  rw [SignatureAlg.strongUnforgeableAdvantage, ProbCompRuntime.probComp_evalDist]
  refine evalDist_true_eq_zero fun b hb => ?_
  simp only [SignatureAlg.strongUnforgeableExperiment, run_replayAdversary,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨ks, -, r, hr, v, -, rfl⟩ := hb
  obtain ⟨σ, -, rfl⟩ := hr
  simp [SignatureAlg.signingLogContains]

/-- Non-vacuity: replaying a composite signature never wins EUF-CMA. -/
theorem unforgeableAdvantage_replayAdversary (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
      (replayAdversary sig₁ sig₂ enc H ctx q₀).toUnforgeableAdversary = 0 := by
  refine le_antisymm ?_ zero_le
  rw [← strongUnforgeableAdvantage_replayAdversary sig₁ sig₂ enc H ctx q₀]
  exact SignatureAlg.unforgeableAdvantage_le_strongUnforgeableAdvantage _ _

/-- Non-vacuity: output a fixed pair without any signing query. -/
def trivialForger (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) (σ₀ : S₁ × S₂) : (composite sig₁ sig₂ enc H ctx).UnforgeableAdversary where
  main _ := pure (q₀, σ₀)

/-- Non-vacuity: the EUF-CMA game can be won. If both components accept every signature, the
trivial forger wins with probability one. -/
theorem unforgeableAdvantage_trivialForger (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : M → Δ) (ctx : C)
    (q₀ : Γ × M) (σ₀ : S₁ × S₂) (hv₁ : ∀ pk x σ, sig₁.verify pk x σ = pure true)
    (hv₂ : ∀ pk y σ, sig₂.verify pk y σ = pure true) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
      (trivialForger sig₁ sig₂ enc H ctx q₀ σ₀) = 1 := by
  rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.probComp_evalDist]
  refine evalDist_true_eq_one fun b hb => ?_
  simp [SignatureAlg.unforgeableExperiment, trivialForger, composite, hv₁, hv₂,
    SignatureAlg.runWithSigningOracle_def] at hb
  simp [hb]


/-! ## The two stripping attacks of `prop:strip` -/

section suites

variable {L : Type}

/-- The stripping game for the Ed25519 component: shared key of `sig₁`; hybrid suite LC-H1
(`composite sig₁ sig₂ (fmt sH1) Hh ctx`); target suite `single sig₁ (prepare (fmt sC0) Ht)`
(LC-C0). -/
noncomputable def stripAdvantageEd (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (fmt : L → Γ → Δ → E) (sH1 sC0 : L)
    (Hh Ht : M → Δ) (ctx : C)
    (adv : PK₁ × PK₂ → OracleComp (StripSpec (Γ × M) (S₁ × S₂) S₁) ((Γ × M) × S₁)) : ℝ≥0∞ :=
  stripAdvantage sig₁ sig₂.keygen (fun pk₁ pk₂ => (pk₁, pk₂))
    (fun pk₁ sk₁ pk₂ sk₂ => (composite sig₁ sig₂ (fmt sH1) Hh ctx).sign (pk₁, pk₂) (sk₁, sk₂))
    (prepare (fmt sC0) Ht) adv

/-- The reduction `B` for the Ed25519 component: LC-C0 queries are forwarded as
`fmt sC0 γ (Ht m)`, LC-H1 queries as `fmt sH1 γ (Hh m)` with self-made `sig₂` signatures. -/
def stripReductionEd (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (fmt : L → Γ → Δ → E) (sH1 sC0 : L)
    (Hh Ht : M → Δ) (ctx : C)
    (adv : PK₁ × PK₂ → OracleComp (StripSpec (Γ × M) (S₁ × S₂) S₁) ((Γ × M) × S₁)) :
    sig₁.UnforgeableAdversary :=
  stripReduction sig₁ sig₂.keygen (fun pk₁ pk₂ => (pk₁, pk₂))
    (fun _ _ _ => (pure () : ProbComp Unit)) (prepare (fmt sH1) Hh)
    (fun pk₂ sk₂ q _ σ₁ => do
      let σ₂ ← sig₂.sign pk₂ sk₂ (prepare (fmt sH1) Hh q, ctx)
      return (σ₁, σ₂))
    (prepare (fmt sC0) Ht) adv

/-- The collision finder `C` for the Ed25519 component. -/
def stripCollisionFinderEd [DecidableEq Γ] [DecidableEq M] [DecidableEq Δ]
    (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (fmt : L → Γ → Δ → E) (sH1 sC0 : L)
    (Hh Ht : M → Δ) (ctx : C)
    (adv : PK₁ × PK₂ → OracleComp (StripSpec (Γ × M) (S₁ × S₂) S₁) ((Γ × M) × S₁)) :
    CRAdversary M :=
  stripCollisionFinder sig₁ sig₂.keygen (fun pk₁ pk₂ => (pk₁, pk₂))
    (fun pk₁ sk₁ pk₂ sk₂ => (composite sig₁ sig₂ (fmt sH1) Hh ctx).sign (pk₁, pk₂) (sk₁, sk₂))
    (fmt sC0) Ht adv

/-- **Paper 1, Proposition `prop:strip`, Ed25519 component.** If `fmt` is injective and the suite
identifiers differ, `Pr[A succeeds] ≤ Adv_Sig₁(B) + Adv_cr_Ht(C)`. -/
theorem stripAdvantageEd_le [DecidableEq Γ] [DecidableEq M] [DecidableEq Δ]
    (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (fmt : L → Γ → Δ → E) (sH1 sC0 : L)
    (Hh Ht : M → Δ) (ctx : C)
    (hfmt : ∀ s γ δ s' γ' δ', fmt s γ δ = fmt s' γ' δ' → s = s' ∧ γ = γ' ∧ δ = δ')
    (hs : sC0 ≠ sH1)
    (adv : PK₁ × PK₂ → OracleComp (StripSpec (Γ × M) (S₁ × S₂) S₁) ((Γ × M) × S₁)) :
    stripAdvantageEd sig₁ sig₂ fmt sH1 sC0 Hh Ht ctx adv ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (stripReductionEd sig₁ sig₂ fmt sH1 sC0 Hh Ht ctx adv) +
        crAdvantage Ht (stripCollisionFinderEd sig₁ sig₂ fmt sH1 sC0 Hh Ht ctx adv) :=
  stripAdvantage_le sig₁ sig₂.keygen (fun pk₁ pk₂ => (pk₁, pk₂))
    (fun pk₁ sk₁ pk₂ sk₂ => (composite sig₁ sig₂ (fmt sH1) Hh ctx).sign (pk₁, pk₂) (sk₁, sk₂))
    (fun _ _ _ => (pure () : ProbComp Unit)) (prepare (fmt sH1) Hh)
    (fun pk₂ sk₂ q _ σ₁ => do
      let σ₂ ← sig₂.sign pk₂ sk₂ (prepare (fmt sH1) Hh q, ctx)
      return (σ₁, σ₂))
    (fmt sC0) Ht
    (fun _ _ _ _ _ => by simp [composite])
    (fun _ _ _ _ h => (hfmt _ _ _ _ _ _ h).2)
    (fun _ _ h => hs (hfmt _ _ _ _ _ _ h).1.symm) adv

/-- The stripping game for the ML-DSA component: shared key of `sig₂`; hybrid suite LC-H1; target
suite `single sig₂ (q ↦ (fmt sP γ (Ht m), ctxP))`, an ML-DSA-only suite with suite identifier
`sP` and context string `ctxP`. -/
noncomputable def stripAdvantageML (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (fmt : L → Γ → Δ → E) (sH1 sP : L)
    (Hh Ht : M → Δ) (ctx ctxP : C)
    (adv : PK₁ × PK₂ → OracleComp (StripSpec (Γ × M) (S₁ × S₂) S₂) ((Γ × M) × S₂)) : ℝ≥0∞ :=
  stripAdvantage sig₂ sig₁.keygen (fun pk₂ pk₁ => (pk₁, pk₂))
    (fun pk₂ sk₂ pk₁ sk₁ => (composite sig₁ sig₂ (fmt sH1) Hh ctx).sign (pk₁, pk₂) (sk₁, sk₂))
    (prepare (fun γ δ => (fmt sP γ δ, ctxP)) Ht) adv

/-- The reduction `B` for the ML-DSA component. -/
def stripReductionML (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (fmt : L → Γ → Δ → E) (sH1 sP : L)
    (Hh Ht : M → Δ) (ctx ctxP : C)
    (adv : PK₁ × PK₂ → OracleComp (StripSpec (Γ × M) (S₁ × S₂) S₂) ((Γ × M) × S₂)) :
    sig₂.UnforgeableAdversary :=
  stripReduction sig₂ sig₁.keygen (fun pk₂ pk₁ => (pk₁, pk₂))
    (fun pk₁ sk₁ q => sig₁.sign pk₁ sk₁ (prepare (fmt sH1) Hh q))
    (fun q => (prepare (fmt sH1) Hh q, ctx))
    (fun _ _ _ σ₁ σ₂ => (pure (σ₁, σ₂) : ProbComp (S₁ × S₂)))
    (prepare (fun γ δ => (fmt sP γ δ, ctxP)) Ht) adv

/-- The collision finder `C` for the ML-DSA component. -/
def stripCollisionFinderML [DecidableEq Γ] [DecidableEq M] [DecidableEq Δ]
    (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (fmt : L → Γ → Δ → E) (sH1 sP : L)
    (Hh Ht : M → Δ) (ctx ctxP : C)
    (adv : PK₁ × PK₂ → OracleComp (StripSpec (Γ × M) (S₁ × S₂) S₂) ((Γ × M) × S₂)) :
    CRAdversary M :=
  stripCollisionFinder sig₂ sig₁.keygen (fun pk₂ pk₁ => (pk₁, pk₂))
    (fun pk₂ sk₂ pk₁ sk₁ => (composite sig₁ sig₂ (fmt sH1) Hh ctx).sign (pk₁, pk₂) (sk₁, sk₂))
    (fun γ δ => (fmt sP γ δ, ctxP)) Ht adv

/-- **Paper 1, Proposition `prop:strip`, ML-DSA component, using its context string.** If `fmt` is
injective and the target suite differs from LC-H1 in its suite identifier or in its ML-DSA
context string, `Pr[A succeeds] ≤ Adv_Sig₂(B) + Adv_cr_Ht(C)`, with `sig₂`'s EUF-CMA game over
(message, context) pairs. -/
theorem stripAdvantageML_le [DecidableEq Γ] [DecidableEq M] [DecidableEq Δ]
    (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (fmt : L → Γ → Δ → E) (sH1 sP : L)
    (Hh Ht : M → Δ) (ctx ctxP : C)
    (hfmt : ∀ s γ δ s' γ' δ', fmt s γ δ = fmt s' γ' δ' → s = s' ∧ γ = γ' ∧ δ = δ')
    (hs : sP ≠ sH1 ∨ ctxP ≠ ctx)
    (adv : PK₁ × PK₂ → OracleComp (StripSpec (Γ × M) (S₁ × S₂) S₂) ((Γ × M) × S₂)) :
    stripAdvantageML sig₁ sig₂ fmt sH1 sP Hh Ht ctx ctxP adv ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (stripReductionML sig₁ sig₂ fmt sH1 sP Hh Ht ctx ctxP adv) +
        crAdvantage Ht (stripCollisionFinderML sig₁ sig₂ fmt sH1 sP Hh Ht ctx ctxP adv) :=
  stripAdvantage_le sig₂ sig₁.keygen (fun pk₂ pk₁ => (pk₁, pk₂))
    (fun pk₂ sk₂ pk₁ sk₁ => (composite sig₁ sig₂ (fmt sH1) Hh ctx).sign (pk₁, pk₂) (sk₁, sk₂))
    (fun pk₁ sk₁ q => sig₁.sign pk₁ sk₁ (prepare (fmt sH1) Hh q))
    (fun q => (prepare (fmt sH1) Hh q, ctx))
    (fun _ _ _ σ₁ σ₂ => (pure (σ₁, σ₂) : ProbComp (S₁ × S₂)))
    (fun γ δ => (fmt sP γ δ, ctxP)) Ht
    (fun _ _ _ _ _ => by simp [composite])
    (fun _ _ _ _ h => (hfmt _ _ _ _ _ _ (Prod.mk.inj h).1).2)
    (fun _ _ h => by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      rcases hs with hs | hs
      · exact hs (hfmt _ _ _ _ _ _ h₁).1.symm
      · exact hs h₂.symm) adv

end suites

/-! ## LatticeCore byte-level instances -/

/-- The ASCII bytes of the ML-DSA context string `"LatticeCore/LC-H1"`. -/
def ctxH1 : List UInt8 :=
  [0x4C, 0x61, 0x74, 0x74, 0x69, 0x63, 0x65, 0x43, 0x6F, 0x72, 0x65, 0x2F,
   0x4C, 0x43, 0x2D, 0x48, 0x31]

/-- `Fmt` is injective, in the curried form the theorems use. -/
theorem Fmt_injective : ∀ s γ δ s' γ' δ', Fmt s γ δ = Fmt s' γ' δ' → s = s' ∧ γ = γ' ∧ δ = δ' :=
  fun _ _ _ _ _ _ h => Fmt_inj h

/-- **Paper 1, Theorem `thm:composite` for LC-H1** with the paper's byte encoding `Fmt LC-H1`. -/
theorem lcH1_unforgeableAdvantage_le [DecidableEq M] {C : Type}
    (sig₁ : SignatureAlg ProbComp (List UInt8) PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (List UInt8 × C) PK₂ SK₂ S₂) (H : M → Digest) (ctx : C)
    (A : (composite sig₁ sig₂ (Fmt lcH1) H ctx).UnforgeableAdversary) :
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp A ≤
      min (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (reduction₁ sig₁ sig₂ (Fmt lcH1) H ctx A))
        (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (reduction₂ sig₁ sig₂ (Fmt lcH1) H ctx A)) +
        crAdvantage H (collisionFinder sig₁ sig₂ (Fmt lcH1) H ctx A.main) :=
  unforgeableAdvantage_le sig₁ sig₂ (Fmt lcH1) H ctx (fun _ _ _ _ h => (Fmt_inj h).2) A

/-- **Paper 1, Proposition `prop:strip`, Ed25519 component, for LC-H1 and LC-C0** with the paper's
byte encoding and the same hash `H` in both suites. -/
theorem lcC0_stripAdvantage_le [DecidableEq M] {C : Type}
    (sig₁ : SignatureAlg ProbComp (List UInt8) PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (List UInt8 × C) PK₂ SK₂ S₂) (H : M → Digest) (ctx : C)
    (adv : PK₁ × PK₂ →
      OracleComp (StripSpec (AppContext × M) (S₁ × S₂) S₁) ((AppContext × M) × S₁)) :
    stripAdvantageEd sig₁ sig₂ Fmt lcH1 lcC0 H H ctx adv ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (stripReductionEd sig₁ sig₂ Fmt lcH1 lcC0 H H ctx adv) +
        crAdvantage H (stripCollisionFinderEd sig₁ sig₂ Fmt lcH1 lcC0 H H ctx adv) :=
  stripAdvantageEd_le sig₁ sig₂ Fmt lcH1 lcC0 H H ctx Fmt_injective lcC0_ne_lcH1 adv

/-- The ASCII bytes of the suite identifier `"LC-P1"`. In this file it labels a **hypothetical**
ML-DSA-65-only suite that shares LC-H1's ML-DSA-65 key (`lcP1_stripAdvantage_le`). The prototype's
LC-P1 is ML-DSA-87 with a SHA-512 pre-hash, so it cannot share that key and is not covered. -/
def lcP1 : SuiteId := ⟨[0x4C, 0x43, 0x2D, 0x50, 0x31], by decide⟩

/-- The ASCII bytes of the ML-DSA context string `"LatticeCore/LC-P1"` (used for the hypothetical
ML-DSA-65-only suite of `lcP1_stripAdvantage_le`). -/
def ctxP1 : List UInt8 :=
  [0x4C, 0x61, 0x74, 0x74, 0x69, 0x63, 0x65, 0x43, 0x6F, 0x72, 0x65, 0x2F,
   0x4C, 0x43, 0x2D, 0x50, 0x31]

/-- The suite identifiers of LC-P1 and LC-H1 differ. -/
theorem lcP1_ne_lcH1 : lcP1 ≠ lcH1 := by decide

/-- **Paper 1, Proposition `prop:strip`, ML-DSA component, with the paper's byte encoding**: LC-H1
(ML-DSA context `"LatticeCore/LC-H1"`) against an ML-DSA-only suite with identifier `sP` and context
`ctxP` under a shared ML-DSA key, whenever the identifier or the context string differs. The two
suites may use different pre-hashes (`Hh` for LC-H1, `Ht` for the target suite). -/
theorem mlDSA_stripAdvantage_le [DecidableEq M]
    (sig₁ : SignatureAlg ProbComp (List UInt8) PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (List UInt8 × List UInt8) PK₂ SK₂ S₂) (Hh Ht : M → Digest)
    (sP : SuiteId) (ctxP : List UInt8) (hs : sP ≠ lcH1 ∨ ctxP ≠ ctxH1)
    (adv : PK₁ × PK₂ →
      OracleComp (StripSpec (AppContext × M) (S₁ × S₂) S₂) ((AppContext × M) × S₂)) :
    stripAdvantageML sig₁ sig₂ Fmt lcH1 sP Hh Ht ctxH1 ctxP adv ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (stripReductionML sig₁ sig₂ Fmt lcH1 sP Hh Ht ctxH1 ctxP adv) +
        crAdvantage Ht (stripCollisionFinderML sig₁ sig₂ Fmt lcH1 sP Hh Ht ctxH1 ctxP adv) :=
  stripAdvantageML_le sig₁ sig₂ Fmt lcH1 sP Hh Ht ctxH1 ctxP Fmt_injective hs adv

/-- Paper 1, Proposition `prop:strip`, ML-DSA component, for a **hypothetical** ML-DSA-65-only
suite labelled LC-P1, with context `"LatticeCore/LC-P1"`, that shares LC-H1's ML-DSA-65 key. The
prototype's LC-P1 uses ML-DSA-87 (with a SHA-512 pre-hash) and cannot share LC-H1's key, so this
theorem does not describe the deployed LC-P1; it illustrates `mlDSA_stripAdvantage_le`, which
covers any ML-DSA-only suite on LC-H1's key that differs in its identifier or context string. -/
theorem lcP1_stripAdvantage_le [DecidableEq M]
    (sig₁ : SignatureAlg ProbComp (List UInt8) PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (List UInt8 × List UInt8) PK₂ SK₂ S₂) (Hh Ht : M → Digest)
    (adv : PK₁ × PK₂ →
      OracleComp (StripSpec (AppContext × M) (S₁ × S₂) S₂) ((AppContext × M) × S₂)) :
    stripAdvantageML sig₁ sig₂ Fmt lcH1 lcP1 Hh Ht ctxH1 ctxP1 adv ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (stripReductionML sig₁ sig₂ Fmt lcH1 lcP1 Hh Ht ctxH1 ctxP1 adv) +
        crAdvantage Ht (stripCollisionFinderML sig₁ sig₂ Fmt lcH1 lcP1 Hh Ht ctxH1 ctxP1 adv) :=
  mlDSA_stripAdvantage_le sig₁ sig₂ Hh Ht lcP1 ctxP1 (Or.inl lcP1_ne_lcH1) adv

/-- The LC-H1 scheme with the paper's byte encoding and ML-DSA context `"LatticeCore/LC-H1"`. -/
abbrev lcH1Scheme (sig₁ : SignatureAlg ProbComp (List UInt8) PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (List UInt8 × List UInt8) PK₂ SK₂ S₂) (H : M → Digest) :=
  composite sig₁ sig₂ (Fmt lcH1) H ctxH1

/-- The LC-C0 scheme: Ed25519 alone on `Fmt(LC-C0, γ, H(m))`. -/
abbrev lcC0Scheme (sig₁ : SignatureAlg ProbComp (List UInt8) PK₁ SK₁ S₁) (H : M → Digest) :=
  single sig₁ (prepare (Fmt lcC0) H)

/-- **Correctness of LC-H1**: perfectly complete if both components are. -/
theorem perfectlyComplete_lcH1Scheme (sig₁ : SignatureAlg ProbComp (List UInt8) PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (List UInt8 × List UInt8) PK₂ SK₂ S₂) (H : M → Digest)
    (h₁ : sig₁.PerfectlyComplete ProbCompRuntime.probComp)
    (h₂ : sig₂.PerfectlyComplete ProbCompRuntime.probComp) :
    (lcH1Scheme sig₁ sig₂ H).PerfectlyComplete ProbCompRuntime.probComp :=
  perfectlyComplete_composite sig₁ sig₂ _ H _ h₁ h₂

/-- **Correctness of LC-C0**: perfectly complete if Ed25519 is. -/
theorem perfectlyComplete_lcC0Scheme (sig₁ : SignatureAlg ProbComp (List UInt8) PK₁ SK₁ S₁)
    (H : M → Digest) (h₁ : sig₁.PerfectlyComplete ProbCompRuntime.probComp) :
    (lcC0Scheme sig₁ H).PerfectlyComplete ProbCompRuntime.probComp :=
  perfectlyComplete_single sig₁ _ h₁

/-- The target suite of the Ed25519 stripping game for LC-H1 is LC-C0: its signing oracle signs
with `lcC0Scheme` and its winning condition verifies with `lcC0Scheme`. -/
theorem stripOracles_inr_lcC0 (sig₁ : SignatureAlg ProbComp (List UInt8) PK₁ SK₁ S₁)
    {Sh PKo SKo : Type} (hybSign : PK₁ → SK₁ → PKo → SKo → AppContext × M → ProbComp Sh)
    (H : M → Digest) (pk : PK₁) (sk : SK₁) (pko : PKo) (sko : SKo) (q : AppContext × M) :
    stripOracles sig₁ hybSign (prepare (Fmt lcC0) H) pk sk pko sko (Sum.inr q) =
        (lcC0Scheme sig₁ H).sign pk sk q ∧
      ∀ σ, sig₁.verify pk (prepare (Fmt lcC0) H q) σ = (lcC0Scheme sig₁ H).verify pk q σ :=
  ⟨rfl, fun _ => rfl⟩


end Composite

end LeanRecords
