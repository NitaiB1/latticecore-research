/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import LeanRecords.Deps

/-!
# Batch signature schemes and their unforgeability game

A batch signature scheme signs a whole batch of messages at once and returns one signature per
message; each message is then verified on its own. This file defines the syntax and the
existential-unforgeability game against a batch-signing oracle (BEUF-CMA in the terminology of
*Batch Signatures, Revisited*, CT-RSA 2024).

## Main definitions

* `LeanRecords.Batch M N`: a list of at most `N` messages.
* `LeanRecords.BatchSignatureAlg M PK SK S N`: key generation, batch signing (a batch of at most
  `N` messages to a list of per-message signatures) and single-message verification, all in
  `ProbComp`.
* `LeanRecords.BatchSignatureAlg.runWithBatchOracle`: run an adversary with uniform coins and a
  logged batch-signing oracle.
* `LeanRecords.BatchSignatureAlg.signedIn log msg`: whether `msg` occurs in some batch of `log`.
* `LeanRecords.BatchSignatureAlg.PerfectlyComplete`: perfect completeness. For every key pair
  that key generation can output and every batch, every possible output of `signBatch` has one
  signature per message, in batch order, and the signature at position `j` verifies `B[j]` with
  certainty. This rules out degenerate schemes (for example `signBatch` returning `[]`), which
  would win the security game vacuously.
* `LeanRecords.BatchSignatureAlg.Adversary`, `LeanRecords.BatchSignatureAlg.experiment`,
  `LeanRecords.BatchSignatureAlg.advantage`: the batch EUF-CMA game (BEUF-CMA). The adversary
  submits batches of its choice, adaptively, sees every per-message signature of every batch, and
  wins with a pair `(msg, σ)` that verifies when `msg` occurs in none of the submitted batches.

## Main statements

* `LeanRecords.perfectlyComplete_iff_forall_mem_support`: for a `ProbComp` signature scheme,
  VCVio's `SignatureAlg.PerfectlyComplete` (the keygen-sign-verify run accepts with probability
  one) holds exactly when every verification of an honest signature under a key pair in the
  support of key generation returns `true`.
* `LeanRecords.BatchSignatureAlg.PerfectlyComplete.length_eq`,
  `LeanRecords.BatchSignatureAlg.PerfectlyComplete.evalDist_verify_eq_one`: under perfect
  completeness, an honest batch signature has one entry per message, and each entry verifies its
  message with probability one.
-/

open OracleSpec OracleComp ENNReal

namespace LeanRecords

/-- **Perfect completeness of a root scheme, support form.** For a `ProbComp` signature scheme,
VCVio's `PerfectlyComplete` (for every message, the keygen-sign-verify run accepts with probability
one) holds exactly when, for every key pair in the support of key generation, every message and
every signature in the support of signing, every possible result of verification is `true`. -/
theorem perfectlyComplete_iff_forall_mem_support {D PK SK S : Type}
    (sig : SignatureAlg ProbComp D PK SK S) :
    sig.PerfectlyComplete ProbCompRuntime.probComp ↔
      ∀ pk sk, (pk, sk) ∈ support sig.keygen → ∀ x σ, σ ∈ support (sig.sign pk sk x) →
        ∀ v ∈ support (sig.verify pk x σ), v = true := by
  simp only [SignatureAlg.PerfectlyComplete, ProbCompRuntime.probComp_evalDist]
  have key : ∀ x : D, (𝒟[(do
      let (pk, sk) ← sig.keygen
      let σ ← sig.sign pk sk x
      sig.verify pk x σ)] {true} = 1 ↔ _) := fun x =>
    evalDist_apply_setOf_eq_one_iff_forall_mem_support _ (fun b : Bool => b = true)
  simp only [key, mem_support_bind_iff, forall_exists_index, and_imp, Prod.forall]
  exact ⟨fun h pk sk hk x σ hσ v hv => h x v pk sk hk σ hσ hv,
    fun h x v pk sk hk σ hσ hv => h pk sk hk x σ hσ v hv⟩

/-- A batch: a list of at most `N` messages. The bound `N` is the capacity of the scheme (for a
Merkle batch of depth `d`, `N = 2 ^ d`); the adversary may submit any batch within it. -/
abbrev Batch (M : Type) (N : ℕ) : Type := {B : List M // B.length ≤ N}

/-- A batch signature scheme with messages `M`, public keys `PK`, secret keys `SK`, per-message
signatures `S` and batch capacity `N`. -/
structure BatchSignatureAlg (M PK SK S : Type) (N : ℕ) where
  /-- Sample a key pair. -/
  keygen : ProbComp (PK × SK)
  /-- Sign a batch, returning one signature per message, in the order of the batch. -/
  signBatch (pk : PK) (sk : SK) (B : Batch M N) : ProbComp (List S)
  /-- Verify a single message against a per-message signature. -/
  verify (pk : PK) (msg : M) (σ : S) : ProbComp Bool

namespace BatchSignatureAlg

variable {M PK SK S : Type} {N : ℕ}

/-! ### Completeness -/

/-- **Perfect completeness of a batch signature scheme.** For every key pair `(pk, sk)` in the
support of key generation and every batch `B` (of at most `N` messages), every possible output
`sigs` of `signBatch pk sk B` has exactly one signature per message, and for each position
`j < B.length` every possible result of verifying `B[j]` against `sigs[j]` is `true`. So
signatures come in batch order, and each verifies its own message with certainty
(`PerfectlyComplete.evalDist_verify_eq_one`). -/
def PerfectlyComplete (bs : BatchSignatureAlg M PK SK S N) : Prop :=
  ∀ pk sk, (pk, sk) ∈ support bs.keygen → ∀ B : Batch M N, ∀ sigs ∈ support (bs.signBatch pk sk B),
    ∃ hlen : sigs.length = B.1.length, ∀ (j : ℕ) (hj : j < B.1.length),
      ∀ v ∈ support (bs.verify pk B.1[j] (sigs[j]'(hlen ▸ hj))), v = true

/-- Under perfect completeness, an honest batch signature has one entry per message. -/
theorem PerfectlyComplete.length_eq {bs : BatchSignatureAlg M PK SK S N}
    (h : bs.PerfectlyComplete) {pk : PK} {sk : SK} (hk : (pk, sk) ∈ support bs.keygen)
    (B : Batch M N) {sigs : List S} (hs : sigs ∈ support (bs.signBatch pk sk B)) :
    sigs.length = B.1.length :=
  (h pk sk hk B sigs hs).1

/-- Under perfect completeness, the `j`-th entry of an honest batch signature verifies `B[j]` with
probability one. -/
theorem PerfectlyComplete.evalDist_verify_eq_one {bs : BatchSignatureAlg M PK SK S N}
    (h : bs.PerfectlyComplete) {pk : PK} {sk : SK} (hk : (pk, sk) ∈ support bs.keygen)
    (B : Batch M N) {sigs : List S} (hs : sigs ∈ support (bs.signBatch pk sk B)) (j : ℕ)
    (hj : j < B.1.length) :
    ∃ hj' : j < sigs.length, 𝒟[bs.verify pk B.1[j] sigs[j]] {true} = 1 := by
  obtain ⟨hlen, hv⟩ := h pk sk hk B sigs hs
  exact ⟨hlen ▸ hj, (evalDist_apply_setOf_eq_one_iff_forall_mem_support _ (· = true)).2
    (hv j hj)⟩

/-! ### The unforgeability game -/

/-- The logged batch-signing oracle: each queried batch is signed with `signBatch pk sk`, and the
batch is logged with the list of signatures it received. -/
@[reducible] def batchSigningOracle (bs : BatchSignatureAlg M PK SK S N) (pk : PK) (sk : SK) :
    QueryImpl (Batch M N →ₒ List S) (WriterT (QueryLog (Batch M N →ₒ List S)) ProbComp) :=
  QueryImpl.withLogging ⟨bs.signBatch pk sk⟩

/-- Run `oa` with its uniform coins passed through and its batch queries answered by the logged
batch-signing oracle under `(pk, sk)`. Returns the output and the log of signed batches. -/
def runWithBatchOracle (bs : BatchSignatureAlg M PK SK S N) (pk : PK) (sk : SK) {α : Type}
    (oa : OracleComp (unifSpec + (Batch M N →ₒ List S)) α) :
    ProbComp (α × QueryLog (Batch M N →ₒ List S)) :=
  (simulateQ (unifSpec.passthrough + bs.batchSigningOracle pk sk) oa).run

/-- Whether `msg` occurs in one of the batches recorded in `log`. -/
def signedIn [DecidableEq M] (log : QueryLog (Batch M N →ₒ List S)) (msg : M) : Bool :=
  log.any fun e => decide (msg ∈ e.1.1)

lemma signedIn_eq_false_iff [DecidableEq M] (log : QueryLog (Batch M N →ₒ List S)) (msg : M) :
    signedIn log msg = false ↔ ∀ e ∈ log, msg ∉ e.1.1 := by
  simp [signedIn]

/-- A batch EUF-CMA adversary: given the public key, with uniform coins and a batch-signing
oracle, it outputs a candidate forgery `(msg, σ)`. -/
structure Adversary (_bs : BatchSignatureAlg M PK SK S N) where
  /-- The adversary's program. -/
  main (pk : PK) : OracleComp (unifSpec + (Batch M N →ₒ List S)) (M × S)

/-- The batch EUF-CMA experiment: sample keys, run the adversary against the logged
batch-signing oracle, and accept when the forgery verifies and its message occurs in no
submitted batch. -/
def experiment [DecidableEq M] {bs : BatchSignatureAlg M PK SK S N} (adv : Adversary bs) :
    ProbComp Bool := do
  let (pk, sk) ← bs.keygen
  let ((msg, σ), log) ← bs.runWithBatchOracle pk sk (adv.main pk)
  let v ← bs.verify pk msg σ
  return (!signedIn log msg && v)

/-- The batch EUF-CMA advantage: the probability that `experiment adv` accepts. -/
noncomputable def advantage [DecidableEq M] {bs : BatchSignatureAlg M PK SK S N}
    (adv : Adversary bs) : ℝ≥0∞ :=
  𝒟[experiment adv] {true}

end BatchSignatureAlg

end LeanRecords
