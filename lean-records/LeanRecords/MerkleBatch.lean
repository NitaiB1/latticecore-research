/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import LeanRecords.BatchSignature
import LeanRecords.LoggedRun
import LeanRecords.MerkleTree

/-!
# The Merkle batch signature and its unforgeability

A signature scheme `sig` on digests `D` and a keyed hash family `H` on tree inputs give a batch
signature scheme: to sign a batch `B` of at most `2 ^ d` messages, build the padded,
domain-separated Merkle tree of depth `d` over `B` under the public hash key `s`, sign its root
once with `sig`, and give message `B[i]` the signature `(σ_root, i, authPath i)`. A single message
is verified by recomputing the root from the message, the index and the path, and verifying the
root signature.

The security proof follows VCVio's hash-and-sign proof (`HashAndSign.unforgeableAdvantage_le`). A
forgery `(m, (σ, i, path))` either recomputes a root that no batch query produced, which is a
forgery against `sig` (`sigReduction`), or recomputes the root of a batch `B` that was signed; as
`m ∉ B`, the Merkle extractor then turns the opening into a collision of `H` under `s`
(`crReduction`).

## Main definitions

* `LeanRecords.MerkleBatch.scheme sig H d`: the Merkle batch signature scheme of depth `d`.
* `LeanRecords.MerkleBatch.sigReduction`: the EUF-CMA forger against `sig`. It samples the hash key,
  answers each batch query by computing the root, querying its own signing oracle on the root and
  computing the paths, and outputs the recomputed root of the forgery with its root signature.
* `LeanRecords.MerkleBatch.crReduction`: the keyed-CR adversary against `H`. It samples a key pair
  of `sig`, runs the forger against the honest batch-signing oracle, finds the first signed batch
  whose root the forgery recomputes, and extracts a collision from the opening.

## Main statements

* `LeanRecords.MerkleBatch.verify_records`: verifying a message against its honest record is
  verifying the record's root signature on the root, for any root signature.
* `LeanRecords.MerkleBatch.length_of_mem_support_signBatch`: every possible output of `signBatch`
  has one per-message signature per message of the batch.
* `LeanRecords.MerkleBatch.perfectlyComplete_scheme`: batch completeness. If the root scheme is
  perfectly complete (VCVio's `SignatureAlg.PerfectlyComplete`), so is the batch scheme
  (`BatchSignatureAlg.PerfectlyComplete`).
* `LeanRecords.MerkleBatch.map_runWithSigningOracle_reductionMain`: the simulation, i.e. running the
  signature forger against `sig`'s signing oracle is running the batch forger against the batch
  oracle, with the signed digests being the roots of the signed batches.
* `LeanRecords.MerkleBatch.advantage_le`: the batch EUF-CMA advantage of any adversary is at most
  the EUF-CMA advantage of `sigReduction` against `sig` plus the keyed-CR advantage of
  `crReduction` against `H`.
* `LeanRecords.MerkleBatch.queryCount_reductionMain`, `queryCount_sigReduction_le`: the reduction
  makes exactly one signing query per batch query of the adversary (so at most `q` for `q`).
-/

open OracleSpec OracleComp ENNReal CollisionResistance

namespace LeanRecords

namespace MerkleBatch

variable {M D Kh PK SK S : Type}

/-! ## Construction -/

/-- The per-message signature: the root signature, the leaf index and the authentication path. -/
abbrev RecordSig (S D : Type) : Type := S × ℕ × List D

/-- The batch-oracle interface of the depth-`d` scheme. -/
abbrev BatchSpec (M S D : Type) (d : ℕ) := Batch M (2 ^ d) →ₒ List (RecordSig S D)

/-- The per-message signatures of a batch `B` whose root signature is `σ`. -/
def records (h : TreeInput M D → D) (d : ℕ) (B : List M) (σ : S) : List (RecordSig S D) :=
  (List.range B.length).map fun i => (σ, i, MerkleTree.authPath h d B i)

/-- The syntactic check on a per-message signature: a path of length `d` and an index `< 2 ^ d`. -/
def wellFormed (d : ℕ) (rs : RecordSig S D) : Bool :=
  decide (rs.2.2.length = d ∧ rs.2.1 < 2 ^ d)

/-- **The Merkle batch signature of depth `d`.** The public key pairs a public key of `sig` with a
hash key. A batch is signed through the root of its padded tree; a message is verified by
recomputing the root from its index and path and verifying the root signature. -/
def scheme (sig : SignatureAlg ProbComp D PK SK S) (H : KeyedHashFamily Kh (TreeInput M D) D)
    (d : ℕ) : BatchSignatureAlg M (PK × Kh) SK (RecordSig S D) (2 ^ d) where
  keygen := do
    let (pk, sk) ← sig.keygen
    let s ← H.keygen
    return ((pk, s), sk)
  signBatch pk sk B := do
    let σ ← sig.sign pk.1 sk (MerkleTree.root (H.hash pk.2) d B.1)
    return records (H.hash pk.2) d B.1 σ
  verify pk msg rs := do
    let v ← sig.verify pk.1 (MerkleTree.recompute (H.hash pk.2) msg rs.2.1 rs.2.2) rs.1
    return (wellFormed d rs && v)

/-! ## Correctness -/

@[simp]
lemma length_records (h : TreeInput M D → D) (d : ℕ) (B : List M) (σ : S) :
    (records h d B σ).length = B.length := by
  simp [records]

/-- **Verification of an honest record.** For any root signature `σ`, verifying message `B[j]`
against the `j`-th record of `records … B σ` is verifying `σ` on the root of `B`: the path has
length `d`, the index is below `2 ^ d`, and the path recomputes the root. This is an equality of
computations; it does not say that `σ` verifies. Batch completeness, which combines it with
completeness of the root scheme, is `perfectlyComplete_scheme`. -/
theorem verify_records (sig : SignatureAlg ProbComp D PK SK S)
    (H : KeyedHashFamily Kh (TreeInput M D) D) (d : ℕ) (pk : PK) (s : Kh) (B : Batch M (2 ^ d))
    (σ : S) (j : ℕ) (hj : j < B.1.length) :
    (scheme sig H d).verify (pk, s) B.1[j] ((records (H.hash s) d B.1 σ)[j]'(by simpa using hj)) =
      sig.verify pk (MerkleTree.root (H.hash s) d B.1) σ := by
  have hj' : j < 2 ^ d := lt_of_lt_of_le hj B.2
  have hand : Bool.and true = id := funext fun b => Bool.true_and b
  simp [scheme, records, wellFormed, hj', MerkleTree.recompute_authPath _ d B.1 j hj B.2, hand]

/-- **Length.** Every possible output of `signBatch` has exactly one per-message signature per
message of the batch, whatever the keys. -/
theorem length_of_mem_support_signBatch (sig : SignatureAlg ProbComp D PK SK S)
    (H : KeyedHashFamily Kh (TreeInput M D) D) (d : ℕ) (pk : PK × Kh) (sk : SK)
    (B : Batch M (2 ^ d)) {sigs : List (RecordSig S D)}
    (hs : sigs ∈ support ((scheme sig H d).signBatch pk sk B)) :
    sigs.length = B.1.length := by
  simp only [scheme, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hs
  obtain ⟨σ, -, rfl⟩ := hs
  exact length_records _ _ _ _

/-- **Batch completeness.** If the root scheme is perfectly complete (VCVio's
`SignatureAlg.PerfectlyComplete` in `ProbComp`), the Merkle batch scheme is perfectly complete:
for every key pair from key generation and every batch of at most `2 ^ d` messages, every possible
output of `signBatch` has one signature per message, in batch order, and each verifies its message
with certainty. -/
theorem perfectlyComplete_scheme (sig : SignatureAlg ProbComp D PK SK S)
    (H : KeyedHashFamily Kh (TreeInput M D) D) (d : ℕ)
    (hsig : sig.PerfectlyComplete ProbCompRuntime.probComp) :
    (scheme sig H d).PerfectlyComplete := by
  rw [perfectlyComplete_iff_forall_mem_support] at hsig
  rintro ⟨pk₀, s⟩ sk hk B sigs hs
  simp only [scheme, mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hk hs
  obtain ⟨⟨pk₁, sk₁⟩, hk₁, s', -, ⟨rfl, rfl⟩, rfl⟩ := hk
  obtain ⟨σ, hσ, rfl⟩ := hs
  refine ⟨length_records _ _ _ _, fun j hj v hv => ?_⟩
  rw [verify_records sig H d pk₀ s B σ j hj] at hv
  exact hsig _ _ hk₁ _ _ hσ v hv

/-! ## The signature reduction -/

/-- How the signature forger answers one batch query: query its own signing oracle on the root of
the batch, then compute the per-message signatures. -/
def routing (H : KeyedHashFamily Kh (TreeInput M D) D) (d : ℕ) (s : Kh) :
    QueryImpl (BatchSpec M S D d) (OracleComp (D →ₒ S)) :=
  ⟨fun B => records (H.hash s) d B.1 <$>
    (liftM ((D →ₒ S).query (MerkleTree.root (H.hash s) d B.1)) : OracleComp (D →ₒ S) S)⟩

/-- The handler of the signature forger: uniform coins pass through, batch queries go through
`routing`. -/
def handler (H : KeyedHashFamily Kh (TreeInput M D) D) (d : ℕ) (s : Kh) :
    QueryImpl (unifSpec + BatchSpec M S D d) (OracleComp (unifSpec + (D →ₒ S))) :=
  (QueryImpl.id' unifSpec).addLift (routing H d s)

/-- The program of the signature forger: sample a hash key `s`, run the batch forger on `(pk, s)`
through `handler`, and output the root recomputed from the forged opening with its root
signature. -/
def reductionMain (H : KeyedHashFamily Kh (TreeInput M D) D) (d : ℕ)
    (main : PK × Kh → OracleComp (unifSpec + BatchSpec M S D d) (M × RecordSig S D)) (pk : PK) :
    OracleComp (unifSpec + (D →ₒ S)) (D × S) := do
  let s ← H.keygen
  let (msg, rs) ← simulateQ (handler H d s) (main (pk, s))
  return (MerkleTree.recompute (H.hash s) msg rs.2.1 rs.2.2, rs.1)

/-- **The EUF-CMA forger against the root scheme** built from a batch forger. -/
def sigReduction (sig : SignatureAlg ProbComp D PK SK S) (H : KeyedHashFamily Kh (TreeInput M D) D)
    (d : ℕ) (adversary : (scheme sig H d).Adversary) : sig.UnforgeableAdversary where
  main := reductionMain H d adversary.main

/-! ## The collision reduction -/

/-- The candidate collision from a run: find the first signed batch whose root equals the root
recomputed from the forged opening, and extract a collision from the opening against that batch.
If there is none, return a trivial pair. -/
def crCandidate [DecidableEq D] (h : TreeInput M D → D) (d : ℕ) (msg : M) (rs : RecordSig S D)
    (log : QueryLog (BatchSpec M S D d)) : TreeInput M D × TreeInput M D :=
  match log.find? (fun e => decide (MerkleTree.root h d e.1.1 =
      MerkleTree.recompute h msg rs.2.1 rs.2.2)) with
  | some e => MerkleTree.extractCollision h e.1.1 msg rs.2.1 rs.2.2
  | none => (.leaf msg, .leaf msg)

/-- **The keyed-CR adversary against the tree hash** built from a batch forger: given the hash key
`s`, sample a key pair of `sig`, run the forger against the honest batch-signing oracle and return
`crCandidate`. -/
def crReduction [DecidableEq D] (sig : SignatureAlg ProbComp D PK SK S)
    (H : KeyedHashFamily Kh (TreeInput M D) D) (d : ℕ) (adversary : (scheme sig H d).Adversary) :
    KeyedCRAdversary Kh (TreeInput M D) :=
  fun s => do
    let (pk, sk) ← sig.keygen
    let ((msg, rs), log) ← (scheme sig H d).runWithBatchOracle (pk, s) sk (adversary.main (pk, s))
    return crCandidate (H.hash s) d msg rs log

/-! ## Simulation -/

/-- Running a batch forger through `handler` against `sig`'s logged signing oracle is running it
against the batch-signing oracle of `scheme`: the outputs agree, and the signed digests are the
roots of the signed batches. -/
theorem map_run_simulateQ_handler (sig : SignatureAlg ProbComp D PK SK S)
    (H : KeyedHashFamily Kh (TreeInput M D) D) (d : ℕ) (pk : PK) (sk : SK) (s : Kh) {α : Type}
    (oa : OracleComp (unifSpec + BatchSpec M S D d) α) :
    Prod.map id (List.map Sigma.fst) <$>
        (simulateQ (unifSpec.passthrough + sig.signingOracle pk sk)
          (simulateQ (handler H d s) oa)).run =
      Prod.map id (List.map fun e => MerkleTree.root (H.hash s) d e.1.1) <$>
        (scheme sig H d).runWithBatchOracle (pk, s) sk oa := by
  rw [← QueryImpl.simulateQ_compose, handler, QueryImpl.passthrough_add_compose_addLift,
    BatchSignatureAlg.runWithBatchOracle]
  refine map_run_simulateQ_passthrough_eq _ _ _ _ (fun B => ?_) oa
  simp [routing, scheme, SignatureAlg.signingOracle]

/-- **Simulation.** Running `reductionMain` against `sig`'s signing oracle under `(pk, sk)` samples
a hash key `s` and runs the batch forger on `(pk, s)` against the batch-signing oracle of `scheme`.
The output is the root recomputed from the forged opening with its root signature, and the digests
in the signing log are the roots of the signed batches, in order. -/
theorem map_runWithSigningOracle_reductionMain (sig : SignatureAlg ProbComp D PK SK S)
    (H : KeyedHashFamily Kh (TreeInput M D) D) (d : ℕ)
    (main : PK × Kh → OracleComp (unifSpec + BatchSpec M S D d) (M × RecordSig S D))
    (pk : PK) (sk : SK) :
    Prod.map id (List.map Sigma.fst) <$>
        sig.runWithSigningOracle pk sk (reductionMain H d main pk) =
      (do
        let s ← H.keygen
        let ((msg, rs), log) ← (scheme sig H d).runWithBatchOracle (pk, s) sk (main (pk, s))
        return ((MerkleTree.recompute (H.hash s) msg rs.2.1 rs.2.2, rs.1),
          log.map fun e => MerkleTree.root (H.hash s) d e.1.1)) := by
  have hkey := QueryImpl.run_simulateQ_passthrough_add_liftM
    (QueryImpl.withLogging ⟨sig.sign pk sk⟩) H.keygen
  simp only [SignatureAlg.runWithSigningOracle_def, reductionMain, SignatureAlg.signingOracle,
    simulateQ_bind, WriterT.run_bind']
  erw [hkey]
  simp only [bind_map_left, map_bind]
  refine bind_congr fun s => ?_
  have h := congrArg (fun z => (fun y : (M × RecordSig S D) × List D =>
      ((MerkleTree.recompute (H.hash s) y.1.1 y.1.2.2.1 y.1.2.2.2, y.1.2.1), y.2)) <$> z)
    (map_run_simulateQ_handler sig H d pk sk s (main (pk, s)))
  simp only [Functor.map_map] at h
  simp only [simulateQ_pure, WriterT.run_pure', map_pure, bind_pure_comp, List.nil_append]
  simpa [Prod.map, List.empty_eq, SignatureAlg.signingOracle] using h

/-! ## The common run -/

/-- The run shared by the experiments: sample a key pair of `sig` and a hash key, then run the batch
forger on the public key of `scheme` against its batch-signing oracle. -/
def forgeryRun (sig : SignatureAlg ProbComp D PK SK S) (H : KeyedHashFamily Kh (TreeInput M D) D)
    (d : ℕ) (main : PK × Kh → OracleComp (unifSpec + BatchSpec M S D d) (M × RecordSig S D)) :
    ProbComp (PK × Kh × ((M × RecordSig S D) × QueryLog (BatchSpec M S D d))) := do
  let (pk, sk) ← sig.keygen
  let s ← H.keygen
  let r ← (scheme sig H d).runWithBatchOracle (pk, s) sk (main (pk, s))
  return (pk, s, r)

/-- Whether the run `a` makes `crCandidate` a collision of the hash under its key. -/
def collides [DecidableEq M] [DecidableEq D] (H : KeyedHashFamily Kh (TreeInput M D) D) (d : ℕ)
    (a : PK × Kh × ((M × RecordSig S D) × QueryLog (BatchSpec M S D d))) : Bool :=
  decide ((crCandidate (H.hash a.2.1) d a.2.2.1.1 a.2.2.1.2 a.2.2.2).1 ≠
      (crCandidate (H.hash a.2.1) d a.2.2.1.1 a.2.2.1.2 a.2.2.2).2 ∧
    H.hash a.2.1 (crCandidate (H.hash a.2.1) d a.2.2.1.1 a.2.2.1.2 a.2.2.2).1 =
      H.hash a.2.1 (crCandidate (H.hash a.2.1) d a.2.2.1.1 a.2.2.1.2 a.2.2.2).2)

/-- The keyed-CR experiment against `crReduction` is the common run followed by the collision
test. -/
theorem evalDist_keyedCRExperiment_crReduction [DecidableEq M] [DecidableEq D]
    (sig : SignatureAlg ProbComp D PK SK S) (H : KeyedHashFamily Kh (TreeInput M D) D) (d : ℕ)
    (adversary : (scheme sig H d).Adversary) :
    𝒟[keyedCRExperiment H (crReduction sig H d adversary)] =
      𝒟[forgeryRun sig H d adversary.main >>= fun a => pure (collides H d a)] := by
  simp only [keyedCRExperiment, crReduction, bind_pure_comp, ne_eq, Bool.decide_and, decide_not,
    map_bind, Functor.map_map, forgeryRun, collides]
  exact OracleComp.evalDist_bind_bind_swap _ _ _

/-- The batch EUF-CMA experiment against `scheme` is the common run followed by verification of
the recomputed root, the freshness test and the well-formedness test. -/
theorem experiment_eq [DecidableEq M] (sig : SignatureAlg ProbComp D PK SK S)
    (H : KeyedHashFamily Kh (TreeInput M D) D) (d : ℕ) (adversary : (scheme sig H d).Adversary) :
    BatchSignatureAlg.experiment adversary = forgeryRun sig H d adversary.main >>= fun a => do
      let v ← sig.verify a.1
        (MerkleTree.recompute (H.hash a.2.1) a.2.2.1.1 a.2.2.1.2.2.1 a.2.2.1.2.2.2) a.2.2.1.2.1
      return ((!BatchSignatureAlg.signedIn a.2.2.2 a.2.2.1.1 && wellFormed d a.2.2.1.2) && v) := by
  simp only [BatchSignatureAlg.experiment, scheme, bind_pure_comp, bind_assoc, bind_map_left,
    forgeryRun, Bool.and_assoc, Functor.map_map]

/-- The EUF-CMA experiment against `sigReduction` is the common run followed by verification of the
recomputed root and the test that it is not the root of a signed batch. -/
theorem sigExperiment_eq [DecidableEq D] (sig : SignatureAlg ProbComp D PK SK S)
    (H : KeyedHashFamily Kh (TreeInput M D) D) (d : ℕ) (adversary : (scheme sig H d).Adversary) :
    SignatureAlg.unforgeableExperiment (sigReduction sig H d adversary) =
      forgeryRun sig H d adversary.main >>= fun a => do
        let v ← sig.verify a.1
          (MerkleTree.recompute (H.hash a.2.1) a.2.2.1.1 a.2.2.1.2.2.1 a.2.2.1.2.2.2) a.2.2.1.2.1
        return (!decide (MerkleTree.recompute (H.hash a.2.1) a.2.2.1.1 a.2.2.1.2.2.1
          a.2.2.1.2.2.2 ∈ a.2.2.2.map fun e => MerkleTree.root (H.hash a.2.1) d e.1.1) && v) := by
  have hexp : SignatureAlg.unforgeableExperiment (sigReduction sig H d adversary) =
      sig.keygen >>= fun ks =>
        (Prod.map id (List.map Sigma.fst) <$>
          sig.runWithSigningOracle ks.1 ks.2 (reductionMain H d adversary.main ks.1)) >>= fun y =>
            do
              let v ← sig.verify ks.1 y.1.1 y.1.2
              return (!decide (y.1.1 ∈ y.2) && v) := by
    simp only [SignatureAlg.unforgeableExperiment, sigReduction, bind_map_left,
      QueryLog.wasQueried_eq_decide_mem_map_fst]
    congr!
  rw [hexp]
  simp only [map_runWithSigningOracle_reductionMain, forgeryRun, bind_assoc, pure_bind]

/-- **The bad event.** If the forged message is in no signed batch, the opening is well formed, and
the recomputed root is the root of a signed batch, then `crCandidate` is a collision. -/
theorem collides_of_mem [DecidableEq M] [DecidableEq D] (H : KeyedHashFamily Kh (TreeInput M D) D)
    (d : ℕ) (pk : PK) (s : Kh) (msg : M) (rs : RecordSig S D) (log : QueryLog (BatchSpec M S D d))
    (hfresh : ∀ e ∈ log, msg ∉ e.1.1) (hwf : wellFormed d rs = true)
    (hmem : MerkleTree.recompute (H.hash s) msg rs.2.1 rs.2.2 ∈
      log.map fun e => MerkleTree.root (H.hash s) d e.1.1) :
    collides H d (pk, s, (msg, rs), log) = true := by
  obtain ⟨σ, i, path⟩ := rs
  simp only [wellFormed, decide_eq_true_eq] at hwf
  obtain ⟨e₀, he₀, hroot₀⟩ := List.mem_map.1 hmem
  dsimp only at hroot₀
  unfold collides crCandidate
  dsimp only
  rcases he : log.find? (fun e => decide (MerkleTree.root (H.hash s) d e.1.1 =
      MerkleTree.recompute (H.hash s) msg i path)) with _ | e
  · rw [List.find?_eq_none] at he
    exact absurd (decide_eq_true hroot₀) (he e₀ he₀)
  · have hp := List.find?_some he
    have hmemb := List.mem_of_find?_eq_some he
    simp only [decide_eq_true_eq] at hp
    rw [he, decide_eq_true_eq]
    exact MerkleTree.extractCollision_isCollision (H.hash s) d e.1.1 msg i path hwf.1 hwf.2
      hp.symm (hfresh e hmemb)

/-! ## Security -/

/-- **Merkle batch signatures are BEUF-CMA.** The batch EUF-CMA advantage of any adversary against
the depth-`d` Merkle batch scheme is at most the EUF-CMA advantage of `sigReduction` against the
root signature scheme plus the keyed-collision-resistance advantage of `crReduction` against the
tree hash. -/
theorem advantage_le [DecidableEq M] [DecidableEq D] (sig : SignatureAlg ProbComp D PK SK S)
    (H : KeyedHashFamily Kh (TreeInput M D) D) (d : ℕ) (adversary : (scheme sig H d).Adversary) :
    BatchSignatureAlg.advantage adversary ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp (sigReduction sig H d adversary) +
        keyedCRAdvantage H (crReduction sig H d adversary) := by
  rw [BatchSignatureAlg.advantage, SignatureAlg.unforgeableAdvantage,
    ProbCompRuntime.probComp_evalDist, experiment_eq, sigExperiment_eq, keyedCRAdvantage,
    evalDist_keyedCRExperiment_crReduction]
  refine OracleComp.evalDist_bind_and_le_add_of_not_bad _ _ (collides H d) _ _
    fun ⟨pk, s, ⟨msg, rs⟩, log⟩ _ hc hw => ?_
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
  obtain ⟨hfresh, hwf⟩ := hw
  rw [BatchSignatureAlg.signedIn_eq_false_iff] at hfresh
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  intro hmem
  have := collides_of_mem H d pk s msg rs log hfresh hwf hmem
  simp_all

/-! ## Query count of the signature reduction

Paper 2, Theorem `thm:beuf`: `B_sig` "answers each batch query by building the tree, making one
signing query on its root and computing the paths". As for `Composite.queryCount_main₁` and
`Composite.queryCount_main₂`, the number of signing queries of a run is the length of the signing
log of `SignatureAlg.runWithSigningOracle`, and the number of batch queries of a run is the length
of the batch log of `BatchSignatureAlg.runWithBatchOracle`. By the simulation lemma
`map_runWithSigningOracle_reductionMain`, `B_sig`'s signing log is the batch log mapped entry by
entry to the batch roots, so the two counts are equal on each simulated run. -/

/-- **Paper 2, Theorem `thm:beuf`, query count of `B_sig`: exactly one signing query per batch
query.** For every key pair `(pk, sk)` of the root scheme and every batch forger `main`, the number
of signing queries that `B_sig` (`reductionMain`, the program of `sigReduction`) makes against
`sig`'s signing oracle has the distribution of the number of batch queries that the forger makes
against the batch-signing oracle of `scheme sig H d` under `((pk, s), sk)`, for a hash key `s` drawn
by `H.keygen` (on each run they are equal, since `B_sig`'s signing log is the forger's batch log
mapped to the batch roots). -/
theorem queryCount_reductionMain (sig : SignatureAlg ProbComp D PK SK S)
    (H : KeyedHashFamily Kh (TreeInput M D) D) (d : ℕ)
    (main : PK × Kh → OracleComp (unifSpec + BatchSpec M S D d) (M × RecordSig S D))
    (pk : PK) (sk : SK) :
    (fun z => z.2.length) <$> sig.runWithSigningOracle pk sk (reductionMain H d main pk) =
      (do
        let s ← H.keygen
        let r ← (scheme sig H d).runWithBatchOracle (pk, s) sk (main (pk, s))
        return r.2.length) := by
  have h := congrArg (fun z => (fun y : (D × S) × List D => y.2.length) <$> z)
    (map_runWithSigningOracle_reductionMain sig H d main pk sk)
  simp only [Functor.map_map, Prod.map_snd, List.length_map] at h
  rw [h]
  simp

/-- **Paper 2, Theorem `thm:beuf`, query count of `B_sig` as a bound.** If, for every hash key `s`
in the support of `H.keygen`, every run of the adversary against the batch-signing oracle of
`scheme sig H d` under `((pk, s), sk)` makes at most `q` batch queries, then every run of
`B_sig = sigReduction sig H d adversary` against `sig`'s signing oracle under `(pk, sk)` makes at
most `q` signing queries. -/
theorem queryCount_sigReduction_le (sig : SignatureAlg ProbComp D PK SK S)
    (H : KeyedHashFamily Kh (TreeInput M D) D) (d : ℕ) (adversary : (scheme sig H d).Adversary)
    (pk : PK) (sk : SK) (q : ℕ)
    (hq : ∀ s ∈ support H.keygen,
      ∀ r ∈ support ((scheme sig H d).runWithBatchOracle (pk, s) sk (adversary.main (pk, s))),
        r.2.length ≤ q) :
    ∀ z ∈ support (sig.runWithSigningOracle pk sk ((sigReduction sig H d adversary).main pk)),
      z.2.length ≤ q := by
  intro z hz
  have hmem : z.2.length ∈ support ((fun z => z.2.length) <$>
      sig.runWithSigningOracle pk sk (reductionMain H d adversary.main pk)) := by
    rw [support_map]
    exact ⟨z, hz, rfl⟩
  rw [queryCount_reductionMain] at hmem
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
  obtain ⟨s, hs, r, hr, he⟩ := hmem
  rw [he]
  exact hq s hs r hr

end MerkleBatch

end LeanRecords
