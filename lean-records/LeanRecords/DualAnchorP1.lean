/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import LeanRecords.DualAnchor
import LeanRecords.Composite

/-!
# Paper 1, Proposition `prop:dual`: dual-anchored records (LC-D1), as constructed in the paper

This file mechanises the LC-D1 construction of paper 1 (`paper/main.tex`, subsection "Dual
anchoring of batch roots") and its Proposition `prop:dual`, following the paper's construction
rather than the simplified one of `LeanRecords.DualAnchor`:

* a batch `m₀, …, m_{n-1}` with `n ≤ 2 ^ d` is committed in a padded Merkle tree of fixed depth
  `d`, with domain-separated leaf, padding and interior hashes; **leaf `i` hashes `(i, m_i)`**
  (`TreeInput.leaf (i, m_i)`) and unused leaves hold the distinct padding inputs `pad i`;
* the root `ρ` is not signed directly: both root schemes sign
  **`M_ρ = encRoot (label, bid, ρ)`**, an encoding of the suite label LC-D1, a batch identifier
  and the root (`Params.rootMsg`);
* the root is signed by the primary scheme (the LC-H1 composite, kept abstract here as any
  stateless `SignatureAlg`) and by an anchor scheme `Sig_A`; a record carries the batch
  identifier, its index, its authentication path and the two root signatures, and is accepted iff
  the path has length `d`, the index is below `2 ^ d`, and the recomputed root's `M_ρ` verifies
  under **both** schemes;
* the adversary obtains dual-anchored signatures on batches of its choice and wins with an
  accepted record `(i*, m*)` that **appears in no signed batch** (record-level freshness).

## Modelling decisions (see the report and the module docstrings)

* **Tree hash: unkeyed, Rogaway style.** Paper 1 (Preliminaries, "Security notions") states that
  for an unkeyed hash it exhibits an explicit collision finder `𝒞` and bounds by
  `Adv^cr_H(𝒞) = Pr[𝒞 outputs m ≠ m' with H(m) = H(m')]`. That is VCVio's unkeyed
  `CollisionResistance.crAdvantage`, which is used here (not the keyed `keyedCRAdvantage` of
  `LeanRecords.MerkleBatch`). The tree hash `treeHash : X → D` acts on byte strings `X`; the
  domain-separated encoding of tree inputs is a separate map `encTree : TreeInput (ℕ × M) D → X`.
* **Domain separation.** The security theorem needs only that `encTree` is injective on inputs of
  the same role (`RoleInjective`: leaf-level inputs `leaf`/`pad` among themselves, interior
  inputs among themselves). The collision extracted from a forgery never pairs a leaf-level input
  with an interior input (`extractCollision_sameRole`), because both hash chains have length
  exactly `d`. So with a fixed, checked depth, leaf/interior separation is not used; the
  separation that *is* needed is between message leaves and padding leaves
  (`recompute_padding_confusion` shows a forgery when it fails). A fully injective encoding, i.e.
  the paper's domain-separated encoding, is a special case (`roleInjective_of_injective`).
* **Batch identifiers are chosen by the adversary**, per query, with no uniqueness requirement.
  The paper only says "a batch identifier". An adversary-chosen identifier is the
  stronger-for-the-adversary reading: a signer that assigns identifiers itself (for example a
  counter) is the special case of an adversary that picks those identifiers. Reuse of an
  identifier is allowed in the game and does not affect the bound.
* **Freshness is record-level and identifier-aware.** The main game (`advantage`) counts
  `(bid*, i*, m*)` as fresh when no batch signed under identifier `bid*` holds `m*` at position
  `i*`. This makes more outputs winning than the paper's literal reading (no signed batch, under
  any identifier, holds `m*` at position `i*`; `advantageRecord`), which in turn makes more outputs
  winning than message-level freshness (`advantageMessage`). The bound is proved for the
  strongest game and transferred (`advantageMessage_le_advantageRecord`,
  `advantageRecord_le_advantage`).

## Main statements

* `LeanRecords.DualAnchorP1.prop_dual`: **Proposition `prop:dual`.**
  `advantage A ≤ min (Adv_euf(sigP, primaryReduction A)) (Adv_euf(sigA, anchorReduction A))
    + crAdvantage treeHash (collisionFinder A)`, for an injective `encRoot` and a domain-separated
  (`RoleInjective`) `encTree`.
* `LeanRecords.DualAnchorP1.prop_dual_injective`: the same with `encTree` injective.
* `LeanRecords.DualAnchorP1.prop_dual_record`: the same bound for the paper's literal
  (identifier-agnostic) record-level game.
* `LeanRecords.DualAnchorP1.advantage_le`: the single-root-scheme bound behind it.
* `LeanRecords.DualAnchorP1.perfectlyComplete_dual`: perfect correctness of LC-D1 if both root
  schemes are perfectly complete.
* `LeanRecords.DualAnchorP1.advantage_noQueryAdversary`: the game is winnable against a root
  scheme that accepts everything (the win condition is not vacuous).
* `LeanRecords.DualAnchorP1.extractCollision_sameRole`,
  `LeanRecords.DualAnchorP1.recompute_padding_confusion`: what domain separation the proof uses
  (same-role injectivity), and a forgery when message leaves and padding leaves are confused.
* `LeanRecords.DualAnchorP1.reuse_identifier`: reusing a batch identifier is allowed and harmless
  for unforgeability, but then `(bid, i)` no longer names a unique record.
* `LeanRecords.DualAnchorP1.prop_dual_second`, `prop_dual_second_lcH1`: the second sentence of
  `prop:dual` (Theorem `thm:composite` applied to `primaryReduction`), with
  `prop_dual_composite`, `prop_dual_record_composite`, `prop_dual_lcH1` chaining both sentences and
  `canonicalCtx_hypotheses` showing the LC-H1 instance (a fixed application context) meets the
  hypotheses.

## Scope

Classical adversaries; stateless root schemes in `ProbComp` (so a stateful LMS anchor cannot be
expressed). The main theorems take the primary scheme abstract; the section "The second sentence
of `prop:dual`" at the end composes them with Theorem `thm:composite` for the LC-H1 composite
(`prop_dual_second`, `prop_dual_second_lcH1`, `prop_dual_lcH1`). No theorem states the
reductions' query counts or running times; by inspection `𝓑_P` and `𝓑_A` make one signing query per
batch query and `𝒞` makes none.
-/

open OracleSpec OracleComp ENNReal CollisionResistance

namespace LeanRecords

namespace DualAnchorP1

/-! ## Parameters and the tree -/

/-- The public parameters of LC-D1: the tree depth `d`, the tree hash `H_tree` on byte strings
`X`, the domain-separated encoding of tree inputs into byte strings, the suite label (`LC-D1`) and
the encoding `M_ρ` of a label, a batch identifier and a root into the message space `Y` of the root
signature schemes. Leaves carry their index: the tree inputs are `TreeInput (ℕ × M) D`, and leaf
`i` of a batch is `leaf (i, m_i)`. -/
structure Params (M D X L Bid Y : Type) where
  /-- The fixed tree depth `d`; a batch holds at most `2 ^ d` records. -/
  depth : ℕ
  /-- The tree hash `H_tree`, an unkeyed hash on byte strings. -/
  treeHash : X → D
  /-- The domain-separated encoding of leaf, padding and interior inputs. -/
  encTree : TreeInput (ℕ × M) D → X
  /-- The suite label (`LC-D1`). -/
  label : L
  /-- The encoding `M_ρ` of `(label, batch identifier, root)`. -/
  encRoot : L × Bid × D → Y

namespace Params

variable {M D X L Bid Y : Type} (P : Params M D X L Bid Y)

/-- The tree hash on tagged inputs: `H_tree` applied to the domain-separated encoding. -/
def hashTagged (x : TreeInput (ℕ × M) D) : D := P.treeHash (P.encTree x)

/-- The batch with every record paired with its index: leaf `i` hashes `(i, m_i)`. -/
def indexed (B : List M) : List (ℕ × M) := B.mapIdx fun i m => (i, m)

/-- The root `ρ` of the padded depth-`d` tree over a batch. -/
def rootOf (B : List M) : D := MerkleTree.root P.hashTagged P.depth (indexed B)

/-- The signed message `M_ρ = encRoot (LC-D1, bid, ρ)`. -/
def rootMsg (b : Bid) (ρ : D) : Y := P.encRoot (P.label, b, ρ)

end Params

@[simp]
lemma length_indexed {M : Type} (B : List M) : (Params.indexed B).length = B.length := by
  simp [Params.indexed]

@[simp]
lemma getElem_indexed {M : Type} (B : List M) (i : ℕ) (hi : i < (Params.indexed B).length) :
    (Params.indexed B)[i] = (i, B[i]'(by simpa using hi)) := by
  simp [Params.indexed]

/-! ## Domain separation -/

/-- Whether a tree input is an interior-node input (as opposed to a leaf-level input, `leaf` or
`pad`). -/
def isNode {α D : Type} : TreeInput α D → Bool
  | .node _ _ => true
  | _ => false

/-- **Domain separation, as the proof uses it.** The encoding is injective on inputs of the same
role: two leaf-level inputs (`leaf (i, m)` or `pad i`) with the same encoding are equal, and two
interior inputs with the same encoding are equal. In particular a message leaf and a padding leaf
never share an encoding. Nothing is required of a leaf-level input and an interior input. -/
def RoleInjective {M D X : Type} (enc : TreeInput (ℕ × M) D → X) : Prop :=
  ∀ x x', isNode x = isNode x' → enc x = enc x' → x = x'

/-- A fully injective (domain-separated, unambiguous) encoding is role-injective. -/
theorem roleInjective_of_injective {M D X : Type} {enc : TreeInput (ℕ × M) D → X}
    (h : Function.Injective enc) : RoleInjective enc :=
  fun _ _ _ he => h he

/-- **The extracted collision never mixes roles.** The pair returned by
`MerkleTree.extractCollision` is either two interior inputs or two leaf-level inputs, because the
honest chain and the forged chain have the same length and are compared level by level. -/
theorem extractCollision_sameRole {α D : Type} [DecidableEq D] (h : TreeInput α D → D)
    (B : List α) (m : α) (i : ℕ) (path : List D) :
    isNode (MerkleTree.extractCollision h B m i path).1 =
      isNode (MerkleTree.extractCollision h B m i path).2 := by
  unfold MerkleTree.extractCollision
  split
  · rfl
  · unfold MerkleTree.leafInput
    split <;> rfl

/-- A record `(i, m)` that is not at position `i` of `B` has a leaf input different from the
leaf-level input at position `i` of the indexed tree over `B`. -/
theorem leafInput_indexed_ne {M D : Type} (B : List M) (i : ℕ) (m : M) (h : B[i]? ≠ some m) :
    (MerkleTree.leafInput (Params.indexed B) i : TreeInput (ℕ × M) D) ≠ .leaf (i, m) := by
  unfold MerkleTree.leafInput
  split
  · rename_i hi
    intro hc
    simp only [TreeInput.leaf.injEq, getElem_indexed, Prod.mk.injEq, true_and] at hc
    apply h
    rw [List.getElem?_eq_getElem (by simpa using hi), hc]
  · intro hc
    simp at hc

/-! ## The construction -/

/-- A record's signature: the batch identifier, the index, the authentication path (leaf level
first) and the root signature (for LC-D1 a pair: primary and anchor). -/
structure RecordSig (Bid D S : Type) where
  /-- The batch identifier, needed to rebuild `M_ρ`. -/
  bid : Bid
  /-- The index `i` of the record in its batch. -/
  index : ℕ
  /-- The authentication path, leaf level first. -/
  path : List D
  /-- The root signature(s). -/
  rootSig : S

/-- A batch query: a batch identifier and a batch of at most `2 ^ d` records. -/
abbrev Query (M Bid : Type) (d : ℕ) : Type := Bid × Batch M (2 ^ d)

/-- The batch-signing oracle interface. -/
abbrev BatchSpec (M Bid D S : Type) (d : ℕ) := Query M Bid d →ₒ List (RecordSig Bid D S)

namespace Params

variable {M D X L Bid Y S : Type} (P : Params M D X L Bid Y)

/-- The record signatures of batch `B` under identifier `b`, with root signature `σ`. -/
def records (b : Bid) (B : List M) (σ : S) : List (RecordSig Bid D S) :=
  (List.range B.length).map fun i => ⟨b, i, MerkleTree.authPath P.hashTagged P.depth (indexed B) i, σ⟩

/-- The parse check on a record signature: a path of length `d` and an index below `2 ^ d`. -/
def wellFormed (r : RecordSig Bid D S) : Bool :=
  decide (r.path.length = P.depth ∧ r.index < 2 ^ P.depth)

/-- The root recomputed from record `(r.index, m)`: start from the leaf `h (leaf (i, m))` and fold
in the path, the bits of `i` choosing the side at each level. -/
def recomputeRoot (m : M) (r : RecordSig Bid D S) : D :=
  MerkleTree.recompute P.hashTagged (r.index, m) r.index r.path

@[simp]
lemma length_records (b : Bid) (B : List M) (σ : S) : (P.records b B σ).length = B.length := by
  simp [records]

end Params

variable {M D X L Bid Y PK SK S : Type}

section scheme

variable (sig : SignatureAlg ProbComp Y PK SK S) (P : Params M D X L Bid Y)

/-- Signing a batch: sign `M_ρ = encRoot (LC-D1, b, root B)` once with the root scheme and give
record `i` the signature `(b, i, path_i, σ)`. -/
def signBatch (pk : PK) (sk : SK) (q : Query M Bid P.depth) :
    ProbComp (List (RecordSig Bid D S)) := do
  let σ ← sig.sign pk sk (P.rootMsg q.1 (P.rootOf q.2.1))
  return P.records q.1 q.2.1 σ

/-- Verifying a record `m` with record signature `r`: the parse check, and verification of the
root signature on `M_ρ` for the recomputed root. -/
def verify (pk : PK) (m : M) (r : RecordSig Bid D S) : ProbComp Bool := do
  let v ← sig.verify pk (P.rootMsg r.bid (P.recomputeRoot m r)) r.rootSig
  return (P.wellFormed r && v)

/-- The logged batch-signing oracle. -/
@[reducible] def batchOracle (pk : PK) (sk : SK) :
    QueryImpl (BatchSpec M Bid D S P.depth)
      (WriterT (QueryLog (BatchSpec M Bid D S P.depth)) ProbComp) :=
  QueryImpl.withLogging ⟨signBatch sig P pk sk⟩

/-- Run a program with uniform coins passed through and the logged batch-signing oracle. -/
def runWithBatchOracle (pk : PK) (sk : SK) {α : Type}
    (oa : OracleComp (unifSpec + BatchSpec M Bid D S P.depth) α) :
    ProbComp (α × QueryLog (BatchSpec M Bid D S P.depth)) :=
  (simulateQ (unifSpec.passthrough + batchOracle sig P pk sk) oa).run

end scheme

/-! ## The game -/

/-- An adversary: given the public key, with uniform coins and the batch-signing oracle (which it
queries with identifiers and batches of its choice, adaptively), it outputs a record `m` with a
record signature. -/
structure Adversary (_sig : SignatureAlg ProbComp Y PK SK S) (P : Params M D X L Bid Y) where
  /-- The adversary's program. -/
  main (pk : PK) : OracleComp (unifSpec + BatchSpec M Bid D S P.depth) (M × RecordSig Bid D S)

/-- The game with a freshness test `signed`: sample keys, run the adversary against the logged
batch-signing oracle, and accept when its record verifies and `signed` says it was not signed. -/
def experimentWith {sig : SignatureAlg ProbComp Y PK SK S} {P : Params M D X L Bid Y}
    (signed : QueryLog (BatchSpec M Bid D S P.depth) → M → RecordSig Bid D S → Bool)
    (A : Adversary sig P) : ProbComp Bool := do
  let ks ← sig.keygen
  let out ← runWithBatchOracle sig P ks.1 ks.2 (A.main ks.1)
  let v ← verify sig P ks.1 out.1.1 out.1.2
  return (!signed out.2 out.1.1 out.1.2 && v)

/-- Whether record `m` at position `i` was signed in some batch under identifier `b`. -/
def recordSignedIn [DecidableEq M] [DecidableEq Bid] {d : ℕ}
    (log : QueryLog (BatchSpec M Bid D S d)) (b : Bid) (i : ℕ) (m : M) : Bool :=
  log.any fun e => decide (e.1.1 = b ∧ e.1.2.1[i]? = some m)

/-- Whether record `m` at position `i` was signed in some batch, under any identifier (the
paper's literal reading of "`(i*, m*)` appears in a signed batch"). -/
def recordSignedInAnyBid [DecidableEq M] {d : ℕ} (log : QueryLog (BatchSpec M Bid D S d))
    (i : ℕ) (m : M) : Bool :=
  log.any fun e => decide (e.1.2.1[i]? = some m)

/-- Whether record `m` occurs in some signed batch, at any position (message-level freshness, as
in `LeanRecords.BatchSignatureAlg`). -/
def messageSignedIn [DecidableEq M] {d : ℕ} (log : QueryLog (BatchSpec M Bid D S d)) (m : M) :
    Bool :=
  log.any fun e => decide (m ∈ e.1.2.1)

/-- **The game of `prop:dual`** (identifier-aware record-level freshness): the adversary wins
with an accepted `(m*, r*)` such that no batch signed under identifier `r*.bid` holds `m*` at
position `r*.index`. -/
def experiment [DecidableEq M] [DecidableEq Bid] {sig : SignatureAlg ProbComp Y PK SK S}
    {P : Params M D X L Bid Y} (A : Adversary sig P) : ProbComp Bool :=
  experimentWith (fun log m r => recordSignedIn log r.bid r.index m) A

/-- The advantage in the game of `prop:dual`. -/
noncomputable def advantage [DecidableEq M] [DecidableEq Bid]
    {sig : SignatureAlg ProbComp Y PK SK S} {P : Params M D X L Bid Y} (A : Adversary sig P) :
    ℝ≥0∞ :=
  𝒟[experiment A] {true}

/-- The advantage in the paper's literal record-level game: no signed batch, under any
identifier, holds `m*` at position `i*`. -/
noncomputable def advantageRecord [DecidableEq M] {sig : SignatureAlg ProbComp Y PK SK S}
    {P : Params M D X L Bid Y} (A : Adversary sig P) : ℝ≥0∞ :=
  𝒟[experimentWith (fun log m r => recordSignedInAnyBid log r.index m) A] {true}

/-- The advantage in the message-level game: `m*` occurs in no signed batch. -/
noncomputable def advantageMessage [DecidableEq M] {sig : SignatureAlg ProbComp Y PK SK S}
    {P : Params M D X L Bid Y} (A : Adversary sig P) : ℝ≥0∞ :=
  𝒟[experimentWith (fun log m _ => messageSignedIn log m) A] {true}

/-- A weaker freshness test (fewer outputs count as fresh) gives a smaller advantage. -/
theorem experimentWith_mono {sig : SignatureAlg ProbComp Y PK SK S} {P : Params M D X L Bid Y}
    (signed₁ signed₂ : QueryLog (BatchSpec M Bid D S P.depth) → M → RecordSig Bid D S → Bool)
    (h : ∀ log m r, signed₂ log m r = true → signed₁ log m r = true) (A : Adversary sig P) :
    𝒟[experimentWith signed₁ A] {true} ≤ 𝒟[experimentWith signed₂ A] {true} := by
  unfold experimentWith
  refine evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true) fun ks _ => ?_
  refine evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true) fun out _ => ?_
  refine evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true) fun v _ => ?_
  cases h₂ : signed₂ out.2 out.1.1 out.1.2
  · cases signed₁ out.2 out.1.1 out.1.2 <;> cases v <;> simp
  · simp [h _ _ _ h₂]

/-- The paper's literal record-level game is implied by the identifier-aware one. -/
theorem advantageRecord_le_advantage [DecidableEq M] [DecidableEq Bid]
    {sig : SignatureAlg ProbComp Y PK SK S} {P : Params M D X L Bid Y} (A : Adversary sig P) :
    advantageRecord A ≤ advantage A := by
  refine experimentWith_mono _ _ (fun log m r h => ?_) A
  simp only [recordSignedIn, recordSignedInAnyBid, List.any_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨e, he, -, hm⟩ := h
  exact ⟨e, he, hm⟩

/-- The message-level game is implied by the record-level game. -/
theorem advantageMessage_le_advantageRecord [DecidableEq M]
    {sig : SignatureAlg ProbComp Y PK SK S} {P : Params M D X L Bid Y} (A : Adversary sig P) :
    advantageMessage A ≤ advantageRecord A := by
  refine experimentWith_mono _ _ (fun log m r h => ?_) A
  simp only [recordSignedInAnyBid, messageSignedIn, List.any_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨e, he, hm⟩ := h
  exact ⟨e, he, List.mem_of_getElem? hm⟩

/-! ## Correctness -/

/-- **Perfect correctness of the record scheme.** For every key pair in the support of key
generation, every identifier `b` and batch `B`, every possible output of `signBatch` has one record
signature per record, in batch order; the `j`-th carries identifier `b` and index `j`, and every
possible result of verifying `B[j]` against it is `true`. -/
def PerfectlyComplete (sig : SignatureAlg ProbComp Y PK SK S) (P : Params M D X L Bid Y) : Prop :=
  ∀ pk sk, (pk, sk) ∈ support sig.keygen → ∀ q : Query M Bid P.depth,
    ∀ sigs ∈ support (signBatch sig P pk sk q),
      ∃ hlen : sigs.length = q.2.1.length, ∀ (j : ℕ) (hj : j < q.2.1.length),
        (sigs[j]'(hlen ▸ hj)).bid = q.1 ∧ (sigs[j]'(hlen ▸ hj)).index = j ∧
          ∀ v ∈ support (verify sig P pk q.2.1[j] (sigs[j]'(hlen ▸ hj))), v = true

/-- Verifying record `B[j]` against the `j`-th honest record signature is verifying the root
signature on `M_ρ` for the root of `B`, for any root signature `σ`. -/
theorem verify_records (sig : SignatureAlg ProbComp Y PK SK S) (P : Params M D X L Bid Y)
    (pk : PK) (b : Bid) (B : Batch M (2 ^ P.depth)) (σ : S) (j : ℕ) (hj : j < B.1.length) :
    verify sig P pk B.1[j] ((P.records b B.1 σ)[j]'(by simpa using hj)) =
      sig.verify pk (P.rootMsg b (P.rootOf B.1)) σ := by
  have hj' : j < 2 ^ P.depth := lt_of_lt_of_le hj B.2
  have hji : j < (Params.indexed B.1).length := by simpa using hj
  have hroot := MerkleTree.recompute_authPath P.hashTagged P.depth (Params.indexed B.1) j hji
    (by simpa using B.2)
  rw [getElem_indexed] at hroot
  simp [verify, Params.records, Params.wellFormed, Params.recomputeRoot, Params.rootOf, hj',
    hroot]

/-- **Correctness.** If the root scheme is perfectly complete (VCVio's notion), so is the record
scheme. -/
theorem perfectlyComplete_scheme (sig : SignatureAlg ProbComp Y PK SK S)
    (P : Params M D X L Bid Y) (hsig : sig.PerfectlyComplete ProbCompRuntime.probComp) :
    PerfectlyComplete sig P := by
  rw [perfectlyComplete_iff_forall_mem_support] at hsig
  intro pk sk hk q sigs hs
  simp only [signBatch, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hs
  obtain ⟨σ, hσ, rfl⟩ := hs
  refine ⟨Params.length_records _ _ _ _, fun j hj => ⟨by simp [Params.records],
    by simp [Params.records], fun v hv => ?_⟩⟩
  rw [verify_records sig P pk q.1 q.2 σ j hj] at hv
  exact hsig _ _ hk _ _ hσ v hv

/-- **Reusing a batch identifier.** The game lets the adversary reuse identifiers, and the bounds
below need no uniqueness, so reuse does not affect unforgeability. It does affect what an
identifier names: with a perfectly complete scheme, two batches `B` and `B'` signed under the same
identifier `b` give accepted record signatures with the same identifier `b` and index `j` for
their own, possibly different, records `B[j]` and `B'[j]`. So `(bid, i)` locates a unique record
only if the signer never reuses an identifier; unforgeability does not need that. -/
theorem reuse_identifier {sig : SignatureAlg ProbComp Y PK SK S} {P : Params M D X L Bid Y}
    (hc : PerfectlyComplete sig P) {pk : PK} {sk : SK} (hk : (pk, sk) ∈ support sig.keygen)
    (b : Bid) (B B' : Batch M (2 ^ P.depth)) {sigs sigs' : List (RecordSig Bid D S)}
    (hs : sigs ∈ support (signBatch sig P pk sk (b, B)))
    (hs' : sigs' ∈ support (signBatch sig P pk sk (b, B'))) (j : ℕ) (hj : j < B.1.length)
    (hj' : j < B'.1.length) :
    ∃ r ∈ sigs, ∃ r' ∈ sigs', r.bid = b ∧ r'.bid = b ∧ r.index = j ∧ r'.index = j ∧
      (∀ v ∈ support (verify sig P pk B.1[j] r), v = true) ∧
      (∀ v ∈ support (verify sig P pk B'.1[j] r'), v = true) := by
  obtain ⟨hlen, h⟩ := hc pk sk hk (b, B) sigs hs
  obtain ⟨hlen', h'⟩ := hc pk sk hk (b, B') sigs' hs'
  obtain ⟨hb, hi, hv⟩ := h j hj
  obtain ⟨hb', hi', hv'⟩ := h' j hj'
  exact ⟨_, List.getElem_mem _, _, List.getElem_mem _, hb, hb', hi, hi', hv, hv'⟩

/-! ## The signature reduction -/

section reductions

variable (P : Params M D X L Bid Y)

/-- How the signature forger answers a batch query `(b, B)`: one signing query on
`M_ρ = encRoot (LC-D1, b, root B)`, then the record signatures. -/
def routing : QueryImpl (BatchSpec M Bid D S P.depth) (OracleComp (Y →ₒ S)) :=
  ⟨fun q => P.records q.1 q.2.1 <$>
    (liftM ((Y →ₒ S).query (P.rootMsg q.1 (P.rootOf q.2.1))) : OracleComp (Y →ₒ S) S)⟩

/-- The handler of the signature forger: coins pass through, batch queries go through
`routing`. -/
def handler : QueryImpl (unifSpec + BatchSpec M Bid D S P.depth)
    (OracleComp (unifSpec + (Y →ₒ S))) :=
  (QueryImpl.id' unifSpec).addLift (routing P)

/-- The program of the signature forger: run the adversary through `handler` and output
`M_ρ*` for the recomputed root `ρ*` of its record, with the record's root signature. -/
def reductionMain
    (main : PK → OracleComp (unifSpec + BatchSpec M Bid D S P.depth) (M × RecordSig Bid D S))
    (pk : PK) : OracleComp (unifSpec + (Y →ₒ S)) (Y × S) :=
  (fun z => (P.rootMsg z.2.bid (P.recomputeRoot z.1 z.2), z.2.rootSig)) <$>
    simulateQ (handler P) (main pk)

/-- **The EUF-CMA forger against the root scheme** built from a record forger. -/
def sigReduction (sig : SignatureAlg ProbComp Y PK SK S) (A : Adversary sig P) :
    sig.UnforgeableAdversary where
  main := reductionMain P A.main

/-! ## The collision reduction -/

/-- The candidate collision of `H_tree` from a run: find the first signed batch with the forged
record's identifier and recomputed root, extract a collision of the tagged tree hash from the
forged opening against it, and encode both inputs. If there is none, return a trivial pair. -/
def crCandidate [DecidableEq Bid] [DecidableEq D] (m : M) (r : RecordSig Bid D S)
    (log : QueryLog (BatchSpec M Bid D S P.depth)) : X × X :=
  match log.find? (fun e => decide (e.1.1 = r.bid ∧ P.rootOf e.1.2.1 = P.recomputeRoot m r)) with
  | some e =>
    Prod.map P.encTree P.encTree
      (MerkleTree.extractCollision P.hashTagged (Params.indexed e.1.2.1) (r.index, m) r.index r.path)
  | none => (P.encTree (.pad 0), P.encTree (.pad 0))

/-- **The collision finder `𝒞` against `H_tree`** built from a record forger: it generates the
root-scheme keys itself, runs the forger against the honest batch-signing oracle and returns
`crCandidate`. -/
def crReduction [DecidableEq Bid] [DecidableEq D] (sig : SignatureAlg ProbComp Y PK SK S)
    (A : Adversary sig P) : CRAdversary X :=
  show ProbComp (X × X) from do
    let ks ← sig.keygen
    let out ← runWithBatchOracle sig P ks.1 ks.2 (A.main ks.1)
    return crCandidate P out.1.1 out.1.2 out.2

end reductions

/-! ## Simulation -/

section simulation

variable (sig : SignatureAlg ProbComp Y PK SK S) (P : Params M D X L Bid Y)

/-- The signed message of a batch-log entry. -/
def entryMsg (e : (_ : Query M Bid P.depth) × List (RecordSig Bid D S)) : Y :=
  P.rootMsg e.1.1 (P.rootOf e.1.2.1)

/-- Running a record forger through `handler` against the root scheme's logged signing oracle is
running it against the batch-signing oracle: outputs agree, and the signed messages are the
`M_ρ` of the signed batches. -/
theorem map_run_simulateQ_handler (pk : PK) (sk : SK) {α : Type}
    (oa : OracleComp (unifSpec + BatchSpec M Bid D S P.depth) α) :
    Prod.map id (List.map Sigma.fst) <$>
        (simulateQ (unifSpec.passthrough + sig.signingOracle pk sk)
          (simulateQ (handler P) oa)).run =
      Prod.map id (List.map (entryMsg P)) <$> runWithBatchOracle sig P pk sk oa := by
  rw [← QueryImpl.simulateQ_compose, handler, QueryImpl.passthrough_add_compose_addLift,
    runWithBatchOracle]
  refine map_run_simulateQ_passthrough_eq _ _ _ _ (fun q => ?_) oa
  simp [routing, signBatch, entryMsg, SignatureAlg.signingOracle]

/-- **Simulation.** The signature forger's run against the root scheme's signing oracle is the
record forger's run against the batch-signing oracle; its output is `(M_ρ*, σ*)` and its signing
log is the list of `M_ρ` of the signed batches, in order. -/
theorem map_runWithSigningOracle_reductionMain
    (main : PK → OracleComp (unifSpec + BatchSpec M Bid D S P.depth) (M × RecordSig Bid D S))
    (pk : PK) (sk : SK) :
    Prod.map id (List.map Sigma.fst) <$>
        sig.runWithSigningOracle pk sk (reductionMain P main pk) =
      (fun z => ((P.rootMsg z.1.2.bid (P.recomputeRoot z.1.1 z.1.2), z.1.2.rootSig),
        z.2.map (entryMsg P))) <$> runWithBatchOracle sig P pk sk (main pk) := by
  rw [SignatureAlg.runWithSigningOracle_def, reductionMain, simulateQ_map, WriterT.run_map',
    Functor.map_map]
  have h := congrArg (fun z => Prod.map (fun z : M × RecordSig Bid D S =>
      (P.rootMsg z.2.bid (P.recomputeRoot z.1 z.2), z.2.rootSig)) id <$> z)
    (map_run_simulateQ_handler sig P pk sk (main pk))
  simp only [Functor.map_map] at h
  exact h

/-! ## The common run -/

/-- The run shared by the three experiments: sample root-scheme keys and run the forger against
the batch-signing oracle. -/
def forgeryRun
    (main : PK → OracleComp (unifSpec + BatchSpec M Bid D S P.depth) (M × RecordSig Bid D S)) :
    ProbComp (PK × ((M × RecordSig Bid D S) × QueryLog (BatchSpec M Bid D S P.depth))) := do
  let ks ← sig.keygen
  let r ← runWithBatchOracle sig P ks.1 ks.2 (main ks.1)
  return (ks.1, r)

/-- Whether a run makes `crCandidate` a collision of `H_tree`. -/
def collides [DecidableEq Bid] [DecidableEq D] [DecidableEq X]
    (a : PK × ((M × RecordSig Bid D S) × QueryLog (BatchSpec M Bid D S P.depth))) : Bool :=
  decide ((crCandidate P a.2.1.1 a.2.1.2 a.2.2).1 ≠ (crCandidate P a.2.1.1 a.2.1.2 a.2.2).2 ∧
    P.treeHash (crCandidate P a.2.1.1 a.2.1.2 a.2.2).1 =
      P.treeHash (crCandidate P a.2.1.1 a.2.1.2 a.2.2).2)

/-- The collision experiment against `crReduction` is the common run followed by the collision
test. -/
theorem crExperiment_crReduction [DecidableEq Bid] [DecidableEq D] [DecidableEq X]
    (A : Adversary sig P) :
    crExperiment P.treeHash (crReduction P sig A) =
      forgeryRun sig P A.main >>= fun a => pure (collides P a) := by
  simp only [crExperiment, crReduction, forgeryRun, collides, bind_assoc, pure_bind]

/-- The record game is the common run followed by verification of `M_ρ*`, the freshness test and
the parse check. -/
theorem experiment_eq [DecidableEq M] [DecidableEq Bid] (A : Adversary sig P) :
    experiment A = forgeryRun sig P A.main >>= fun a => do
      let v ← sig.verify a.1 (P.rootMsg a.2.1.2.bid (P.recomputeRoot a.2.1.1 a.2.1.2))
        a.2.1.2.rootSig
      return ((!recordSignedIn a.2.2 a.2.1.2.bid a.2.1.2.index a.2.1.1 &&
        P.wellFormed a.2.1.2) && v) := by
  simp only [experiment, experimentWith, verify, forgeryRun, bind_pure_comp, bind_assoc,
    bind_map_left, Bool.and_assoc, Functor.map_map]

open scoped Classical in
/-- The EUF-CMA experiment against `sigReduction` is the common run followed by verification of
`M_ρ*` and the test that `M_ρ*` is not the signed message of a batch. -/
theorem sigExperiment_eq (A : Adversary sig P) :
    SignatureAlg.unforgeableExperiment (sigReduction P sig A) =
      forgeryRun sig P A.main >>= fun a => do
        let v ← sig.verify a.1 (P.rootMsg a.2.1.2.bid (P.recomputeRoot a.2.1.1 a.2.1.2))
          a.2.1.2.rootSig
        return (!decide (P.rootMsg a.2.1.2.bid (P.recomputeRoot a.2.1.1 a.2.1.2) ∈
          a.2.2.map (entryMsg P)) && v) := by
  have hexp : SignatureAlg.unforgeableExperiment (sigReduction P sig A) =
      sig.keygen >>= fun ks =>
        (Prod.map id (List.map Sigma.fst) <$>
          sig.runWithSigningOracle ks.1 ks.2 (reductionMain P A.main ks.1)) >>= fun y =>
            do
              let v ← sig.verify ks.1 y.1.1 y.1.2
              return (!decide (y.1.1 ∈ y.2) && v) := by
    simp only [SignatureAlg.unforgeableExperiment, sigReduction, bind_map_left,
      QueryLog.wasQueried_eq_decide_mem_map_fst]
    congr!
  rw [hexp]
  simp only [map_runWithSigningOracle_reductionMain, forgeryRun, bind_assoc, pure_bind,
    bind_map_left]

/-- **The bad event.** Let the forged record `(r.bid, r.index, m)` be fresh and well formed, and
let `M_ρ*` be the signed message of a batch. By injectivity of `encRoot` that batch has identifier
`r.bid` and root `ρ*`; freshness says that its position `r.index` does not hold `m`; so the Merkle
extractor yields two distinct tree inputs of the same role with the same tagged hash, and their
encodings are a collision of `H_tree`. -/
theorem collides_of_mem [DecidableEq M] [DecidableEq Bid] [DecidableEq D] [DecidableEq X]
    (hR : Function.Injective P.encRoot) (hT : RoleInjective P.encTree) (pk : PK) (m : M)
    (r : RecordSig Bid D S) (log : QueryLog (BatchSpec M Bid D S P.depth))
    (hfresh : recordSignedIn log r.bid r.index m = false) (hwf : P.wellFormed r = true)
    (hmem : P.rootMsg r.bid (P.recomputeRoot m r) ∈ log.map (entryMsg P)) :
    collides P (pk, (m, r), log) = true := by
  simp only [Params.wellFormed, decide_eq_true_eq] at hwf
  obtain ⟨e₀, he₀, hroot₀⟩ := List.mem_map.1 hmem
  have hinj := hR hroot₀
  simp only [Prod.mk.injEq, true_and] at hinj
  unfold collides crCandidate
  dsimp only
  rcases he : log.find? (fun e => decide (e.1.1 = r.bid ∧
      P.rootOf e.1.2.1 = P.recomputeRoot m r)) with _ | e
  · rw [List.find?_eq_none] at he
    exact absurd (decide_eq_true hinj) (he e₀ he₀)
  · have hp := List.find?_some he
    have hmemb := List.mem_of_find?_eq_some he
    simp only [decide_eq_true_eq] at hp
    have hnot : e.1.2.1[r.index]? ≠ some m := by
      intro hc
      have : recordSignedIn log r.bid r.index m = true := by
        simp only [recordSignedIn, List.any_eq_true, decide_eq_true_eq]
        exact ⟨e, hmemb, hp.1, hc⟩
      simp_all
    have hne := leafInput_indexed_ne (D := D) e.1.2.1 r.index m hnot
    obtain ⟨hx, hh⟩ := MerkleTree.extractCollision_isCollision_of_ne P.hashTagged P.depth
      (Params.indexed e.1.2.1) (r.index, m) r.index r.path hwf.1 hwf.2 hp.2.symm hne
    rw [he, decide_eq_true_eq]
    refine ⟨fun hc => hx (hT _ _ (extractCollision_sameRole _ _ _ _ _) hc), hh⟩

/-! ## Security -/

/-- **Record unforgeability with one root scheme.** For an injective `encRoot` and a
domain-separated (`RoleInjective`) `encTree`, the advantage of any record forger is at most the
EUF-CMA advantage of `sigReduction` against the root scheme plus the collision advantage of
`crReduction` against `H_tree`. -/
theorem advantage_le [DecidableEq M] [DecidableEq Bid] [DecidableEq D] [DecidableEq X]
    (hR : Function.Injective P.encRoot) (hT : RoleInjective P.encTree) (A : Adversary sig P) :
    advantage A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp (sigReduction P sig A) +
        crAdvantage P.treeHash (crReduction P sig A) := by
  rw [advantage, SignatureAlg.unforgeableAdvantage, ProbCompRuntime.probComp_evalDist,
    experiment_eq, sigExperiment_eq, crAdvantage, crExperiment_crReduction]
  refine OracleComp.evalDist_bind_and_le_add_of_not_bad _ _ (collides P) _ _
    fun ⟨pk, ⟨m, r⟩, log⟩ _ hc hw => ?_
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
  obtain ⟨hfresh, hwf⟩ := hw
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  intro hmem
  have := collides_of_mem P hR hT pk m r log hfresh hwf hmem
  simp_all

end simulation

/-! ## LC-D1: dual anchoring -/

section dual

variable {PKP SKP SP PKA SKA SA : Type}

/-- **The three reductions of `prop:dual`.** `𝓑_P` (`primaryReduction`) receives the primary
public key and signing oracle, generates the anchor keys itself, simulates the batch oracle and
outputs `(M_ρ*, σ_P*)`; `𝓑_A` (`anchorReduction`) is symmetric; `𝒞` (`collisionFinder`)
generates all keys itself, answers batch queries honestly and outputs a collision of `H_tree`. -/
def primaryReduction (sigP : SignatureAlg ProbComp Y PKP SKP SP)
    (sigA : SignatureAlg ProbComp Y PKA SKA SA) (P : Params M D X L Bid Y)
    (A : Adversary (DualAnchor.both sigP sigA) P) : sigP.UnforgeableAdversary :=
  DualAnchor.leftReduction sigP sigA (sigReduction P _ A)

/-- The anchor reduction `𝓑_A` of `prop:dual`. -/
def anchorReduction (sigP : SignatureAlg ProbComp Y PKP SKP SP)
    (sigA : SignatureAlg ProbComp Y PKA SKA SA) (P : Params M D X L Bid Y)
    (A : Adversary (DualAnchor.both sigP sigA) P) : sigA.UnforgeableAdversary :=
  DualAnchor.rightReduction sigP sigA (sigReduction P _ A)

/-- The collision finder `𝒞` of `prop:dual`. -/
def collisionFinder [DecidableEq Bid] [DecidableEq D] (sigP : SignatureAlg ProbComp Y PKP SKP SP)
    (sigA : SignatureAlg ProbComp Y PKA SKA SA) (P : Params M D X L Bid Y)
    (A : Adversary (DualAnchor.both sigP sigA) P) : CRAdversary X :=
  crReduction P _ A

/-- **Paper 1, LC-D1 construction (subsection "Dual anchoring of batch roots"): correctness**
(not stated in the paper; non-vacuity). If the primary and the anchor scheme are perfectly
complete, every honest record carries its identifier and index and is accepted with certainty:
both root signatures verify on `M_ρ` for the recomputed root. -/
theorem perfectlyComplete_dual (sigP : SignatureAlg ProbComp Y PKP SKP SP)
    (sigA : SignatureAlg ProbComp Y PKA SKA SA) (P : Params M D X L Bid Y)
    (hP : sigP.PerfectlyComplete ProbCompRuntime.probComp)
    (hA : sigA.PerfectlyComplete ProbCompRuntime.probComp) :
    PerfectlyComplete (DualAnchor.both sigP sigA) P :=
  perfectlyComplete_scheme _ P (DualAnchor.perfectlyComplete_both sigP sigA hP hA)

/-- **Paper 1, Proposition `prop:dual`, primary-scheme half of the minimum:**
`Pr[A wins] ≤ Adv_euf(LC-H1, 𝓑_P) + Adv_cr(H_tree, 𝒞)`. -/
theorem advantage_le_primary [DecidableEq M] [DecidableEq Bid] [DecidableEq D] [DecidableEq X]
    (sigP : SignatureAlg ProbComp Y PKP SKP SP) (sigA : SignatureAlg ProbComp Y PKA SKA SA)
    (P : Params M D X L Bid Y) (hR : Function.Injective P.encRoot)
    (hT : RoleInjective P.encTree) (A : Adversary (DualAnchor.both sigP sigA) P) :
    advantage A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (primaryReduction sigP sigA P A) +
        crAdvantage P.treeHash (collisionFinder sigP sigA P A) :=
  (advantage_le _ P hR hT A).trans
    (add_le_add (DualAnchor.unforgeableAdvantage_both_le_left sigP sigA _) le_rfl)

/-- **Paper 1, Proposition `prop:dual`, anchor-scheme half of the minimum:**
`Pr[A wins] ≤ Adv_euf(Sig_A, 𝓑_A) + Adv_cr(H_tree, 𝒞)`. -/
theorem advantage_le_anchor [DecidableEq M] [DecidableEq Bid] [DecidableEq D] [DecidableEq X]
    (sigP : SignatureAlg ProbComp Y PKP SKP SP) (sigA : SignatureAlg ProbComp Y PKA SKA SA)
    (P : Params M D X L Bid Y) (hR : Function.Injective P.encRoot)
    (hT : RoleInjective P.encTree) (A : Adversary (DualAnchor.both sigP sigA) P) :
    advantage A ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (anchorReduction sigP sigA P A) +
        crAdvantage P.treeHash (collisionFinder sigP sigA P A) :=
  (advantage_le _ P hR hT A).trans
    (add_le_add (DualAnchor.unforgeableAdvantage_both_le_right sigP sigA _) le_rfl)

/-- **Paper 1, Proposition `prop:dual` (dual-anchored records).** In LC-D1 with an injective root
encoding `M_ρ` and a domain-separated tree encoding, an adversary that obtains dual-anchored
signatures on batches of its choice (with identifiers of its choice) and outputs an accepted
record `(bid*, i*, m*)` that appears in no batch signed under `bid*` succeeds with probability at
most `min {Adv_euf(sigP, 𝓑_P), Adv_euf(sigA, 𝓑_A)} + Adv_cr(H_tree, 𝒞)`. -/
theorem prop_dual [DecidableEq M] [DecidableEq Bid] [DecidableEq D] [DecidableEq X]
    (sigP : SignatureAlg ProbComp Y PKP SKP SP) (sigA : SignatureAlg ProbComp Y PKA SKA SA)
    (P : Params M D X L Bid Y) (hR : Function.Injective P.encRoot)
    (hT : RoleInjective P.encTree) (A : Adversary (DualAnchor.both sigP sigA) P) :
    advantage A ≤
      min (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
            (primaryReduction sigP sigA P A))
          (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
            (anchorReduction sigP sigA P A)) +
        crAdvantage P.treeHash (collisionFinder sigP sigA P A) := by
  rw [← min_add_add_right]
  exact le_min (advantage_le_primary sigP sigA P hR hT A) (advantage_le_anchor sigP sigA P hR hT A)

/-- **Paper 1, Proposition `prop:dual`, with the paper's hypotheses verbatim**: `M_ρ` and the
tree encoding are both injective encodings. -/
theorem prop_dual_injective [DecidableEq M] [DecidableEq Bid] [DecidableEq D] [DecidableEq X]
    (sigP : SignatureAlg ProbComp Y PKP SKP SP) (sigA : SignatureAlg ProbComp Y PKA SKA SA)
    (P : Params M D X L Bid Y) (hR : Function.Injective P.encRoot)
    (hT : Function.Injective P.encTree) (A : Adversary (DualAnchor.both sigP sigA) P) :
    advantage A ≤
      min (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
            (primaryReduction sigP sigA P A))
          (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
            (anchorReduction sigP sigA P A)) +
        crAdvantage P.treeHash (collisionFinder sigP sigA P A) :=
  prop_dual sigP sigA P hR (roleInjective_of_injective hT) A

/-- **Paper 1, Proposition `prop:dual`, literal freshness.** The same bound for the paper's
literal win condition: the record `(i*, m*)` appears in no signed batch (under any identifier). -/
theorem prop_dual_record [DecidableEq M] [DecidableEq Bid] [DecidableEq D] [DecidableEq X]
    (sigP : SignatureAlg ProbComp Y PKP SKP SP) (sigA : SignatureAlg ProbComp Y PKA SKA SA)
    (P : Params M D X L Bid Y) (hR : Function.Injective P.encRoot)
    (hT : RoleInjective P.encTree) (A : Adversary (DualAnchor.both sigP sigA) P) :
    advantageRecord A ≤
      min (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
            (primaryReduction sigP sigA P A))
          (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
            (anchorReduction sigP sigA P A)) +
        crAdvantage P.treeHash (collisionFinder sigP sigA P A) :=
  (advantageRecord_le_advantage A).trans (prop_dual sigP sigA P hR hT A)

end dual

/-! ## Necessity of leaf/padding separation -/

/-- **Without leaf/padding separation there is a forgery.** If the encoding of the padding input
at a position `j` with `B.length ≤ j < 2 ^ d` equals the encoding of the message leaf
`leaf (j, m)`, then the honest authentication path of position `j` opens `m` at index `j`: the
recomputed root is the root of `B`. So the record `(b, j, m)`, which is in no batch, is accepted
with the root signatures of batch `(b, B)`. `RoleInjective` excludes this. -/
theorem recompute_padding_confusion (P : Params M D X L Bid Y) (B : List M) (j : ℕ) (m : M)
    (hj : B.length ≤ j) (hjd : j < 2 ^ P.depth)
    (hconf : P.encTree (.pad j) = P.encTree (.leaf (j, m))) :
    MerkleTree.recompute P.hashTagged (j, m) j
        (MerkleTree.authPath P.hashTagged P.depth (Params.indexed B) j) = P.rootOf B := by
  have hleaf : MerkleTree.leafDigest P.hashTagged (Params.indexed B) j =
      P.hashTagged (.leaf (j, m)) := by
    have : ¬ j < (Params.indexed B).length := by simpa using hj
    simp only [MerkleTree.leafDigest, MerkleTree.leafInput, this, dite_false, Params.hashTagged,
      hconf]
  have hdiv : j / 2 ^ P.depth = 0 := Nat.div_eq_of_lt hjd
  unfold MerkleTree.recompute MerkleTree.authPath Params.rootOf MerkleTree.root
  rw [← hleaf, PerfectMerkleTree.climb_authPath, hdiv]

/-! ## Non-vacuity of the hypotheses -/

/-- The canonical parameters: tree inputs and root messages encoded by themselves. -/
def Params.canonical (d : ℕ) (treeHash : TreeInput (ℕ × M) D → D) (label : L) :
    Params M D (TreeInput (ℕ × M) D) L Bid (L × Bid × D) where
  depth := d
  treeHash := treeHash
  encTree := id
  label := label
  encRoot := id

/-- The hypotheses of `prop_dual` on the encodings are satisfiable. -/
theorem canonical_hypotheses (d : ℕ) (treeHash : TreeInput (ℕ × M) D → D) (label : L) :
    Function.Injective (Params.canonical (Bid := Bid) d treeHash label).encRoot ∧
      RoleInjective (Params.canonical (Bid := Bid) d treeHash label).encTree :=
  ⟨Function.injective_id, roleInjective_of_injective Function.injective_id⟩

/-- An insecure root scheme that accepts every signature. -/
def acceptAll (σ : S) : SignatureAlg ProbComp Y Unit Unit S where
  keygen := pure ((), ())
  sign _ _ _ := pure σ
  verify _ _ _ := pure true

/-- The adversary that makes no query and outputs record `m` at index `0` under identifier `b`. -/
def noQueryAdversary (P : Params M D X L Bid Y) (m : M) (b : Bid) (path : List D) (σ : S) :
    Adversary (acceptAll σ) P where
  main _ := pure (m, ⟨b, 0, path, σ⟩)

/-- **The game is winnable** (non-vacuity of the win condition): against a root scheme that
accepts everything, an adversary that outputs a well-formed record without any query wins with
probability one. So acceptance and freshness are not contradictory, and the bound of `prop_dual`
is not vacuously small. -/
theorem advantage_noQueryAdversary [DecidableEq M] [DecidableEq Bid] (P : Params M D X L Bid Y)
    (m : M) (b : Bid) (path : List D) (σ : S) (hpath : path.length = P.depth) :
    advantage (noQueryAdversary P m b path σ) = 1 := by
  simp [advantage, experiment, experimentWith, runWithBatchOracle, verify, acceptAll,
    noQueryAdversary, recordSignedIn, Params.wellFormed, hpath]

/-! ## The second sentence of `prop:dual`: composing with Theorem `thm:composite`

Paper 1, Proposition `prop:dual`, second sentence: "by Theorem `thm:composite` applied to `𝓑_P`,
the minimum is at most" `min {Adv_euf(Σ₁, 𝓑₁(𝓑_P)), Adv_euf(Σ₂, 𝓑₂(𝓑_P)), Adv_euf(Σ_A, 𝓑_A)} +
Adv_cr(H, 𝒞(𝓑_P))`. Here the primary root scheme is the LC-H1 composite `Composite.composite sig₁
sig₂ enc H ctx` of `LeanRecords.Composite` (abstract components `sig₁` (Ed25519) and `sig₂`
(ML-DSA-65, over (message, context) pairs), pre-hash `H` (SHA3-512), encoding `enc`, ML-DSA context
`ctx`), so it signs composite messages `(γ, m)`, and the root messages `M_ρ` live in `Γ × Mc`: the
encoding `encRoot` must present `(LC-D1, bid, ρ)` as a composite message, i.e. choose an application
context `γ` as well as a message. The adversaries of the second sentence are those of
`thm:composite` applied to `𝓑_P`: `𝓑₁(𝓑_P)` (`primaryReduction₁`), `𝓑₂(𝓑_P)`
(`primaryReduction₂`) and `𝒞(𝓑_P)` (`primaryCollisionFinder`). -/

section composite

variable {Γ Mc Δ E C PK₁ SK₁ S₁ PK₂ SK₂ S₂ PKA SKA SA : Type}

/-- The Ed25519 forger of the second sentence of `prop:dual`: `thm:composite`'s reduction `𝓑₁`
applied to the primary reduction `𝓑_P` (`primaryReduction`) of LC-D1 with the LC-H1 composite as
primary scheme. -/
def primaryReduction₁ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : Mc → Δ) (ctx : C)
    (sigA : SignatureAlg ProbComp (Γ × Mc) PKA SKA SA) (P : Params M D X L Bid (Γ × Mc))
    (A : Adversary (DualAnchor.both (Composite.composite sig₁ sig₂ enc H ctx) sigA) P) :
    sig₁.UnforgeableAdversary :=
  Composite.reduction₁ sig₁ sig₂ enc H ctx
    (primaryReduction (Composite.composite sig₁ sig₂ enc H ctx) sigA P A)

/-- The ML-DSA-65 forger of the second sentence of `prop:dual`: `thm:composite`'s reduction `𝓑₂`
applied to `𝓑_P`. -/
def primaryReduction₂ (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : Mc → Δ) (ctx : C)
    (sigA : SignatureAlg ProbComp (Γ × Mc) PKA SKA SA) (P : Params M D X L Bid (Γ × Mc))
    (A : Adversary (DualAnchor.both (Composite.composite sig₁ sig₂ enc H ctx) sigA) P) :
    sig₂.UnforgeableAdversary :=
  Composite.reduction₂ sig₁ sig₂ enc H ctx
    (primaryReduction (Composite.composite sig₁ sig₂ enc H ctx) sigA P A)

/-- The SHA3-512 collision finder of the second sentence of `prop:dual`: `thm:composite`'s
collision finder `𝒞` applied to `𝓑_P`. -/
def primaryCollisionFinder [DecidableEq Γ] [DecidableEq Mc] [DecidableEq Δ]
    (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : Mc → Δ) (ctx : C)
    (sigA : SignatureAlg ProbComp (Γ × Mc) PKA SKA SA) (P : Params M D X L Bid (Γ × Mc))
    (A : Adversary (DualAnchor.both (Composite.composite sig₁ sig₂ enc H ctx) sigA) P) :
    CRAdversary Mc :=
  Composite.collisionFinder sig₁ sig₂ enc H ctx
    (primaryReduction (Composite.composite sig₁ sig₂ enc H ctx) sigA P A).main

/-- The arithmetic of the chaining step: if `x ≤ min a b + c`, then
`min x y ≤ min (min a b) y + c`. -/
theorem min_le_min_min_add_of_le {a b c x y : ℝ≥0∞} (h : x ≤ min a b + c) :
    min x y ≤ min (min a b) y + c := by
  rw [← min_add_add_right]
  exact min_le_min h le_self_add

/-- **Paper 1, Proposition `prop:dual`, second sentence** ("by Theorem `thm:composite` applied to
`𝓑_P`, the minimum is at most" the minimum of the Ed25519, ML-DSA-65 and anchor advantages plus a
SHA3-512 collision term, as displayed below). With the LC-H1 composite as primary scheme and an
encoding `enc` injective in `(γ, δ)` (the hypothesis of `thm:composite`), the first term of the
bound of `prop_dual`, `min {Adv_euf(LC-H1, 𝓑_P), Adv_euf(Sig_A, 𝓑_A)}`, is at most
`min {Adv_euf(Sig₁, 𝓑₁(𝓑_P)), Adv_euf(Sig₂, 𝓑₂(𝓑_P)), Adv_euf(Sig_A, 𝓑_A)} + Adv_cr(H, 𝒞(𝓑_P))`.
Obtained from `Composite.unforgeableAdvantage_le` applied to `𝓑_P`. -/
theorem prop_dual_second [DecidableEq Γ] [DecidableEq Mc] [DecidableEq Δ]
    (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : Mc → Δ) (ctx : C)
    (henc : ∀ γ δ γ' δ', enc γ δ = enc γ' δ' → γ = γ' ∧ δ = δ')
    (sigA : SignatureAlg ProbComp (Γ × Mc) PKA SKA SA) (P : Params M D X L Bid (Γ × Mc))
    (A : Adversary (DualAnchor.both (Composite.composite sig₁ sig₂ enc H ctx) sigA) P) :
    min (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (primaryReduction (Composite.composite sig₁ sig₂ enc H ctx) sigA P A))
        (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (anchorReduction (Composite.composite sig₁ sig₂ enc H ctx) sigA P A)) ≤
      min (min (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
              (primaryReduction₁ sig₁ sig₂ enc H ctx sigA P A))
            (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
              (primaryReduction₂ sig₁ sig₂ enc H ctx sigA P A)))
          (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
            (anchorReduction (Composite.composite sig₁ sig₂ enc H ctx) sigA P A)) +
        crAdvantage H (primaryCollisionFinder sig₁ sig₂ enc H ctx sigA P A) :=
  min_le_min_min_add_of_le (Composite.unforgeableAdvantage_le sig₁ sig₂ enc H ctx henc _)

/-- **Paper 1, Proposition `prop:dual`, second sentence, for LC-H1 with the paper's byte encoding**
`Fmt LC-H1` and ML-DSA context `"LatticeCore/LC-H1"` (`Composite.lcH1Scheme`); the injectivity
hypothesis of `thm:composite` is discharged by `Composite.Fmt_inj`. -/
theorem prop_dual_second_lcH1 [DecidableEq Mc]
    (sig₁ : SignatureAlg ProbComp (List UInt8) PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (List UInt8 × List UInt8) PK₂ SK₂ S₂)
    (H : Mc → Composite.Digest)
    (sigA : SignatureAlg ProbComp (Composite.AppContext × Mc) PKA SKA SA)
    (P : Params M D X L Bid (Composite.AppContext × Mc))
    (A : Adversary (DualAnchor.both (Composite.lcH1Scheme sig₁ sig₂ H) sigA) P) :
    min (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (primaryReduction (Composite.lcH1Scheme sig₁ sig₂ H) sigA P A))
        (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (anchorReduction (Composite.lcH1Scheme sig₁ sig₂ H) sigA P A)) ≤
      min (min (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
              (primaryReduction₁ sig₁ sig₂ (Composite.Fmt Composite.lcH1) H Composite.ctxH1
                sigA P A))
            (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
              (primaryReduction₂ sig₁ sig₂ (Composite.Fmt Composite.lcH1) H Composite.ctxH1
                sigA P A)))
          (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
            (anchorReduction (Composite.lcH1Scheme sig₁ sig₂ H) sigA P A)) +
        crAdvantage H (primaryCollisionFinder sig₁ sig₂ (Composite.Fmt Composite.lcH1) H
          Composite.ctxH1 sigA P A) :=
  prop_dual_second sig₁ sig₂ _ H _ (fun _ _ _ _ h => (Composite.Fmt_inj h).2) sigA P A

/-- **Paper 1, Proposition `prop:dual`, both sentences chained.** Under the hypotheses of
`prop_dual` (injective `encRoot`, role-injective `encTree`) and of `thm:composite` (injective
`enc`), with the LC-H1 composite as primary scheme:
`Pr[A wins] ≤ min {Adv_euf(Sig₁, 𝓑₁(𝓑_P)), Adv_euf(Sig₂, 𝓑₂(𝓑_P)), Adv_euf(Sig_A, 𝓑_A)}
  + Adv_cr(H, 𝒞(𝓑_P)) + Adv_cr(H_tree, 𝒞)`. -/
theorem prop_dual_composite [DecidableEq M] [DecidableEq Bid] [DecidableEq D] [DecidableEq X]
    [DecidableEq Γ] [DecidableEq Mc] [DecidableEq Δ]
    (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : Mc → Δ) (ctx : C)
    (henc : ∀ γ δ γ' δ', enc γ δ = enc γ' δ' → γ = γ' ∧ δ = δ')
    (sigA : SignatureAlg ProbComp (Γ × Mc) PKA SKA SA) (P : Params M D X L Bid (Γ × Mc))
    (hR : Function.Injective P.encRoot) (hT : RoleInjective P.encTree)
    (A : Adversary (DualAnchor.both (Composite.composite sig₁ sig₂ enc H ctx) sigA) P) :
    advantage A ≤
      min (min (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
              (primaryReduction₁ sig₁ sig₂ enc H ctx sigA P A))
            (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
              (primaryReduction₂ sig₁ sig₂ enc H ctx sigA P A)))
          (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
            (anchorReduction (Composite.composite sig₁ sig₂ enc H ctx) sigA P A)) +
        crAdvantage H (primaryCollisionFinder sig₁ sig₂ enc H ctx sigA P A) +
        crAdvantage P.treeHash
          (collisionFinder (Composite.composite sig₁ sig₂ enc H ctx) sigA P A) :=
  (prop_dual _ sigA P hR hT A).trans
    (add_le_add (prop_dual_second sig₁ sig₂ enc H ctx henc sigA P A) le_rfl)

/-- **Paper 1, Proposition `prop:dual`, both sentences chained, literal freshness**: the bound of
`prop_dual_composite` for the paper's literal win condition (the record `(i*, m*)` appears in no
signed batch, under any identifier). -/
theorem prop_dual_record_composite [DecidableEq M] [DecidableEq Bid] [DecidableEq D]
    [DecidableEq X] [DecidableEq Γ] [DecidableEq Mc] [DecidableEq Δ]
    (sig₁ : SignatureAlg ProbComp E PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (E × C) PK₂ SK₂ S₂) (enc : Γ → Δ → E) (H : Mc → Δ) (ctx : C)
    (henc : ∀ γ δ γ' δ', enc γ δ = enc γ' δ' → γ = γ' ∧ δ = δ')
    (sigA : SignatureAlg ProbComp (Γ × Mc) PKA SKA SA) (P : Params M D X L Bid (Γ × Mc))
    (hR : Function.Injective P.encRoot) (hT : RoleInjective P.encTree)
    (A : Adversary (DualAnchor.both (Composite.composite sig₁ sig₂ enc H ctx) sigA) P) :
    advantageRecord A ≤
      min (min (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
              (primaryReduction₁ sig₁ sig₂ enc H ctx sigA P A))
            (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
              (primaryReduction₂ sig₁ sig₂ enc H ctx sigA P A)))
          (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
            (anchorReduction (Composite.composite sig₁ sig₂ enc H ctx) sigA P A)) +
        crAdvantage H (primaryCollisionFinder sig₁ sig₂ enc H ctx sigA P A) +
        crAdvantage P.treeHash
          (collisionFinder (Composite.composite sig₁ sig₂ enc H ctx) sigA P A) :=
  (advantageRecord_le_advantage A).trans
    (prop_dual_composite sig₁ sig₂ enc H ctx henc sigA P hR hT A)

/-- **Paper 1, Proposition `prop:dual`, both sentences chained, for LC-H1 with the paper's byte
encoding** (`Composite.lcH1Scheme`, so `thm:composite`'s injectivity hypothesis is discharged by
`Composite.Fmt_inj`). -/
theorem prop_dual_lcH1 [DecidableEq M] [DecidableEq Bid] [DecidableEq D] [DecidableEq X]
    [DecidableEq Mc]
    (sig₁ : SignatureAlg ProbComp (List UInt8) PK₁ SK₁ S₁)
    (sig₂ : SignatureAlg ProbComp (List UInt8 × List UInt8) PK₂ SK₂ S₂)
    (H : Mc → Composite.Digest)
    (sigA : SignatureAlg ProbComp (Composite.AppContext × Mc) PKA SKA SA)
    (P : Params M D X L Bid (Composite.AppContext × Mc))
    (hR : Function.Injective P.encRoot) (hT : RoleInjective P.encTree)
    (A : Adversary (DualAnchor.both (Composite.lcH1Scheme sig₁ sig₂ H) sigA) P) :
    advantage A ≤
      min (min (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
              (primaryReduction₁ sig₁ sig₂ (Composite.Fmt Composite.lcH1) H Composite.ctxH1
                sigA P A))
            (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
              (primaryReduction₂ sig₁ sig₂ (Composite.Fmt Composite.lcH1) H Composite.ctxH1
                sigA P A)))
          (SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
            (anchorReduction (Composite.lcH1Scheme sig₁ sig₂ H) sigA P A)) +
        crAdvantage H (primaryCollisionFinder sig₁ sig₂ (Composite.Fmt Composite.lcH1) H
          Composite.ctxH1 sigA P A) +
        crAdvantage P.treeHash (collisionFinder (Composite.lcH1Scheme sig₁ sig₂ H) sigA P A) :=
  prop_dual_composite sig₁ sig₂ _ H _ (fun _ _ _ _ h => (Composite.Fmt_inj h).2) sigA P hR hT A

/-- Canonical parameters whose root messages are composite messages: `M_ρ = (γ₀, (LC-D1, bid, ρ))`
for a fixed application context `γ₀`, and tree inputs encoded by themselves. -/
def Params.canonicalCtx (d : ℕ) (treeHash : TreeInput (ℕ × M) D → D) (label : L) (γ₀ : Γ) :
    Params M D (TreeInput (ℕ × M) D) L Bid (Γ × (L × Bid × D)) where
  depth := d
  treeHash := treeHash
  encTree := id
  label := label
  encRoot := fun x => (γ₀, x)

/-- The hypotheses `hR` and `hT` of `prop_dual_composite` and `prop_dual_lcH1` are satisfiable with
root messages in a composite message space `Γ × Mc` (here `Mc = L × Bid × D`). -/
theorem canonicalCtx_hypotheses (d : ℕ) (treeHash : TreeInput (ℕ × M) D → D) (label : L)
    (γ₀ : Γ) :
    Function.Injective (Params.canonicalCtx (Bid := Bid) d treeHash label γ₀).encRoot ∧
      RoleInjective (Params.canonicalCtx (Bid := Bid) d treeHash label γ₀).encTree :=
  ⟨fun _ _ h => (Prod.mk.inj h).2, roleInjective_of_injective Function.injective_id⟩

end composite

end DualAnchorP1

end LeanRecords
