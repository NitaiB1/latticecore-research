/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import LeanRecords.Deps

/-!
# Padded, domain-separated Merkle trees over a batch

A batch `B` of at most `2 ^ d` messages is placed in a perfect binary tree of depth `d`. Every hash
input is tagged (`TreeInput`):

* leaf `i < B.length` is `h (leaf B[i])`, in bytes `H(0x00 ‖ m)`;
* leaf `i ≥ B.length` (padding) is `h (pad i)`, in bytes `H(0x02 ‖ i)`;
* an interior node is `h (node l r)`, in bytes `H(0x01 ‖ l ‖ r)`.

Padding leaves are hash outputs on their own domain, so an opening of a message at a padding
position is a hash collision, never a preimage. The authentication path of leaf `i` is listed from
the leaf level upwards, and the left/right choice at each level is read off the bits of the index
`i`, so a path is bound to its index.

The tree itself is VCVio's heap-addressed `PerfectMerkleTree` with an address-independent node
hash; the collision extractor wraps `PerfectMerkleTree.findCollision`.

## Main definitions

* `LeanRecords.TreeInput M D`: the tagged inputs of the tree hash.
* `LeanRecords.MerkleTree.root h d B`, `LeanRecords.MerkleTree.authPath h d B i`,
  `LeanRecords.MerkleTree.recompute h m i path`: the root, the authentication path of leaf `i`, and
  the root recomputed from a message, an index and a path.
* `LeanRecords.MerkleTree.extractCollision h B m i path`: a candidate collision of `h`.

## Main statements

* `LeanRecords.MerkleTree.recompute_authPath`: completeness, the honest path of message `B[i]`
  recomputes the root.
* `LeanRecords.MerkleTree.extractCollision_isCollision_of_ne`: if a path of length `d` for a message
  `m` at an index `i < 2 ^ d` recomputes the root of `B`, and `m` is not the message at position `i`
  (padding counts as not `m`), then `extractCollision` returns two distinct inputs with the same
  hash. This is binding of an opening to its index.
* `LeanRecords.MerkleTree.extractCollision_isCollision`: the special case `m ∉ B`, used by the
  unforgeability proof.
-/

open PerfectMerkleTree

namespace LeanRecords

/-- The domain-separated inputs of the tree hash: a message leaf (`0x00 ‖ m`), an interior node
(`0x01 ‖ l ‖ r`) and the padding leaf at position `i` (`0x02 ‖ i`). Modelling the hash input as an
inductive type assumes an injective, prefix-free byte encoding of the three cases. -/
inductive TreeInput (M D : Type) where
  /-- A message leaf. -/
  | leaf (m : M)
  /-- An interior node with its two children. -/
  | node (l r : D)
  /-- The padding leaf at position `i`. -/
  | pad (i : ℕ)
  deriving DecidableEq

namespace MerkleTree

variable {M D : Type}

/-- The hash input of leaf `i` of the padded tree over `B`: the message `B[i]` if `i < B.length`,
padding otherwise. -/
def leafInput (B : List M) (i : ℕ) : TreeInput M D :=
  if hi : i < B.length then .leaf B[i] else .pad i

/-- The value of leaf `i` of the padded tree over `B`. -/
def leafDigest (h : TreeInput M D → D) (B : List M) (i : ℕ) : D :=
  h (leafInput B i)

/-- The node hash: interior nodes hash their children under the `node` tag, at every address. -/
def nodeHash (h : TreeInput M D → D) : ℕ → ℕ → D → D → D :=
  fun _ _ l r => h (.node l r)

/-- The root of the padded depth-`d` tree over `B`. -/
def root (h : TreeInput M D → D) (d : ℕ) (B : List M) : D :=
  merkleRoot (leafDigest h B) (nodeHash h) d 0

/-- The authentication path of leaf `i` in the padded depth-`d` tree over `B`, leaf level first. -/
def authPath (h : TreeInput M D → D) (d : ℕ) (B : List M) (i : ℕ) : List D :=
  PerfectMerkleTree.authPath (leafDigest h B) (nodeHash h) i d

/-- The root recomputed from message `m` at index `i` with authentication path `path`: start from
the leaf `h (leaf m)` and fold in the siblings, the bit of `i` at each level choosing the side. -/
def recompute (h : TreeInput M D → D) (m : M) (i : ℕ) (path : List D) : D :=
  climb (nodeHash h) i (h (.leaf m)) path

@[simp]
lemma authPath_length (h : TreeInput M D → D) (d : ℕ) (B : List M) (i : ℕ) :
    (authPath h d B i).length = d := by
  simp [authPath]

/-- **Completeness.** The honest authentication path of message `B[i]` recomputes the root. -/
theorem recompute_authPath (h : TreeInput M D → D) (d : ℕ) (B : List M) (i : ℕ)
    (hi : i < B.length) (hB : B.length ≤ 2 ^ d) :
    recompute h B[i] i (authPath h d B i) = root h d B := by
  have hleaf : leafDigest h B i = h (.leaf B[i]) := by simp [leafDigest, leafInput, hi]
  have hdiv : i / 2 ^ d = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hi hB)
  unfold recompute authPath root
  rw [← hleaf, climb_authPath, hdiv]

/-- The candidate collision extracted from an opening `(m, i, path)` against the tree over `B`: the
interior-node collision found by `PerfectMerkleTree.findCollision` if there is one, and otherwise
the honest leaf input at position `i` paired with `leaf m`. -/
def extractCollision [DecidableEq D] (h : TreeInput M D → D) (B : List M) (m : M) (i : ℕ)
    (path : List D) : TreeInput M D × TreeInput M D :=
  match findCollision (leafDigest h B) (nodeHash h) i (h (.leaf m)) path with
  | some (_, c₁, c₂) => (.node c₁.1 c₁.2, .node c₂.1 c₂.2)
  | none => (leafInput B i, .leaf m)

/-- **Merkle binding at a position, constructive form.** Let a path of length `d` for message `m` at
index `i < 2 ^ d` recompute the root of the padded tree over `B`. If `m` is not the message at
position `i` (that is, `leafInput B i ≠ leaf m`: either `i` is a padding position, or `B[i] ≠ m`),
then `extractCollision` returns two distinct tree inputs with equal hashes. The left/right choices
are read off `i`, so this is binding of the opening to its index. -/
theorem extractCollision_isCollision_of_ne [DecidableEq D] (h : TreeInput M D → D) (d : ℕ)
    (B : List M) (m : M) (i : ℕ) (path : List D) (hlen : path.length = d) (hi : i < 2 ^ d)
    (hroot : recompute h m i path = root h d B) (hne : (leafInput B i : TreeInput M D) ≠ .leaf m) :
    (extractCollision h B m i path).1 ≠ (extractCollision h B m i path).2 ∧
      h (extractCollision h B m i path).1 = h (extractCollision h B m i path).2 := by
  have hdiv : i / 2 ^ d = 0 := Nat.div_eq_of_lt hi
  have hroot' : climb (nodeHash h) i (h (.leaf m)) path =
      merkleRoot (leafDigest h B) (nodeHash h) d (i / 2 ^ d) := by
    rw [hdiv]; exact hroot
  unfold extractCollision
  split
  · rename_i k c₁ c₂ hw
    obtain ⟨-, -, hne, heq⟩ :=
      findCollision_sound (leafDigest h B) (nodeHash h) d i (h (.leaf m)) path hlen k c₁ c₂ hw
    refine ⟨fun hc => hne ?_, heq⟩
    simp only [TreeInput.node.injEq] at hc
    exact Prod.ext hc.1 hc.2
  · rename_i hw
    have hleaf : leafDigest h B i = h (.leaf m) := by
      by_contra hne
      obtain ⟨k, c, hk⟩ :=
        findCollision_oriented (leafDigest h B) (nodeHash h) d i (h (.leaf m)) path hlen hroot' hne
      rw [hk] at hw
      simp at hw
    exact ⟨hne, hleaf⟩

/-- A message outside the batch is not the message at any position. -/
lemma leafInput_ne_leaf_of_not_mem (B : List M) (m : M) (i : ℕ) (hm : m ∉ B) :
    (leafInput B i : TreeInput M D) ≠ .leaf m := by
  unfold leafInput
  split
  · rename_i hiB
    intro hc
    simp only [TreeInput.leaf.injEq] at hc
    exact hm (hc ▸ List.getElem_mem hiB)
  · intro hc
    simp at hc

/-- **Merkle binding for a fresh message.** An opening of a message `m ∉ B` at index `i < 2 ^ d`
with a path of length `d` that recomputes the root of `B` yields an explicit collision of `h`:
`extractCollision` returns two distinct tree inputs with equal hashes. Because padding leaves are
hashes of `pad i`, the case where `i` is a padding position is a collision between `pad i` and
`leaf m`. -/
theorem extractCollision_isCollision [DecidableEq D] (h : TreeInput M D → D) (d : ℕ)
    (B : List M) (m : M) (i : ℕ) (path : List D) (hlen : path.length = d) (hi : i < 2 ^ d)
    (hroot : recompute h m i path = root h d B) (hm : m ∉ B) :
    (extractCollision h B m i path).1 ≠ (extractCollision h B m i path).2 ∧
      h (extractCollision h B m i path).1 = h (extractCollision h B m i path).2 :=
  extractCollision_isCollision_of_ne h d B m i path hlen hi hroot
    (leafInput_ne_leaf_of_not_mem B m i hm)

end MerkleTree

end LeanRecords
