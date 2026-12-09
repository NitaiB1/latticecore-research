/-
  Unpadded and RFC 6962 Merkle trees (Paper 1, Section "Unpadded and RFC 6962 trees",
  Theorem `thm:unpadded`, part (a); parts (b)–(d) are proved in `Unpadded.lean`, which builds
  on this file).

  MODEL.
  * `BTree` is a rooted ordered tree in which every internal node has ONE or TWO children:
        leaf | node1 t | node2 l r.
    Unary nodes are allowed on purpose: the paper's clause "every binary tree with n leaves
    satisfies b(n) ≤ b_T(n)" is meant for arbitrary binary Merkle trees, and its proof
    contracts unary nodes. Here no contraction is needed: the optimality bound
    `succ_mul_leaves_le` is proved directly for all trees, unary nodes included, so it
    covers full trees as a special case. `IsFull t` says that `t` has no unary node.
  * `depths t` is the list of leaf depths d_1, ..., d_n (left to right);
    `leaves t = (depths t).length`, `sumDepth t = (depths t).sum` (= Σ d_i) and `height t`
    is the largest leaf depth (`height_mem_depths`, `le_height_of_mem_depths`).
    `leaves`, `sumDepth`, `height` are defined by recursion and linked to `depths` by
    `length_depths` and `sum_depths`.
  * `completeTree n` (n ≥ 1) splits n into ⌈n/2⌉ and ⌊n/2⌋ recursively. It is full and its
    leaf depths lie in {⌊log₂ n⌋, ⌈log₂ n⌉} (`depths_completeTree`), so they differ by at
    most one. Every full tree whose leaf depths differ by at most one has the same Σ d_i
    (`sumDepth_of_isFull_of_close`), so `b(n)` does not depend on which complete tree is
    used (`bT_eq_bcomplete_of_close`). Fullness is needed there: `node2 (node1 leaf)
    (node2 leaf leaf)` has depths 2,2,2 but Σ d_i = 6 ≠ 5 (`close_needs_full`).
  * `ctTree n` (n ≥ 1) is the RFC 6962 §2.1 Merkle Tree Hash shape: for n > 1 it splits
    the leaves into the first k and the remaining n − k, where k = `ctSplit n` is the
    largest power of two smaller than n, i.e. k < n ≤ 2k (`ctSplit_isGreatest`,
    `ctSplit_lt`, `le_two_mul_ctSplit`).
  * Values at n = 0 are junk (both shapes give a single leaf); every statement about
    them assumes 1 ≤ n.
  * ⌈log₂ n⌉ is `Nat.clog 2 n`; ⌊log₂ n⌋ is `Nat.log 2 n`.
  * Costs are real numbers: `bT S h t = S / n + (h / n) · Σ d_i` with `n = leaves t`,
    `bcomplete S h n = bT S h (completeTree n)` (the paper's b(n)),
    `bct S h n = bT S h (ctTree n)` (the paper's b_CT(n)) and the padded cost
    `cpad S h n = S / n + h · ⌈log₂ n⌉` (the paper's c(n)).

  This file imports only Mathlib and does not depend on other LeanBatching files.
-/
import Mathlib

namespace LeanBatching

/-- Binary tree shapes for Merkle trees: every internal node has one or two children. -/
inductive BTree where
  | leaf : BTree
  | node1 : BTree → BTree
  | node2 : BTree → BTree → BTree
  deriving DecidableEq, Repr

namespace BTree

/-- Number of leaves. -/
def leaves : BTree → ℕ
  | leaf => 1
  | node1 t => leaves t
  | node2 l r => leaves l + leaves r

/-- Sum over all leaves of the leaf depth (root has depth 0). -/
def sumDepth : BTree → ℕ
  | leaf => 0
  | node1 t => sumDepth t + leaves t
  | node2 l r => (sumDepth l + leaves l) + (sumDepth r + leaves r)

/-- Height = largest leaf depth. -/
def height : BTree → ℕ
  | leaf => 0
  | node1 t => height t + 1
  | node2 l r => max (height l) (height r) + 1

/-- The list of leaf depths `d_1, …, d_n`, left to right. -/
def depths : BTree → List ℕ
  | leaf => [0]
  | node1 t => (depths t).map (· + 1)
  | node2 l r => (depths l ++ depths r).map (· + 1)

/-- A tree is full if it has no unary node. -/
def IsFull : BTree → Prop
  | leaf => True
  | node1 _ => False
  | node2 l r => IsFull l ∧ IsFull r

/-! ### Leaf depths -/

lemma sum_map_add_one (L : List ℕ) : (L.map (· + 1)).sum = L.sum + L.length := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

/-- `leaves t` is the number of leaf depths. -/
theorem length_depths (t : BTree) : (depths t).length = leaves t := by
  induction t with
  | leaf => rfl
  | node1 t ih => simp [depths, leaves, ih]
  | node2 l r ihl ihr => simp [depths, leaves, ihl, ihr]

/-- `sumDepth t = Σ_i d_i`. -/
theorem sum_depths (t : BTree) : (depths t).sum = sumDepth t := by
  induction t with
  | leaf => rfl
  | node1 t ih => rw [depths, sum_map_add_one, ih, length_depths, sumDepth]
  | node2 l r ihl ihr =>
    rw [depths, sum_map_add_one, List.sum_append, List.length_append, ihl, ihr,
      length_depths, length_depths, sumDepth]
    omega

/-- Every leaf depth is at most the height. -/
theorem le_height_of_mem_depths (t : BTree) (x : ℕ) (hx : x ∈ depths t) : x ≤ height t := by
  induction t generalizing x with
  | leaf => simp [depths] at hx; simp [hx, height]
  | node1 t ih =>
    rw [depths, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := ih y hy
    simp only [height]; omega
  | node2 l r ihl ihr =>
    rw [depths, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp only [height]
    rcases List.mem_append.1 hy with hy | hy
    · have := ihl y hy
      have := le_max_left (height l) (height r)
      omega
    · have := ihr y hy
      have := le_max_right (height l) (height r)
      omega

/-- The height is attained by some leaf. -/
theorem height_mem_depths (t : BTree) : height t ∈ depths t := by
  induction t with
  | leaf => simp [height, depths]
  | node1 t ih => rw [height, depths]; exact List.mem_map.2 ⟨_, ih, rfl⟩
  | node2 l r ihl ihr =>
    rw [height, depths, List.mem_map]
    rcases le_total (height l) (height r) with h | h
    · exact ⟨height r, List.mem_append_right _ ihr, by rw [max_eq_right h]⟩
    · exact ⟨height l, List.mem_append_left _ ihl, by rw [max_eq_left h]⟩

theorem one_le_leaves (t : BTree) : 1 ≤ leaves t := by
  induction t with
  | leaf => simp [leaves]
  | node1 t ih => simpa [leaves] using ih
  | node2 l r ihl ihr => simp only [leaves]; omega

/-- A tree of height `H` has at most `2^H` leaves. -/
theorem leaves_le_two_pow_height (t : BTree) : leaves t ≤ 2 ^ height t := by
  induction t with
  | leaf => simp [leaves, height]
  | node1 t ih => simp only [leaves, height, pow_succ]; omega
  | node2 l r ihl ihr =>
    simp only [leaves, height, pow_succ]
    have h1 : 2 ^ height l ≤ 2 ^ max (height l) (height r) :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h2 : 2 ^ height r ≤ 2 ^ max (height l) (height r) :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    omega

/-- Every tree with `n` leaves has height at least `⌈log₂ n⌉`. -/
theorem clog_leaves_le_height (t : BTree) : Nat.clog 2 (leaves t) ≤ height t :=
  Nat.clog_le_of_le_pow (leaves_le_two_pow_height t)

/-- Paper 1, remark after Theorem `thm:unpadded`: in every tree with `n` leaves (padded or
not) the worst-case record has a path of at least `⌈log₂ n⌉` nodes. -/
theorem exists_depth_ge_clog (t : BTree) : ∃ x ∈ depths t, Nat.clog 2 (leaves t) ≤ x :=
  ⟨height t, height_mem_depths t, clog_leaves_le_height t⟩

/-- `Σ d_i ≤ n · height`. -/
theorem sumDepth_le_leaves_mul_height (t : BTree) : sumDepth t ≤ leaves t * height t := by
  induction t with
  | leaf => simp [sumDepth]
  | node1 t ih =>
    simp only [sumDepth, leaves, height]
    rw [mul_add, mul_one]; omega
  | node2 l r ihl ihr =>
    simp only [sumDepth, leaves, height]
    have h1 : leaves l * height l ≤ leaves l * max (height l) (height r) :=
      Nat.mul_le_mul_left _ (le_max_left _ _)
    have h2 : leaves r * height r ≤ leaves r * max (height l) (height r) :=
      Nat.mul_le_mul_left _ (le_max_right _ _)
    rw [add_mul, mul_add, mul_add, mul_one, mul_one]
    omega

/-- Paper 1, Theorem `thm:unpadded`(a): every tree of depth at most `D` has `Σ d_i ≤ n·D`. -/
theorem sumDepth_le_of_height_le (t : BTree) (D : ℕ) (hD : height t ≤ D) :
    sumDepth t ≤ leaves t * D :=
  (sumDepth_le_leaves_mul_height t).trans (Nat.mul_le_mul_left _ hD)

/-- The key lower bound: for every tree (unary nodes allowed) and every `d`,
`(d + 1) · n ≤ Σ d_i + 2^d`. With `d = ⌈log₂ n⌉` this is the optimality of the complete
tree. -/
theorem succ_mul_leaves_le (t : BTree) (d : ℕ) : (d + 1) * leaves t ≤ sumDepth t + 2 ^ d := by
  induction t generalizing d with
  | leaf =>
    simp only [leaves, sumDepth, mul_one, zero_add]
    exact Nat.lt_two_pow_self
  | node1 t ih =>
    cases d with
    | zero => simp only [leaves, sumDepth]; omega
    | succ d =>
      have := ih d
      have hp := Nat.two_pow_pos d
      simp only [leaves, sumDepth, pow_succ]
      nlinarith
  | node2 l r ihl ihr =>
    cases d with
    | zero => simp only [leaves, sumDepth]; omega
    | succ d =>
      have h1 := ihl d
      have h2 := ihr d
      simp only [leaves, sumDepth, pow_succ]
      nlinarith

/-- Paper 1, Theorem `thm:unpadded`(a), optimality in `ℕ`: every binary tree (unary nodes
allowed) with `n` leaves and `d = ⌈log₂ n⌉` has `(d+1)·n ≤ Σ d_i + 2^d`,
i.e. `Σ d_i ≥ (d+1)·n − 2^d`. -/
theorem clog_bound_le_sumDepth (t : BTree) :
    (Nat.clog 2 (leaves t) + 1) * leaves t ≤ sumDepth t + 2 ^ Nat.clog 2 (leaves t) :=
  succ_mul_leaves_le t _

/-! ### Kraft's equality and trees on two consecutive levels -/

/-- Kraft's equality for full trees, scaled by `2^e` (`e ≥ height`):
`Σ_i 2^(e - d_i) = 2^e`. -/
theorem kraft_eq (t : BTree) (hf : IsFull t) (e : ℕ) (he : height t ≤ e) :
    ((depths t).map (fun x => 2 ^ (e - x))).sum = 2 ^ e := by
  induction t generalizing e with
  | leaf => simp [depths]
  | node1 t ih => simp [IsFull] at hf
  | node2 l r ihl ihr =>
    simp only [IsFull] at hf
    simp only [height] at he
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have hl' : height l ≤ e := by have := le_max_left (height l) (height r); omega
    have hr' : height r ≤ e := by have := le_max_right (height l) (height r); omega
    rw [depths, List.map_map, List.map_append, List.sum_append]
    have hfun : (fun x => 2 ^ (e + 1 - x)) ∘ (· + 1) = fun x => 2 ^ (e - x) := by
      funext x; simp
    rw [hfun, ihl hf.1 e hl', ihr hf.2 e hr', pow_succ]
    ring

lemma sum_add_sum_map (L : List ℕ) (f : ℕ → ℕ) (c : ℕ) (h : ∀ x ∈ L, x + f x = c) :
    L.sum + (L.map f).sum = c * L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.sum_cons, List.map_cons, List.length_cons]
    have ha := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    rw [mul_add, mul_one]
    omega

/-- General fact: a full tree whose leaf depths all lie in `{e − 1, e}` has
`Σ d_i + 2^e = (e + 1) · n` (any `e`; for `e = ⌈log₂ n⌉` this is the paper's formula). -/
theorem sumDepth_of_two_levels (t : BTree) (hf : IsFull t) (e : ℕ)
    (hd : ∀ x ∈ depths t, e ≤ x + 1 ∧ x ≤ e) :
    sumDepth t + 2 ^ e = (e + 1) * leaves t := by
  have he : height t ≤ e := (hd _ (height_mem_depths t)).2
  have hk := kraft_eq t hf e he
  have hpt : ∀ x ∈ depths t, x + 2 ^ (e - x) = e + 1 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hd x hx
    rcases (show x = e ∨ x + 1 = e by omega) with rfl | rfl
    · simp
    · rw [show x + 1 - x = 1 by omega]; ring
  rw [← sum_depths, ← hk, ← length_depths]
  exact sum_add_sum_map _ _ _ hpt

/-- In a full tree all of whose leaf depths are `≥ m`, there are at least `2^m` leaves. -/
theorem two_pow_le_leaves (t : BTree) (hf : IsFull t) (m : ℕ) (hm : ∀ x ∈ depths t, m ≤ x) :
    2 ^ m ≤ leaves t := by
  induction t generalizing m with
  | leaf =>
    have := hm 0 (by simp [depths])
    obtain rfl : m = 0 := by omega
    simp [leaves]
  | node1 t ih => simp [IsFull] at hf
  | node2 l r ihl ihr =>
    simp only [IsFull] at hf
    cases m with
    | zero => simpa using one_le_leaves (node2 l r)
    | succ m =>
      have hl := ihl hf.1 m (fun x hx => by
        have := hm (x + 1) (by
          rw [depths]; exact List.mem_map.2 ⟨x, List.mem_append_left _ hx, rfl⟩)
        omega)
      have hr := ihr hf.2 m (fun x hx => by
        have := hm (x + 1) (by
          rw [depths]; exact List.mem_map.2 ⟨x, List.mem_append_right _ hx, rfl⟩)
        omega)
      simp only [leaves, pow_succ]; omega

/-- Paper 1, Section "Unpadded and RFC 6962 trees", definition of the complete tree: every
full tree whose leaf depths differ by at most one has `Σ d_i + 2^d = (d + 1) · n` with
`d = ⌈log₂ n⌉`. So `b(n)` is well defined, whichever complete tree is chosen. -/
theorem sumDepth_of_isFull_of_close (t : BTree) (hf : IsFull t)
    (hc : ∀ x ∈ depths t, ∀ y ∈ depths t, y ≤ x + 1) :
    sumDepth t + 2 ^ Nat.clog 2 (leaves t) = (Nat.clog 2 (leaves t) + 1) * leaves t := by
  have hd : ∀ x ∈ depths t, height t ≤ x + 1 ∧ x ≤ height t := fun x hx =>
    ⟨hc x hx _ (height_mem_depths t), le_height_of_mem_depths t x hx⟩
  have hA := sumDepth_of_two_levels t hf (height t) hd
  have hup := leaves_le_two_pow_height t
  have hlow := clog_leaves_le_height t
  rcases Nat.eq_zero_or_eq_succ_pred (height t) with h0 | h1
  · have h1l := one_le_leaves t
    rw [h0] at hup hA
    have : leaves t = 1 := by simp at hup; omega
    rw [this] at hA ⊢
    simpa using hA
  · set e := (height t).pred with he
    have hmin : 2 ^ e ≤ leaves t :=
      two_pow_le_leaves t hf e (fun x hx => by have := (hd x hx).1; omega)
    rw [h1] at hA hup
    rcases Nat.lt_or_eq_of_le hmin with hlt | heq
    · have hc1 : Nat.clog 2 (leaves t) ≤ e + 1 := Nat.clog_le_of_le_pow hup
      have hc2 : e < Nat.clog 2 (leaves t) := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 hlt
      have : Nat.clog 2 (leaves t) = e + 1 := by omega
      rw [this]; exact hA
    · rw [← heq, Nat.clog_pow 2 e (by norm_num)]
      rw [← heq, pow_succ] at hA
      nlinarith

/-- Fullness is needed in `sumDepth_of_isFull_of_close`: with a unary node, depths
`2, 2, 2` give `Σ d_i = 6 ≠ (2 + 1)·3 − 2^2 = 5`. -/
theorem close_needs_full :
    depths (node2 (node1 leaf) (node2 leaf leaf)) = [2, 2, 2] ∧
    sumDepth (node2 (node1 leaf) (node2 leaf leaf)) = 6 ∧
    leaves (node2 (node1 leaf) (node2 leaf leaf)) = 3 ∧ Nat.clog 2 3 = 2 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  have h1 : Nat.clog 2 3 ≤ 2 := Nat.clog_le_of_le_pow (by norm_num)
  have h2 : 1 < Nat.clog 2 3 := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by norm_num)
  omega

/-! ### The complete tree -/

/-- The complete tree with `n ≥ 1` leaves: split into `⌈n/2⌉` and `⌊n/2⌋` recursively. -/
def completeTree : ℕ → BTree
  | 0 => leaf
  | 1 => leaf
  | n + 2 => node2 (completeTree ((n + 3) / 2)) (completeTree ((n + 2) / 2))
decreasing_by all_goals omega

theorem isFull_completeTree (n : ℕ) : IsFull (completeTree n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [completeTree, IsFull]
    | 1 => simp [completeTree, IsFull]
    | n + 2 =>
      rw [completeTree, IsFull]
      exact ⟨ih _ (by omega), ih _ (by omega)⟩

/-- Paper 1, Theorem `thm:unpadded`(a): the complete tree has `n` leaves. -/
theorem leaves_completeTree (n : ℕ) (hn : 1 ≤ n) : leaves (completeTree n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, hn with
    | 1, _ => simp [completeTree, leaves]
    | n + 2, _ =>
      rw [completeTree, leaves, ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
      omega

/-- The leaf depths of `completeTree n` lie in `{⌊log₂ n⌋, ⌈log₂ n⌉}`. -/
theorem depths_completeTree (n : ℕ) (hn : 1 ≤ n) :
    ∀ x ∈ depths (completeTree n), Nat.log 2 n ≤ x ∧ x ≤ Nat.clog 2 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, hn with
    | 1, _ =>
      intro x hx
      simp [completeTree, depths] at hx
      simp [hx]
    | n + 2, _ =>
      intro x hx
      rw [completeTree, depths, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hc : Nat.clog 2 (n + 2) = Nat.clog 2 ((n + 3) / 2) + 1 := by
        rw [Nat.clog_of_two_le (by norm_num) (by omega)]
        rw [show n + 2 + 2 - 1 = n + 3 by omega]
      have hlg : Nat.log 2 ((n + 2) / 2) = Nat.log 2 (n + 2) - 1 := Nat.log_div_base 2 (n + 2)
      have hpos : 0 < Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
      have hlm : Nat.log 2 ((n + 2) / 2) ≤ Nat.log 2 ((n + 3) / 2) :=
        Nat.log_mono_right (by omega)
      have hcm : Nat.clog 2 ((n + 2) / 2) ≤ Nat.clog 2 ((n + 3) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      rcases List.mem_append.1 hy with hy | hy
      · have := ih ((n + 3) / 2) (by omega) (by omega) y hy
        omega
      · have := ih ((n + 2) / 2) (by omega) (by omega) y hy
        omega

/-- `⌈log₂ n⌉ ≤ ⌊log₂ n⌋ + 1`. -/
lemma clog_le_log_add_one (n : ℕ) : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
  Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) n).le

/-- The leaf depths of `completeTree n` lie in `{d − 1, d}`, `d = ⌈log₂ n⌉`; in particular
they differ by at most one. -/
theorem depths_completeTree_two_levels (n : ℕ) (hn : 1 ≤ n) :
    ∀ x ∈ depths (completeTree n), Nat.clog 2 n ≤ x + 1 ∧ x ≤ Nat.clog 2 n := by
  intro x hx
  have := depths_completeTree n hn x hx
  have := clog_le_log_add_one n
  omega

/-- The leaf depths of `completeTree n` differ pairwise by at most one. -/
theorem completeTree_close (n : ℕ) (hn : 1 ≤ n) :
    ∀ x ∈ depths (completeTree n), ∀ y ∈ depths (completeTree n), y ≤ x + 1 := by
  intro x hx y hy
  have := depths_completeTree_two_levels n hn x hx
  have := depths_completeTree_two_levels n hn y hy
  omega

/-- Paper 1, Theorem `thm:unpadded`(a), first claim (subtraction-free form):
`Σ d_i + 2^d = (d + 1) · n` for the complete tree, `d = ⌈log₂ n⌉`. -/
theorem sumDepth_completeTree (n : ℕ) (hn : 1 ≤ n) :
    sumDepth (completeTree n) + 2 ^ Nat.clog 2 n = (Nat.clog 2 n + 1) * n := by
  have h := sumDepth_of_two_levels (completeTree n) (isFull_completeTree n) (Nat.clog 2 n)
    (depths_completeTree_two_levels n hn)
  rwa [leaves_completeTree n hn] at h

/-- Paper 1, Theorem `thm:unpadded`(a), first claim, in `ℤ`: `Σ d_i = (d + 1)n − 2^d`. -/
theorem sumDepth_completeTree_int (n : ℕ) (hn : 1 ≤ n) :
    (sumDepth (completeTree n) : ℤ) = (Nat.clog 2 n + 1) * n - 2 ^ Nat.clog 2 n := by
  have h : ((sumDepth (completeTree n) + 2 ^ Nat.clog 2 n : ℕ) : ℤ) =
      (((Nat.clog 2 n + 1) * n : ℕ) : ℤ) := by rw [sumDepth_completeTree n hn]
  push_cast at h
  linarith

/-- Paper 1, Theorem `thm:unpadded`(a), second claim (in `ℕ`): the complete tree
minimises `Σ d_i` among all binary trees (unary nodes allowed) with the same number of
leaves. -/
theorem sumDepth_completeTree_le (t : BTree) :
    sumDepth (completeTree (leaves t)) ≤ sumDepth t := by
  have h1 := sumDepth_completeTree (leaves t) (one_le_leaves t)
  have h2 := clog_bound_le_sumDepth t
  omega

/-- Paper 1, Theorem `thm:unpadded`(a), second claim, in `ℤ`: every binary tree with `n`
leaves has `Σ d_i ≥ (d + 1)n − 2^d`, `d = ⌈log₂ n⌉`. -/
theorem sumDepth_ge_int (t : BTree) (n : ℕ) (hl : leaves t = n) :
    ((Nat.clog 2 n + 1) * n - 2 ^ Nat.clog 2 n : ℤ) ≤ (sumDepth t : ℤ) := by
  subst hl
  have h := clog_bound_le_sumDepth t
  have h' : (((Nat.clog 2 (leaves t) + 1) * leaves t : ℕ) : ℤ) ≤
      ((sumDepth t + 2 ^ Nat.clog 2 (leaves t) : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at h'
  linarith

/-- `height (completeTree n) = ⌈log₂ n⌉`. -/
theorem height_completeTree (n : ℕ) (hn : 1 ≤ n) :
    height (completeTree n) = Nat.clog 2 n := by
  apply le_antisymm
  · exact (depths_completeTree_two_levels n hn _ (height_mem_depths _)).2
  · have := clog_leaves_le_height (completeTree n)
    rwa [leaves_completeTree n hn] at this

/-! ### The RFC 6962 (Certificate Transparency) tree -/

/-- RFC 6962 §2.1 split point for `m ≥ 2` leaves: the largest power of two smaller than
`m`. -/
def ctSplit (m : ℕ) : ℕ := 2 ^ Nat.log 2 (m - 1)

theorem one_le_ctSplit (m : ℕ) : 1 ≤ ctSplit m := Nat.one_le_two_pow

theorem ctSplit_lt {m : ℕ} (hm : 2 ≤ m) : ctSplit m < m := by
  have := Nat.pow_log_le_self 2 (show m - 1 ≠ 0 by omega)
  unfold ctSplit; omega

theorem le_two_mul_ctSplit {m : ℕ} (hm : 2 ≤ m) : m ≤ 2 * ctSplit m := by
  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m - 1)
  unfold ctSplit
  rw [Nat.pow_succ] at this
  omega

/-- `ctSplit m` is the largest power of two strictly below `m` (RFC 6962 §2.1:
"k is the largest power of two smaller than n (i.e., k < n ≤ 2k)"). -/
theorem ctSplit_isGreatest {m : ℕ} (hm : 2 ≤ m) :
    IsGreatest {k | (∃ j, k = 2 ^ j) ∧ k < m} (ctSplit m) := by
  refine ⟨⟨⟨_, rfl⟩, ctSplit_lt hm⟩, ?_⟩
  rintro k ⟨⟨j, rfl⟩, hk⟩
  have : j ≤ Nat.log 2 (m - 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  exact Nat.pow_le_pow_right (by norm_num) this

/-- The RFC 6962 Merkle Tree Hash shape with `n ≥ 1` leaves. -/
def ctTree : ℕ → BTree
  | 0 => leaf
  | 1 => leaf
  | n + 2 => node2 (ctTree (ctSplit (n + 2))) (ctTree (n + 2 - ctSplit (n + 2)))
decreasing_by
  all_goals
    have := ctSplit_lt (m := n + 2) (by omega)
    have := one_le_ctSplit (n + 2)
    omega

theorem isFull_ctTree (n : ℕ) : IsFull (ctTree n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [ctTree, IsFull]
    | 1 => simp [ctTree, IsFull]
    | n + 2 =>
      have := ctSplit_lt (m := n + 2) (by omega)
      have := one_le_ctSplit (n + 2)
      rw [ctTree, IsFull]
      exact ⟨ih _ (by omega), ih _ (by omega)⟩

/-- The RFC 6962 tree has `n` leaves. -/
theorem leaves_ctTree (n : ℕ) (hn : 1 ≤ n) : leaves (ctTree n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, hn with
    | 1, _ => simp [ctTree, leaves]
    | n + 2, _ =>
      have := ctSplit_lt (m := n + 2) (by omega)
      have := one_le_ctSplit (n + 2)
      rw [ctTree, leaves, ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
      omega

theorem height_ctTree_le (n : ℕ) : height (ctTree n) ≤ Nat.clog 2 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [ctTree, height]
    | 1 => simp [ctTree, height]
    | n + 2 =>
      have hlt := ctSplit_lt (m := n + 2) (by omega)
      have h1 := one_le_ctSplit (n + 2)
      have h2 := le_two_mul_ctSplit (m := n + 2) (by omega)
      have ihk := ih _ hlt
      have ihr := ih (n + 2 - ctSplit (n + 2)) (by omega)
      have hck : Nat.clog 2 (ctSplit (n + 2)) = Nat.log 2 (n + 2 - 1) := by
        unfold ctSplit; exact Nat.clog_pow 2 _ (by norm_num)
      have hcr : Nat.clog 2 (n + 2 - ctSplit (n + 2)) ≤ Nat.clog 2 (ctSplit (n + 2)) :=
        Nat.clog_mono_right 2 (by omega)
      have hcn : Nat.log 2 (n + 2 - 1) < Nat.clog 2 (n + 2) :=
        (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by unfold ctSplit at hlt; exact hlt)
      rw [ctTree, height]
      have := max_le ihk (ihr.trans hcr)
      omega

/-- Paper 1, Theorem `thm:unpadded`(a) proof: the RFC 6962 tree has depth exactly
`⌈log₂ n⌉`. -/
theorem height_ctTree (n : ℕ) (hn : 1 ≤ n) : height (ctTree n) = Nat.clog 2 n := by
  apply le_antisymm (height_ctTree_le n)
  have := clog_leaves_le_height (ctTree n)
  rwa [leaves_ctTree n hn] at this

/-- Paper 1, remark after Theorem `thm:unpadded`: some record of the RFC 6962 tree has a
path of exactly `⌈log₂ n⌉` nodes. -/
theorem clog_mem_depths_ctTree (n : ℕ) (hn : 1 ≤ n) : Nat.clog 2 n ∈ depths (ctTree n) := by
  have := height_mem_depths (ctTree n)
  rwa [height_ctTree n hn] at this

/-! ### Powers of two -/

/-- A tree with `2^d` leaves and height at most `d` (i.e. a perfect tree) has
`Σ d_i = d · 2^d`. -/
theorem sumDepth_of_pow (t : BTree) (d : ℕ) (hl : leaves t = 2 ^ d) (hh : height t ≤ d) :
    sumDepth t = d * 2 ^ d := by
  have h1 := sumDepth_le_of_height_le t d hh
  have h2 := succ_mul_leaves_le t d
  rw [hl] at h1 h2
  apply le_antisymm
  · linarith
  · nlinarith

/-- Paper 1, Theorem `thm:unpadded`(a), last claim (in `ℕ`): at `n = 2^d` the complete tree
and the RFC 6962 tree both have `Σ d_i = d · 2^d`. -/
theorem sumDepth_pow (d : ℕ) :
    sumDepth (completeTree (2 ^ d)) = d * 2 ^ d ∧ sumDepth (ctTree (2 ^ d)) = d * 2 ^ d := by
  have hd : Nat.clog 2 (2 ^ d) = d := Nat.clog_pow 2 d (by norm_num)
  constructor
  · apply sumDepth_of_pow _ d (leaves_completeTree _ Nat.one_le_two_pow)
    rw [height_completeTree _ Nat.one_le_two_pow, hd]
  · apply sumDepth_of_pow _ d (leaves_ctTree _ Nat.one_le_two_pow)
    rw [height_ctTree _ Nat.one_le_two_pow, hd]

/-! ### Real-valued per-record costs -/

/-- Average R2 cost per record of tree `t`: `b_T(n) = S/n + (h/n) Σ d_i`, `n = leaves t`. -/
noncomputable def bT (S h : ℝ) (t : BTree) : ℝ :=
  S / (leaves t : ℝ) + h / (leaves t : ℝ) * (sumDepth t : ℝ)

/-- `b(n)`: the cost of the complete tree. -/
noncomputable def bcomplete (S h : ℝ) (n : ℕ) : ℝ := bT S h (completeTree n)

/-- `b_CT(n)`: the cost of the RFC 6962 tree. -/
noncomputable def bct (S h : ℝ) (n : ℕ) : ℝ := bT S h (ctTree n)

/-- `c(n) = S/n + h ⌈log₂ n⌉`: the padded cost. -/
noncomputable def cpad (S h : ℝ) (n : ℕ) : ℝ := S / (n : ℝ) + h * (Nat.clog 2 n : ℝ)

/-- Paper 1, Theorem `thm:unpadded`(a), first claim: `b(n) = (S − h 2^d)/n + h(d + 1)`. -/
theorem bcomplete_eq (S h : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    bcomplete S h n =
      (S - h * 2 ^ Nat.clog 2 n) / (n : ℝ) + h * ((Nat.clog 2 n : ℝ) + 1) := by
  have hs : ((sumDepth (completeTree n) : ℕ) : ℝ) + 2 ^ Nat.clog 2 n =
      ((Nat.clog 2 n : ℝ) + 1) * n := by exact_mod_cast sumDepth_completeTree n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold bcomplete bT
  rw [leaves_completeTree n hn,
    show ((sumDepth (completeTree n) : ℕ) : ℝ) = ((Nat.clog 2 n : ℝ) + 1) * n - 2 ^ Nat.clog 2 n
      by linarith]
  field_simp
  ring

/-- Every full tree whose leaf depths differ by at most one has cost `b(n)`. -/
theorem bT_eq_bcomplete_of_close (S h : ℝ) (t : BTree) (hf : IsFull t)
    (hc : ∀ x ∈ depths t, ∀ y ∈ depths t, y ≤ x + 1) :
    bT S h t = bcomplete S h (leaves t) := by
  have h1 := sumDepth_of_isFull_of_close t hf hc
  have h2 := sumDepth_completeTree (leaves t) (one_le_leaves t)
  have hs : sumDepth t = sumDepth (completeTree (leaves t)) := by omega
  unfold bcomplete bT
  rw [leaves_completeTree _ (one_le_leaves t), hs]

/-- Paper 1, Theorem `thm:unpadded`(a), second claim: every binary tree (unary nodes
allowed) with `n` leaves satisfies `b(n) ≤ b_T(n)` (for `h ≥ 0`). -/
theorem bcomplete_le_bT (S h : ℝ) (hh : 0 ≤ h) (n : ℕ) (t : BTree) (hl : leaves t = n) :
    bcomplete S h n ≤ bT S h t := by
  subst hl
  unfold bcomplete bT
  rw [leaves_completeTree _ (one_le_leaves t)]
  have hle : ((sumDepth (completeTree (leaves t)) : ℕ) : ℝ) ≤ (sumDepth t : ℝ) := by
    exact_mod_cast sumDepth_completeTree_le t
  have := mul_le_mul_of_nonneg_left hle (div_nonneg hh (Nat.cast_nonneg (leaves t)))
  linarith

/-- Every tree of depth at most `D` satisfies `b_T(n) ≤ S/n + h·D` (for `h ≥ 0`). -/
theorem bT_le_of_height_le (S h : ℝ) (hh : 0 ≤ h) (t : BTree) (D : ℕ) (hD : height t ≤ D) :
    bT S h t ≤ S / (leaves t : ℝ) + h * (D : ℝ) := by
  unfold bT
  have hn : (0 : ℝ) < leaves t := by exact_mod_cast one_le_leaves t
  have hs : (sumDepth t : ℝ) ≤ (leaves t : ℝ) * D := by
    exact_mod_cast sumDepth_le_of_height_le t D hD
  have h1 := mul_le_mul_of_nonneg_left hs (div_nonneg hh hn.le)
  have h2 : h / (leaves t : ℝ) * ((leaves t : ℝ) * D) = h * D := by
    rw [← mul_assoc, div_mul_cancel₀ h hn.ne']
  linarith

/-- Paper 1, Theorem `thm:unpadded`(a), third claim: every tree with `n` leaves and depth at
most `⌈log₂ n⌉` satisfies `b_T(n) ≤ c(n)` (for `h ≥ 0`). -/
theorem bT_le_cpad (S h : ℝ) (hh : 0 ≤ h) (n : ℕ) (t : BTree) (hl : leaves t = n)
    (hd : height t ≤ Nat.clog 2 n) : bT S h t ≤ cpad S h n := by
  have := bT_le_of_height_le S h hh t _ hd
  rw [hl] at this
  exact this

/-- Paper 1, Theorem `thm:unpadded`(a), third claim for the RFC 6962 tree:
`b_CT(n) ≤ c(n)` (for `h ≥ 0`, `n ≥ 1`). -/
theorem bct_le_cpad (S h : ℝ) (hh : 0 ≤ h) (n : ℕ) (hn : 1 ≤ n) : bct S h n ≤ cpad S h n :=
  bT_le_cpad S h hh n (ctTree n) (leaves_ctTree n hn) (height_ctTree_le n)

/-- `b(n) ≤ b_CT(n)` (for `h ≥ 0`, `n ≥ 1`). -/
theorem bcomplete_le_bct (S h : ℝ) (hh : 0 ≤ h) (n : ℕ) (hn : 1 ≤ n) :
    bcomplete S h n ≤ bct S h n :=
  bcomplete_le_bT S h hh n (ctTree n) (leaves_ctTree n hn)

/-- Paper 1, Theorem `thm:unpadded`(a), last claim: at powers of two,
`b(2^d) = b_CT(2^d) = c(2^d) = S/2^d + h·d` (no sign condition needed). -/
theorem bcomplete_bct_cpad_pow (S h : ℝ) (d : ℕ) :
    bcomplete S h (2 ^ d) = S / 2 ^ d + h * d ∧ bct S h (2 ^ d) = S / 2 ^ d + h * d ∧
      cpad S h (2 ^ d) = S / 2 ^ d + h * d := by
  obtain ⟨hc, hct⟩ := sumDepth_pow d
  have hp : (0 : ℝ) < 2 ^ d := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold bcomplete bT
    rw [leaves_completeTree _ Nat.one_le_two_pow, hc]
    push_cast
    field_simp
  · unfold bct bT
    rw [leaves_ctTree _ Nat.one_le_two_pow, hct]
    push_cast
    field_simp
  · unfold cpad
    rw [Nat.clog_pow 2 d (by norm_num)]
    push_cast
    ring

end BTree

end LeanBatching
