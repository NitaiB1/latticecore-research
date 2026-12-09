/-
  Padded-tree Merkle batching: exact optimum (Theorem `thm:batch` of the paper, padded case).

  Per-record cost of a batch of n records under one signature of S bytes, with
  hash length h and every authentication path padded to ⌈log₂ n⌉:
      c(n) = S / n + h · ⌈log₂ n⌉.
  All quantities are natural numbers; the cost is computed exactly in ℚ
  (no real numbers, no floating point). ⌈log₂ n⌉ is Mathlib's `Nat.clog 2 n`.

  STATUS: compiles with Lean v4.34.1 and the pinned Mathlib (same toolchain
  and Mathlib revision as anthropics/formal-math/lattices). No proof holes;
  `scripts/check_axioms.py` allows only the axioms propext, Classical.choice
  and Quot.sound.

  The rest of Theorem `thm:batch` (strictness, uniqueness, the exact set of minimisers,
  `k*`) is in `Optimum.lean`; Proposition `prop:smooth` and the location clause are in
  `Relaxation.lean`; Corollary `cor:bounds` is in `Corollary.lean`.
-/
import Mathlib

namespace LeanBatching

/-- Per-record cost `S / n + h * ⌈log₂ n⌉`, exactly, in `ℚ`. -/
def cost (S h n : ℕ) : ℚ := (S : ℚ) / n + h * (Nat.clog 2 n : ℚ)

/-- Cost of a power of two, `S / 2^j + h * j`. -/
lemma cost_pow (S h j : ℕ) : cost S h (2 ^ j) = (S : ℚ) / 2 ^ j + h * j := by
  unfold cost
  rw [Nat.clog_pow 2 j (by norm_num)]
  push_cast
  ring

/-- Step 1: within an octave the right end wins. For `n ≥ 1` with
`j = ⌈log₂ n⌉`, `cost (2^j) ≤ cost n`, because `n ≤ 2^j` and both have the
same padded depth. -/
lemma cost_pow_clog_le (S h n : ℕ) (hn : 1 ≤ n) :
    cost S h (2 ^ Nat.clog 2 n) ≤ cost S h n := by
  rw [cost_pow]
  unfold cost
  have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hle' : (n : ℚ) ≤ (2 : ℚ) ^ Nat.clog 2 n := by exact_mod_cast hle
  have hdiv : (S : ℚ) / 2 ^ Nat.clog 2 n ≤ (S : ℚ) / n :=
    div_le_div_of_nonneg_left (by positivity) hnq hle'
  linarith

/-- `d ≤ 2^d - 1` for every `d ≥ 0`, in `ℚ`. -/
lemma nat_le_two_pow_sub_one (d : ℕ) : (d : ℚ) ≤ (2 : ℚ) ^ d - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : (1 : ℚ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith

/-- `2 * (1 - 2^(-d)) ≤ d` for `d ≥ 1`, written without negative powers:
`2 * (2^d - 1) ≤ d * 2^d`. -/
lemma two_mul_sub_le (d : ℕ) (hd : 1 ≤ d) :
    2 * ((2 : ℚ) ^ d - 1) ≤ d * 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have h1 : (2 : ℚ) ≤ 2 ^ d := by
      calc (2 : ℚ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
    push_cast
    rw [pow_succ]
    nlinarith

/-- Step 2: among powers of two, `2^k` is optimal when
`2^k * h < S ≤ 2^(k+1) * h`, i.e. `S/(2h) ≤ 2^k < S/h`. -/
lemma pow_opt (S h k j : ℕ) (hlo : 2 ^ k * h < S) (hhi : S ≤ 2 ^ (k + 1) * h) :
    cost S h (2 ^ k) ≤ cost S h (2 ^ j) := by
  rw [cost_pow, cost_pow]
  have hS_lo : (2 : ℚ) ^ k * h < S := by exact_mod_cast hlo
  have hS_hi : (S : ℚ) ≤ 2 ^ (k + 1) * h := by exact_mod_cast hhi
  have hk : (0 : ℚ) < 2 ^ k := by positivity
  rcases le_or_gt k j with hkj | hjk
  · -- j = k + d, d ≥ 0: S/2^k - S/2^j = (S/2^j)(2^d - 1) ≤ 2h(2^d-1)/2^d ≤ h d
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · subst hd0; simp
    have hd : 1 ≤ d := hdpos
    have key := two_mul_sub_le d hd
    have hpd : (0 : ℚ) < 2 ^ d := by positivity
    have hh : (0 : ℚ) ≤ h := by positivity
    rw [pow_add]
    push_cast
    -- reduce to: S (2^d - 1) ≤ h d 2^k 2^d
    have hS0 : (0 : ℚ) ≤ S := by positivity
    rw [div_add' _ _ _ (by positivity), div_add' _ _ _ (by positivity),
      div_le_div_iff₀ hk (by positivity)]
    have hS2 : (S : ℚ) ≤ 2 * 2 ^ k * h := by rw [pow_succ] at hS_hi; linarith
    have hsub : (0 : ℚ) ≤ 2 ^ d - 1 := by linarith [one_le_pow₀ (M₀ := ℚ) (by norm_num : (1:ℚ) ≤ 2) (n := d)]
    nlinarith [mul_le_mul_of_nonneg_right hS2 hsub, mul_le_mul_of_nonneg_left key (by positivity : (0:ℚ) ≤ 2 ^ k * h)]
  · -- k = j + d, d ≥ 1: h d ≤ h (2^d - 1) < S (2^d - 1)/2^k = S/2^j - S/2^k
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hjk
    have hkd : k = j + (d + 1) := by omega
    subst hkd
    have key := nat_le_two_pow_sub_one (d + 1)
    push_cast at key
    have hpj : (0 : ℚ) < 2 ^ j := by positivity
    have hh : (0 : ℚ) ≤ h := by positivity
    rw [pow_add] at hS_lo ⊢
    push_cast
    rw [div_add' _ _ _ (by positivity), div_add' _ _ _ (by positivity),
      div_le_div_iff₀ (by positivity) hpj]
    have hd0 : (0 : ℚ) ≤ d := by positivity
    have hsub : (0 : ℚ) ≤ 2 ^ (d + 1) - 1 := by linarith
    -- 2^j 2^(d+1) h (d+1) ≤ 2^j 2^(d+1) h (2^(d+1) - 1) ≤ S (2^(d+1) - 1)
    have h3 : (2 : ℚ) ^ j * 2 ^ (d + 1) * h * ((d : ℚ) + 1) ≤ S * (2 ^ (d + 1) - 1) := by
      nlinarith [mul_le_mul_of_nonneg_right hS_lo.le hsub,
        mul_le_mul_of_nonneg_left key (by positivity : (0 : ℚ) ≤ 2 ^ j * 2 ^ (d + 1) * h)]
    nlinarith [mul_le_mul_of_nonneg_left h3 hpj.le]

/-- **Theorem (padded batching optimum).** If `2^k * h < S ≤ 2^(k+1) * h`
(equivalently `S/(2h) ≤ 2^k < S/h`), then the batch size `2^k` minimises the
per-record cost over every batch size `n ≥ 1`. -/
theorem batching_optimum (S h k : ℕ) (hlo : 2 ^ k * h < S) (hhi : S ≤ 2 ^ (k + 1) * h)
    (n : ℕ) (hn : 1 ≤ n) : cost S h (2 ^ k) ≤ cost S h n :=
  (pow_opt S h k (Nat.clog 2 n) hlo hhi).trans (cost_pow_clog_le S h n hn)

/-- **Small signatures.** If `S ≤ 2h`, no batching (`n = 1`) is optimal. -/
theorem no_batching_optimal (S h : ℕ) (hS : S ≤ 2 * h) (n : ℕ) (hn : 1 ≤ n) :
    cost S h 1 ≤ cost S h n := by
  rcases Nat.lt_or_ge (2 ^ 0 * h) S with hlt | hge
  · have := batching_optimum S h 0 hlt (by simpa using hS) n hn
    simpa using this
  · -- S ≤ h: for j ≥ 0, S - S/2^j ≤ S ≤ h ≤ h j when j ≥ 1
    have h1 := cost_pow_clog_le S h n hn
    refine le_trans ?_ h1
    rw [show (1 : ℕ) = 2 ^ 0 by rfl, cost_pow, cost_pow]
    have hS' : (S : ℚ) ≤ h := by exact_mod_cast (by simpa using hge : S ≤ h)
    rcases Nat.eq_zero_or_pos (Nat.clog 2 n) with h0 | hpos
    · simp [h0]
    · have hj : (1 : ℚ) ≤ Nat.clog 2 n := by exact_mod_cast hpos
      have hS0 : (0 : ℚ) ≤ (S : ℚ) / 2 ^ Nat.clog 2 n := by positivity
      simp
      nlinarith

/-- **Dual anchoring (corollary).** Signing the same Merkle root with two
schemes of sizes `S₁`, `S₂` costs `(S₁ + S₂)/n + h⌈log₂ n⌉` per record, so the
theorem applies with `S = S₁ + S₂`: the shared path is paid once. -/
theorem dual_anchor_optimum (S₁ S₂ h k : ℕ) (hlo : 2 ^ k * h < S₁ + S₂)
    (hhi : S₁ + S₂ ≤ 2 ^ (k + 1) * h) (n : ℕ) (hn : 1 ≤ n) :
    cost (S₁ + S₂) h (2 ^ k) ≤ cost (S₁ + S₂) h n :=
  batching_optimum (S₁ + S₂) h k hlo hhi n hn

/-- Dual anchoring never costs more than anchoring each scheme in its own tree
with the same batch size: the path term is shared. -/
theorem dual_anchor_le_separate (S₁ S₂ h n : ℕ) :
    cost (S₁ + S₂) h n ≤ cost S₁ h n + cost S₂ h n := by
  unfold cost
  push_cast
  have : (0 : ℚ) ≤ h * (Nat.clog 2 n : ℚ) := by positivity
  rw [add_div]
  linarith

end LeanBatching
