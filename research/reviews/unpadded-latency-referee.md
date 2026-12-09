# Referee report (ref3): `lean-batching/LeanBatching/Unpadded.lean` (thm:unpadded (b)-(d), thm:latency (a)-(b))

Referee: ref3, independent and adversarial, 9 December 2026. I did not write the file and edited no library file.

Scope: `Unpadded.lean` (61 theorems/lemmas) against `paper/main.tex` lines 168-216: thm:unpadded (b), (c) and (d) with their proof, thm:latency (a) and (b) with their proof, the remark on RFC 6962 trees and N = 17, and the N = 5 example. The dependencies `RealOptimum.lean` and `Trees.lean` were refereed in `research/reviews/lean-batching-wave1-referee.md`. I re-read the definitions this file uses: `costR`, `kstarR`, `nopt`, `Fopt`, `IsMinimiserR`, `bT`, `bcomplete`, `bct`, `cpad`, `completeTree`, `ctTree` and `ctSplit`.

What I ran:
- `leancheck lean-batching LeanBatching/Unpadded.lean`: exit 0, no output (no errors, no warnings). `grep` finds no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `unsafe`, `opaque` or `set_option`. The olean (02:05:46) is newer than the source (01:59:09).
- `leancheck lean-batching drafts/scratch_ref3.lean`: 0 errors. The only warnings are deprecation warnings in my own scratch code. This file holds every spot check in sections 3 and 4.
- `python3 -I /tmp/ref3py/check.py`: an independent brute force with exact rationals. It has its own complete-tree and RFC 6962 implementations and does not use the Lean definitions. It covers 343 values of r, including r ≤ 0, r ≤ 1, r = 2^j and 2^j ± 0.001 for j ≤ 8, r = k/8 up to 40, and r = 3373/32. For each r it takes every N ≤ 2·n_opt + 5 and checks every clause of thm:unpadded (b)-(d) and thm:latency (a)-(b) against the Lean closed forms. Result: **0 mismatches**.
- Every one of the 61 theorem names in `Unpadded.lean` appears in `scripts/PrintAxioms.lean`.

## 1. Findings

| ID | Severity | Location | Finding | Suggested fix |
|---|---|---|---|---|
| U1 | should-fix (docs) | `lean-batching/README.md:114`; `paper/main.tex:425`; `research/paper1-corrections.md` ("Machine-checked paragraph" item) | README line 114 still lists "the unpadded (complete) and RFC 6962 trees (Theorem `thm:unpadded`), the latency-constrained result" under **Not formalised**. main.tex:425 still says "The other results are not formalised". Both are now false: `Unpadded.lean` proves thm:unpadded (b)-(d) and thm:latency (a)-(b). | Add to the planned rewrite of the Machine-checked paragraph: "Theorem thm:unpadded (all parts) and Theorem thm:latency (both parts) are formalised for real S, h > 0." Add a README table for `Unpadded.lean`, for example from its header list of main results. Keep the numerical claims of the Example and of the N = 17 remark under "Not formalised" unless U3 is done. |
| U2 | should-fix (corrections log) | `research/paper1-corrections.md` last item ("Trees.lean header wording (F3)"); wave-1 F3 | Wave-1 F3 proposed rewording the `Trees.lean` header to "Parts (b)-(d) are NOT formalised". Applied now, that wording would be false. The current header ("part (a), plus the tree facts that parts (b)-(d) need") is accurate again. | Change the log item to: "Trees.lean header: add 'parts (b)-(d) are proved in `Unpadded.lean`'." Drop the "NOT formalised" wording. |
| U3 | nit | `Unpadded.lean` §"Non-vacuity" | The library checks only the minimiser *sets* for N = 5. It does not check the Example's numbers (168.65 > 32, c(5) = 770.6, c(4) = 907.25, b(5) = 751.4, b_CT(5) = 757.8). It does not check the remark after thm:latency either, which is a mathematical claim: for LC-H1 and N = 17 the RFC 6962 optimum is n = 16 (338.8 B), not 17 (350.9 B). I proved all of these in scratch (§3). | Optional: move `ex_gap`, `c5`, `c4`, `b5`, `ctSplit5`, `ctTree5`, `sd5`, `bct5`, `ctSplit17`, `ctTree17`, `sd17`, `bct16`, `bct17`, `bct16_eq_b16`, `ct17_opt` and `ct17_not_N` from `drafts/scratch_ref3.lean` into an examples section. `ct17_opt` is about 25 lines. It uses b_CT ≥ b > b(16) = b_CT(16) on {1..15} (from `bcomplete_strictAntiOn_Icc_nopt` with n_opt = 64), plus one exact computation at 17. |
| U4 | nit | `latency_a_ge` | thm:latency (b) has an explicit form (`latency_b_ge_explicit`), but (a) is stated only through `IsMinimiserR` ("the minimisers of thm:batch"). That matches the paper word for word, so nothing is wrong. Composing with `minimisersR_eq` gives the explicit set, as I did in scratch for N = 64. | Optional: add `latency_a_ge_explicit`: `= (if r = 2^{k*+1} then {n_opt, 2^{k*+1}} else {n_opt}) ∩ Iic N`. |
| U5 | nit | proof of (b,c): "…and otherwise increases strictly" | Only the step form is proved (`bcomplete_lt_succ_of_nopt_le`, with the tie exception as a hypothesis). There is no `StrictMonoOn (Ici …)` statement. This is a proof claim, not a theorem clause, and the step form is enough for every clause. | Optional. |
| U6 | nit (paper wording) | main.tex thm:unpadded preamble and (d) | The theorem opens with "Let d = ⌈log₂ n⌉", but (d) quantifies d freely ("if 2^d > r and 2^{d−1} < n < 2^d"), and the (b,c) proof reuses d as a block index. The two readings agree, because the hypotheses of (d) force d = ⌈log₂ n⌉. Lean (`unpadded_d`) takes d free, which is equivalent. | Optional: "(d) … if 2^d > r and 2^{d−1} < n < 2^d (so d = ⌈log₂ n⌉), then b(n) < b(2^d) = c(2^d)." |
| U7 | info | thm:unpadded (b), b_CT | The paper says only that min b_CT = c(n_opt), attained at n_opt, and Lean proves exactly that. Warning for anyone tempted to strengthen it: in the tie case, b_CT can have minimisers other than those of c. For S = 128, h = 32 (r = 4), b_CT(3) = (128 + 32·5)/3 = 96 = min (Python). In the non-tie case n_opt is the unique minimiser of b_CT, because b_CT ≥ b > b(n_opt) elsewhere, but that is not claimed. | Do not add a uniqueness claim for b_CT in the tie case. |
| U8 | info | d = 0 and N = 0 edge cases | At d = 0, `2^(d−1)` is truncated to 1 in ℕ. The block facts then hold on Icc 1 1 = {1}, and `unpadded_d` is vacuous (1 < n < 1). This matches the paper's d = 0 block (1/2, 1] ∩ ℤ = {1}. Junk values are `costR S h 0 = 0`, `bcomplete S h 0 = bct S h 0 = S` and `Nat.log 2 0 = 0`. All of them are excluded: `IsGlobalMin`, `IsMinUpTo` and the `IsLeast` value sets all require 1 ≤ n and 1 ≤ m, and every latency theorem with N < n_opt takes `1 ≤ N`. | None. |

**No blockers.** I found no Lean statement that is false to the paper, weaker than it without disclosure, vacuous, or true only because of a junk value. Every hypothesis matches a paper hypothesis (S > 0, h > 0, N ≥ 1) or is weaker than one.

## 2. Clause-by-clause map

E = equivalent, S = stronger than the paper, W = weaker.

| Paper clause (main.tex) | Lean | Verdict |
|---|---|---|
| (b) min_n b = min_n b_CT = min_n c = c(n_opt) | `unpadded_b`: three `IsLeast` facts over n ≥ 1 with the common value `Fopt S h = costR S h (nopt S h)` | E (S, h > 0, as in the paper) |
| (b) "attained at n = n_opt" (all three) | `unpadded_b`, last three conjuncts: `bcomplete`, `bct` and `costR` at `nopt` equal `Fopt`; `unpadded_b_attained` (`IsGlobalMin` for all three) | E. b_CT is genuinely covered: `bct` is `bT` of `ctTree`, and the bound comes from `bcomplete_le_bct` together with `bct_nopt` |
| (c) generic case: minimisers = {n_opt} if r ≠ 2^j for all j ≥ 1 | `minimisersB_of_not_pow` | S (needs only h > 0; S may be ≤ 0) |
| (c) exceptional case: r = 2^j, j ≥ 1 ⇒ exactly the integers in [2^{j−1}, 2^j] | `minimisersB_of_pow` (j : ℕ, 1 ≤ j, same as j ∈ ℤ, j ≥ 1) | S (h > 0 only) |
| (c) "except when" read as iff | `minimiserB_unique_iff` | S |
| (c) in k* form | `isGlobalMin_bcomplete_iff`, `minimisersB_eq` | E (reformulation) |
| (b,c) proof: r ≤ 1 ⇒ minimiser n = 1 | `minimisersB_of_le_one` | E |
| (b,c) proof: on block d, b is strictly decreasing / constant / strictly increasing if 2^d <, =, > r | `bcomplete_block_strictAntiOn`, `bcomplete_block_const`, `bcomplete_block_strictMonoOn` | S (closed block [2^{d−1}, 2^d]; the paper uses (2^{d−1}, 2^d]) |
| (b,c) proof: block formula, consecutive blocks join continuously | `bcomplete_block` (closed block), `bcomplete_succ_sub` | E |
| (b,c) proof: b strictly decreasing on {1..n_opt} | `bcomplete_strictAntiOn_Icc_nopt` | S (h > 0 only) |
| (b,c) proof: constant on [2^{k*}, 2^{k*+1}] in the tie case; otherwise strictly increasing | `bcomplete_succ_eq_of_tie`, `bcomplete_lt_succ_of_nopt_le`, `bcomplete_le_succ_of_nopt_le` | E (step form, U5) |
| (b,c) proof: c(n_opt) = min b ≤ min b_CT ≤ b_CT(n_opt) = c(n_opt) | `bcomplete_nopt`, `bct_nopt`, `bcomplete_le_bct` | E |
| (d) 2^d > r, 2^{d−1} < n < 2^d ⇒ b(n) < b(2^d) = c(2^d) | `unpadded_d` | S (h > 0 only) |
| latency (a): N ≥ n_opt ⇒ minimisers = those of thm:batch that are ≤ N | `latency_a_ge` | E |
| latency (a): N = 2^a < n_opt ⇒ N is the unique minimiser | `latency_a_pow` | E |
| latency (a): N < n_opt, not a power of two, a = ⌊log₂ N⌋ ⇒ every minimiser is in {2^a, N} | `latency_a_subset` (`Nat.log 2 N`) | E |
| … N is the unique minimiser iff S(2^{−a} − N^{−1}) > h | `latency_a_N_unique_iff` | E |
| … 2^a is the unique minimiser iff the reverse strict inequality holds | `latency_a_pow_unique_iff` | E |
| … both are minimisers under equality | `latency_a_both_iff` (set = {2^a, N} ⇔ equality) | E (also gives "only these two") |
| latency (a) proof: c(N) − c(2^a) = h − S(2^{−a} − N^{−1}) | `costR_N_sub_pow` | E |
| latency (b): N < n_opt ⇒ N is the unique minimiser of b over {1..N} | `latency_b_lt` (1 ≤ N) | S (h > 0 only) |
| latency (b): N ≥ n_opt ⇒ the minimisers of (c) that are ≤ N | `latency_b_ge`, `latency_b_ge_explicit` | S (h > 0 only) |
| Example, padded trees: n = 5 is the constrained optimum | `latency_example_padded` | E (numbers only in scratch, U3) |
| Example, complete trees, N = 5 | `latency_example_complete` (5 is the unique minimiser of b) | E (b(5), b_CT(5) only in scratch, U3) |
| Remark: RFC 6962 optimum for N = 17 is 16, not 17 | — (scratch `ct17_opt`) | not in the library (U3) |

Definitions: `IsGlobalMin f n := 1 ≤ n ∧ ∀ m ≥ 1, f n ≤ f m` and `IsMinUpTo f N n := 1 ≤ n ∧ n ≤ N ∧ ∀ m, 1 ≤ m ≤ N → f n ≤ f m` are the paper's "minimiser over ℤ≥1" and "minimiser over {1,…,N}". `isGlobalMin_costR_iff` is `Iff.rfl`, and `cpad_eq_costR` is `rfl`, which also settles part of wave-1 F5.

## 3. Spot checks (all in `drafts/scratch_ref3.lean`, checked, 0 errors)

| Claim (paper) | Lean result (scratch name) | Python | Status |
|---|---|---|---|
| LC-H1: k* = 6, n_opt = 64 | `k3373`, `n3373` | 64 | ok |
| S(2^{−2} − 5^{−1}) = 168.65 > 32 | `ex_gap` (exact) | 168.65 | ok |
| c(5) = 770.6 B | `c5`: = 770.6 exactly | 770.6000 | ok |
| c(4) = 907.3 B | `c4`: = 907.25 exactly | 907.2500 | ok (rounded) |
| b(5) = 751.4 B | `b5`: = 751.4 exactly (complete-tree depths 3,3,2,2,2) | 751.4000 | ok |
| b_CT(5) = 757.8 B | `bct5`: = 757.8 exactly; `ctTree 5 = node2 (ctTree 4) leaf`, Σd_i = 13 (`sd5`) | 757.8000, depths (3,3,3,3,1) | ok |
| N = 17, RFC 6962: b_CT(16) = 338.8 B | `bct16`: = 338.8125 | 338.8125 | ok |
| N = 17, RFC 6962: b_CT(17) = 350.9 B | `bct17`: = 5965/17 (Σd_i = 81, `sd17`); `bct17_approx`: 350.88 < · < 350.89 | 350.8824 | ok |
| "the RFC 6962 optimum is n = 16, not 17" | `ct17_opt`: {n \| IsMinUpTo (bct 3373 32) 17 n} = {16}; `ct17_not_N` | argmin over 1..17 = [16]. For LC-H1, 17 is the **smallest** N at which latency (b) fails for b_CT | ok |
| (complete trees keep N = 17 optimal) | follows from `latency_b_lt` | b(17) = 330.18 < b(16) = 338.81 | consistent |
| 200 < 256, 2^8 > r ⇒ b(200) < b(256) = c(256) | instance of `unpadded_d` | — | ok |
| F = min = 15661/64 ≈ 244.7 | `Fopt_eq` + `k3373` | — | ok |
| `#eval` Σd_i for n = 1..17 | RFC 6962: [0,2,5,8,13,16,20,24,33,36,40,44,50,54,59,64,81]; complete: [0,2,5,8,12,16,20,24,29,34,39,44,49,54,59,64,70] | identical in the independent Python model | ok |

## 4. Edge cases (Lean instances in scratch, plus the Python grid)

| Case | Lean instance | Result |
|---|---|---|
| r ≤ 1 (S = 16, h = 32) | `minimisersB_of_le_one` | {1} |
| S < 0 (outside the paper; allowed by the Lean hypotheses) | `minimisersB_of_le_one` with S = −5, h = 1 | {1} (true, so the generalisation is sound) |
| r = 2 (Ed25519, S = 64, h = 32) | `setB64` via `minimisersB_of_pow`, j = 1 | Icc 1 2 = {1, 2}, which agrees with the thm:batch tie {1, 2} |
| r = 4, exact power of two (S = 128, h = 32) | `setB128` | Icc 2 4; b(3) = 96 = b(2) = b(4). The padded set is {2, 4} only, as expected |
| r = 3373/32, not a power of two | `not_pow3373`, `setB3373` | {64} |
| N = n_opt in the tie case (S = 128, h = 32, N = 2) | `latB_tie_N_eq_nopt` via `latency_b_ge_explicit` | {2} |
| n_opt < N < 2^{k*+1} in the tie case (N = 3) | `latB_tie_N3` | Icc 2 3 (two constrained minimisers) |
| N = n_opt, padded, no tie (LC-H1, N = 64) | `latency_a_ge` + `minimisersR_eq` | {64} |
| N = 1 < n_opt | `latency_b_lt`; `latency_a_pow` (a = 0) | {1} for both b and c |
| N = 4 = 2^2 < n_opt = 64 | `latency_a_pow` | {4} |
| latency (a), third case, "N alone" | `latency_example_padded` (LC-H1, N = 5) | {5} |
| latency (a), third case, "2^a alone" | `latA_pow_only` (S = 5, h = 1, N = 3, n_opt = 4: 5/6 < 1) | {2} |
| latency (a), third case, "both" | `latA_both` (S = 6, h = 1, N = 3, n_opt = 4: S(1/2 − 1/3) = 1 = h) | {2, 3} |

All three branches of the latency (a) trichotomy are therefore satisfiable, so none of the `NotPow` theorems is vacuous. The Python grid also covers r ∈ (1, 2), r = 2^j ± 0.001, and N up to 2·n_opt + 5 for every r. It found no mismatch.

## 5. Axioms

`#print axioms` in the scratch file, for `unpadded_b`, `unpadded_b_attained`, `isGlobalMin_bcomplete_iff`, `minimisersB_eq`, `minimisersB_of_pow`, `minimisersB_of_not_pow`, `minimisersB_of_le_one`, `minimiserB_unique_iff`, `bcomplete_strictAntiOn_Icc_nopt`, the three block facts, `unpadded_d`, `latency_a_ge`, `latency_a_pow`, `latency_a_subset`, `latency_a_N_unique_iff`, `latency_a_pow_unique_iff`, `latency_a_both_iff`, `latency_b_lt`, `latency_b_ge`, `latency_b_ge_explicit`, `latency_example_padded` and `latency_example_complete`. Each reports exactly `[propext, Classical.choice, Quot.sound]`, and there is no `sorryAx`. My scratch theorems `ct17_opt`, `bct5` and `latA_both` report the same three axioms.

## 6. Verdict

**Accept.** `Unpadded.lean` proves thm:unpadded (b), (c) and (d) and thm:latency (a) and (b) clause by clause. Each Lean statement is equivalent to the paper's clause or stronger (several need only h > 0, and the block facts hold on closed blocks). Part (b) covers b_CT (RFC 6962) as the paper claims, and "attained at n_opt" is proved for all three costs. The minimiser sets match an independent brute force over 343 values of r. All of the paper's numbers for N = 5 and the N = 17 RFC 6962 remark check exactly. There are no blockers. The two should-fix items are documentation (U1: README and main.tex:425 still say these results are not formalised; U2: do not apply wave-1 F3's "NOT formalised" wording). The rest are optional nits.
