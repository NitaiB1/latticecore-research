# Referee report: exact failure range of `thm:batch` (ref11)

Date: 9 December 2026. Referee: an independent AI agent (not the author of the change). Read-only review apart from this file and a gitignored scratch file.

Scope: the change set described as uncommitted at the start of the review. During the review it was committed as `b2663bb` ("Lean: exact failure range of thm:batch; paper 1 scope and FIPS 206 caption"), and the top-level `README.md` change went in as `911075b`. The content reviewed is the same as those commits (HEAD `911075b`, working tree clean).

## Verdict

**Accept, with two should-fix README corrections.** `nopt_not_mem_floor_ceil_iff` states exactly the last sentence of Theorem `thm:batch`. The other three theorems are correct and either equivalent to a direction of it or stronger. The hypotheses can all hold at once. All five new declarations elaborate and depend only on `propext`, `Classical.choice` and `Quot.sound`. The paper's scope statement is accurate and complete after the change, and the FIPS 206 caption matches Section 2. The problems are stale text in `lean-batching/README.md` (and in `HANDOFF.md`, which this change did not touch).

## 1. Statement against the paper

Paper (`paper/main.tex` l.147–148): "Without $r>1$, (ii) can fail: for $0<r\le1$ it fails exactly when $r\le1/(2\ln2)\approx0.721$." Section 4 fixes $S>0$, $h>0$, $r=S/h$, $x^\star=r\ln2$ and $\nopt=2^{k^\star}$. Clause (ii) is $\nopt\in\{2^{\lfloor\log_2x^\star\rfloor},2^{\lceil\log_2x^\star\rceil}\}$.

Lean definitions: `xstar S h = S / h * Real.log 2` (`Relaxation.lean` l.20); `kstarR S h = (Int.clog 2 (S/h) - 1).toNat`, which `kstarR_eq_max_ceil_logb` shows equals $\max\{0,\lceil\log_2 r\rceil-1\}$ for $r\ge0$; `nopt S h = 2 ^ kstarR S h` (`RealOptimum.lean` l.35, l.42).

| Clause | Lean (`nopt_not_mem_floor_ceil_iff`) | Match |
|---|---|---|
| $0<r$ | `hS : 0 < S`, `hh : 0 < h` (the paper's standing assumptions $S,h>0$) | equivalent; `nopt` and `xstar` depend only on `S / h` |
| $r\le1$ | `hr : S / h ≤ 1` | equivalent |
| "(ii) fails" | `(nopt S h : ℝ) ∉ ({2 ^ ⌊logb 2 (xstar S h)⌋, 2 ^ ⌈logb 2 (xstar S h)⌉} : Set ℝ)` | equivalent; integer powers, `Int.floor`/`Int.ceil`, base-2 log of `xstar > 0` |
| "exactly when $r\le1/(2\ln2)$" | `↔ S / h ≤ 1 / (2 * Real.log 2)` (natural log) | equivalent |
| "can fail" (existence) | follows, e.g. at $r=0.6$ (scratch, below) or from `nopt_not_mem_floor_ceil` at $r\le1/2$ | implied |
| "$\approx0.721$" | not stated | numerical; covered by "numerical values in the text" in the Not-mechanised list |

The set expression is character-for-character the same in all six theorems that use it (`nopt_mem_floor_ceil`, `nopt_not_mem_floor_ceil` and the four new ones; 6 matches by grep). The scratch file also type-checks the new iff and the old `nopt_mem_floor_ceil` against one shared abbreviation of the set.

Other theorems:
- `nopt_not_mem_floor_ceil_of_le` (`0<S`, `0<h`, `r ≤ 1/(2 ln 2)` ⟹ (ii) fails) is the `.mpr` direction with `r ≤ 1` derived from `one_div_two_log_two_lt_one`. Equivalent to that direction.
- `nopt_mem_floor_ceil_of_gt` (`r > 1/(2 ln 2)` ⟹ (ii) holds) is the contrapositive of `.mp` extended to $r>1$ through `nopt_mem_floor_ceil`. **Stronger** than the paper's last sentence. Its `hS` is implied by `hh` and `hr`, so it is redundant but harmless.
- `nopt_mem_floor_ceil_iff` ($r>0$: (ii) ⟺ $r>1/(2\ln2)$) combines (ii) for $r>1$ with the last sentence. **Stronger** than the last sentence, and a correct one-line summary of the whole location clause.
- `one_div_two_log_two_lt_one`: $1/(2\ln2)<1$. Correct.

The docstrings are accurate. The parenthetical in the iff's docstring matches Step 3 of the paper's proof: for $r\le1$, $\lfloor\log_2x^\star\rfloor\le-1$; $1$ is in the set iff $\lceil\log_2x^\star\rceil=0$ iff $x^\star>1/2$; at $x^\star=1/2$ the ceiling is $-1$. The module header lists the four theorems under "last sentence".

Vacuity: the hypotheses `hS`, `hh`, `hr` hold together, e.g. at $S=h=1$. All four theorems were applied to concrete values below.

## 2. Spot checks (scratch file, elaborated with `leancheck`, rc 0, no errors or warnings)

`lean-batching/drafts/scratch_ref11_failrange.lean` (gitignored). In each case $h=1$:

| $r$ | Expected | Via the new theorems | Independent direct computation |
|---|---|---|---|
| 0.6 | fails | `nopt_not_mem_floor_ceil_of_le`, and `(…_iff …).mpr`, with $0.6\le1/(2\ln2)$ from `Real.log_two_lt_d9`/`log_two_gt_d9` | `⌈logb 2 (xstar (3/5) 1)⌉ = -1` proved, so the set is $\{1/4,1/2\}$ |
| 0.75 | holds | `nopt_mem_floor_ceil_of_gt`; also `¬(… ∉ …)` from the iff | `⌈logb 2 (xstar (3/4) 1)⌉ = 0` and `nopt (3/4) 1 = 1` proved |
| $1/(2\ln2)$ | fails (boundary) | `nopt_not_mem_floor_ceil_of_le` with equality | `xstar = 1/2` and `⌈logb 2 (xstar …)⌉ = -1` proved |
| 1 | holds | `nopt_mem_floor_ceil_of_gt` and `(nopt_mem_floor_ceil_iff …).mpr`, via `one_div_two_log_two_lt_one` | `⌈logb 2 (xstar 1 1)⌉ = 0` proved |

The scratch file also derives the paper's sentence in its own quantifier form and the existence claim ("can fail") from the Lean theorems.

## 3. Axioms and counts

- `#print axioms` in the scratch file: all five names depend on `[propext, Classical.choice, Quot.sound]`.
- `LeanBatching/RealOptimum.lean` elaborates from source with `leancheck` (rc 0, no output), so the result does not depend only on a possibly stale olean.
- Full `scripts/PrintAxioms.lean` with `leancheck`: rc 0, 441 "depends on axioms" lines, all subsets of the three allowed axioms (424 use all three, 13 `[propext, Quot.sound]`, 4 `[propext]`).
- Each of the five new names appears exactly once in `scripts/PrintAxioms.lean`. No duplicate lines. 441 `#print axioms` lines in total.
- Declaration count (comment-aware parse of `theorem`/`lemma`, namespace-qualified): 443 in the library. The 441 listed ones plus the 2 unlisted `Batching.lean` helpers `nat_le_two_pow_sub_one` and `two_mul_sub_le`, both used in `pow_opt` (l.85, l.101). Every name in `PrintAxioms.lean` resolves to a library declaration.
- Per-file listed counts: Batching 7, Optimum 23, Relaxation 17, Corollary 21, RealOptimum 59, CostModel 38, DualCost 12, Trees 49, Unpadded 61, Delay 28, Timer 34, PoissonProcess 92. Sum 441. These match the README table and its "Total: 441" line.
- CI: run 48262601663 (push of `911075b`, which contains `b2663bb`) succeeded. The lean-batching job ended `check_axioms: OK, 441 theorems use only ['Classical.choice', 'Quot.sound', 'propext']`. The PR run 48262614019 was still in progress when this report was written.

## 4. Paper 1 text

- **Machine-checked paragraph (l.431):** "For the last sentence of Theorem thm:batch it checks the exact range: for $0<r\le1$, (ii) fails exactly when $r\le1/(2\ln2)$ (`nopt_not_mem_floor_ceil_iff`)." Accurate, as shown in §1.
- **Not-mechanised sentence (l.435) and the `tab:lean` Not-mechanised line (l.481):** the failure range is gone from both. Nothing that is now checked is still listed. Nothing is claimed as checked that is not: the "≈0.721" decimal falls under "numerical values in the text". The `tab:lean` Thm 1 row (l.465) adds `nopt_not_mem_floor_ceil_iff`. The PDF (`paper/main.pdf`) matches the source (checked with `pdftotext`).
- **No other stale claim in the paper:** a grep for "failure range", "$r\le1/2$" and "on paper only" finds nothing else in `main.tex`. The abstract makes no Lean claim.
- **FIPS 206:** the caption ("FN-DSA, to be specified in FIPS 206, not yet published") matches Section 2 (l.83: "It is to be specified in FIPS 206, which had not been published, even as a draft, when we last checked (December 2026)"), as do `params.py` and `case_study.py`. `generated/tab_sizes.tex` is the string the script produces. No "draft FIPS 206" remains in `paper/`. A quick web search found no published initial public draft; the most recent source it returned is from 2025, which is consistent with the paper's claim but does not prove it.
- **`research/paper1-corrections.md` new entry:** correct in substance, with the wording nits in F4.

## Findings

| ID | Severity | Location | Problem | Fix |
|---|---|---|---|---|
| F1 | should-fix | `lean-batching/README.md` l.148 (Axiom check) | Still says "436 at the time of writing (7 + 23 + 17 + 21 + **54** + 38 + …)". The change reordered the summands to the table order but did not update the RealOptimum count or the total. | "441 at the time of writing (7 + 23 + 17 + 21 + 59 + 38 + 12 + 49 + 61 + 28 + 34 + 92, …)". |
| F2 | should-fix | `lean-batching/README.md` l.3 (Status) | "Run 48239168158 … ended `check_axioms: OK, 436 theorems …`; the Lean sources have not changed since commit `840cb05`." Since `b2663bb` this is false: `RealOptimum.lean` changed, and the gate is 441. The referee list also does not cover the new theorems. | Cite run 48262601663 (push of `911075b`): "`check_axioms: OK, 441 theorems …`; the Lean sources have not changed since `b2663bb`". Add `failrange-referee.md` to the referee list. |
| F3 | should-fix (outside this change) | `HANDOFF.md` l.27, 51, 160 (gate 436); l.162, 215, 376 (exact failure range "not mechanised" / "r ≤ 1/2 only"); l.259 (item C still open) | Contradicts the paper and the Lean code now. l.162 says "Not mechanised, as the paper says: the exact failure range …". The README describes `HANDOFF.md` as part of the release. Corrections item N22 tracks only the counts. | Update the gate to 441. Drop the failure range from the not-mechanised lists and from the `thm:batch` row (add `nopt_not_mem_floor_ceil_iff`). Tick item C, including the `tab_sizes` caption part. |
| F4 | nit | `research/paper1-corrections.md` l.72 | (a) "the `tab:lean` row of Thm 1 … no longer list[s] the exact failure range": that row never listed it; it *gains* `nopt_not_mem_floor_ceil_iff`. The Machine-checked paragraph now *states* that the range is checked, which "no longer list" understates. (b) "its two directions": `_of_gt` holds for all $r>1/(2\ln2)$, so it is stronger than a direction of the iff. (c) The entry names four declarations, but 436 → 441 counts five (`one_div_two_log_two_lt_one`). (d) l.39 still reads as current ("now say that Lean checks only r ≤ 1/2"). | Reword: "the Machine-checked paragraph now states the exact range; the Not-mechanised sentence and the table's Not-mechanised line drop it; the Thm 1 row adds `nopt_not_mem_floor_ceil_iff`". Say "`_of_le` (the failure direction) and `_of_gt` (holding for all r > 1/(2 ln 2))". Name the helper lemma. Append "(superseded by the go-public entry below)" to l.39. |
| F5 | nit (pre-existing) | `paper/main.tex` l.481 vs l.435 | The table's Not-mechanised line omits "the work clauses of R1 and R3" and "the storage formula", which the l.435 sentence lists. | Add them to the table line, or add "see Section 6" to it. |
| F6 | nit (optional) | `RealOptimum.lean` l.555; header l.10–15 | `nopt_mem_floor_ceil_of_gt` takes a redundant `hS` (implied by `hh` and `hr`). The header does not list `nopt_not_mem_floor_ceil` (pre-existing) or `one_div_two_log_two_lt_one`. | Optional: drop `hS` (or leave it for uniformity), and list the two names in the header. |
| F7 | nit (optional) | `paper/main.tex` l.148, "$\approx0.721$" | Not mechanised. It is covered by "numerical values", but it is the only unchecked part of the sentence now advertised as checked. | Optional: a two-line lemma `0.7213 < 1/(2*log 2) ∧ 1/(2*log 2) < 0.7214` from `Real.log_two_gt_d9`/`log_two_lt_d9` (the scratch file shows these bounds suffice for 0.6 and 0.75). |
| F8 | nit (pre-existing) | `paper/main.tex` l.435, end | "continuous integration repeats the build and this check on every push that changes either project": the workflow also runs on pull requests (paper 2 already says "push and pull request", ref10 N9). | "on every push or pull request that changes either project". |

## What I ran

- `git status`, `git diff`, `git log`, `git show --stat b2663bb 911075b 640eae5`, `git grep` (read-only).
- Read `paper/main.tex` (l.83, l.100–175, l.423–490), `RealOptimum.lean` (l.1–80, l.200–250, l.400–580), `Relaxation.lean` definitions, `lean-batching/README.md`, `PrintAxioms.lean`, `research/paper1-corrections.md`, `paper/scripts/params.py`, `case_study.py`, `generated/tab_sizes.tex`, `.github/workflows/lean.yml`, and the relevant `HANDOFF.md` lines.
- `leancheck … drafts/scratch_ref11_failrange.lean`: rc 0. `#check` of the four statements, the spot checks in §2, and `#print axioms` on the five names.
- `leancheck … LeanBatching/RealOptimum.lean`: rc 0, no output.
- `leancheck … scripts/PrintAxioms.lean`: rc 0, 441 lines, only allowed axioms.
- A Python script (`python3 -I`, in `/tmp`) that counts declarations per file with comments stripped and checks them against `PrintAxioms.lean`.
- `pdftotext paper/main.pdf` and grep, to confirm the PDF reflects the source.
- `gh run list` and `gh run view 48262601663 --log` (read-only) for the CI result.
- One web search on the publication status of FIPS 206.
