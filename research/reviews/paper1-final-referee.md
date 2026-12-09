# Final referee report before posting: paper 1

**Paper:** "Amortising Lattice Authentication in Retail Payment Systems: A Cost Model, Exact Batching Optima, Hybrid Security, and Algorithm Diversity"

**Referee:** ref-final. I am an independent AI agent and did not write the paper, its scripts or its Lean code.

**Date:** 9 December 2026.

**Version reviewed:** `paper/main.tex` at HEAD `0659828` ("Papers 1 and 2 ready for release review"). This report covers the changes since the full referee report (`paper1-full-referee.md`, which reviewed commit `57f7662`): `git log 437d00a..HEAD -- paper` (five commits) and `research/paper1-corrections.md`. It then re-reviews the whole paper as for release.

**What I changed.** I made no git state changes. The only file I added to the repository is this report. The build changed tracked files only by timestamp, and I restored them; the details are under "What I ran" below. Scratch files went to a temporary folder outside the repository.

## 1. Verdict

**Minor fixes.** I found no mathematical error, no wrong number and no mismatch between a paper statement and the Lean declaration that Appendix A cites for it. The "Machine-checked results" paragraph says accurately what is and is not mechanised.

Three items must be settled before posting. None of them is an error in the mathematics.

- **F1.** The author must confirm the author-review sentence of the AI disclosure. It currently conflicts with the public `refs.bib` header about who checked the references.
- **F2.** Papers 1 and 2 describe the same Lean code differently: paper 1 says AI "assisted with" writing it, paper 2 says AI "wrote" it.
- **F3.** The repository tag `v1.0`, which both papers cite, cannot yet be cut cleanly. The release script's trace scan fails at HEAD because of paper 2's visible author to-do markers.

The remaining items are nits.

## 2. Findings

Severity:

- **blocker:** a claim would be false or materially misleading.
- **should-fix:** a careful referee or reader would object.
- **nit:** polish.

Line numbers refer to `paper/main.tex` unless stated.

| ID | Severity | Location | Problem | Exact fix |
|---|---|---|---|---|
| F1 | should-fix (blocker if not literally true) | AI disclosure, l. 440; `paper/refs.bib` l. 1–3 | **Author to confirm.** The sentence "The author reviewed the derivations, ran the verification scripts (…), checked every reference against its publisher or standards-body record, and takes responsibility for the content" is the author's own statement. I do not judge it, but it must be literally true when the paper is posted. It also conflicts with a public file: the `refs.bib` header says every entry "was checked … by AI agents" and points to the full referee report, and that report's §4 records an AI agent opening each source. | The author confirms each clause. If the author did not personally check every reference, replace that clause with "AI agents checked every reference against its publisher or standards-body record (`research/reviews/paper1-full-referee.md`, Section 4)", followed by whatever the author did. In any case, make the disclosure and the `refs.bib` header agree. |
| F2 | should-fix | AI disclosure, l. 440 (both "assisted with … writing the Lean formalisation" and "The Lean formalisation was written with AI assistance"); `paper2/main.tex` l. 443 | Paper 2's disclosure says AI agents "wrote the Lean formalisation" and drafted the text. `lean-records/` contains the Lean files of both papers, including paper 1's `Composite.lean` and `DualAnchorP1.lean`, so the two papers describe the same artefact with different degrees of AI authorship. A reader of both will notice. | Use one wording in both papers. If paper 2 is right, change paper 1's first sentence to: "AI agents wrote the Lean formalisation, the analysis and verification scripts and the prototype, drafted the text, and assisted with deriving and checking the proofs." Then change "The Lean formalisation was written with AI assistance and its proofs are checked by Lean" to "Lean checks its proofs". |
| F3 | should-fix (precondition for posting) | Data and code availability, l. 443 (`\artefactversion` = release `v1.0`); `release/make_release_tree.py` | The paper cites release `v1.0` of a repository that is "public from the date this paper is posted". No tag exists yet, which is expected. However, `python3 release/make_release_tree.py <dir> HEAD` currently exits non-zero: its trace scan finds paper 2's red author to-do macro at `paper2/main.tex` l. 52 and l. 445. The tree that would be tagged therefore still contains an unfinished author statement in paper 2. Separately, the working tree has an uncommitted edit to `release/make_release_tree.py`, which adds two review-only exemptions; it does not affect the paper 2 hits. | Complete or remove paper 2's to-do block and its macro, and commit or revert the script edit. Then regenerate the release tree from HEAD into an empty folder until it prints "trace scan: OK", create the public repository from that tree, tag it `v1.0` and push. Post only after these steps. The existing staging folder next to the repository is stale: it has `.lake/`, LaTeX build products and figure PDFs that differ from HEAD. Regenerate it instead of reusing it. |
| F4 | nit | `\date`, l. 51 | "(third revision)" refers to private drafts. It means nothing to a reader of the first public posting, and ePrint numbers revisions itself. | Use `\date{Version of 9 December 2026}`. |
| F5 | nit | `tab:lean`, l. 465 and l. 479 | **Thm. 1 row.** The listed theorems are stated in terms of Lean's `kstarR`, which is defined through `Int.clog`. The lemma showing that it equals the paper's max{0, ⌈log₂ r⌉ − 1}, `kstarR_eq_max_ceil_logb`, is not listed. **Prop. 6 row.** The Machine-checked paragraph (l. 433) says that "the instance with a fixed context γ_D is shown to meet the hypotheses", but the theorem that shows this, `canonicalCtx_hypotheses`, is not in the row. | Add `kstarR_eq_max_ceil_logb` to the Thm. 1 row and `canonicalCtx_hypotheses` to the Prop. 6 row. Both exist and are in the axiom gate. |
| F6 | nit | `lean-records/LeanRecords/DualAnchorP1.lean` l. 814–823 and the docstring of `prop_dual_second` (l. 868–874); `lean-records/README.md` l. 19 and l. 21; `lean-batching/LeanBatching/Relaxation.lean` docstrings | These docstrings are stale, though the statements themselves are right. **DualAnchorP1 and the lean-records README** quote the superseded second sentence of `prop:dual` ("the first term is at most …"). They also say the adversaries of the second sentence are ones "which the paper does not name", but the paper now names them as B₁(B_P), B₂(B_P) and C(B_P). **Relaxation.lean** calls `prop:smooth` "Proposition 1"; the PDF numbers it Proposition 2. | Quote the current sentence, delete "which the paper does not name", and refer to results by label rather than by number. These are docstring-only changes; re-run leancheck afterwards. |
| F7 | nit | Contributions item 3, l. 72 ("strong unforgeability needs *both* components"); Prop. 4 (`prop:suf`) | Prop. 4(b), and its Lean version, prove necessity only for the Ed25519 component. The ML-DSA direction is easy: a new valid σ₂′ on a queried (M′, ctx₂), paired with the queried σ₁, is a composite SUF-CMA forgery. But nothing states it. | Add one sentence in the text after Prop. 4, outside the proposition so that "every proposition is machine-checked" stays true: "Symmetrically, an SUF-CMA forger against ML-DSA that outputs a new σ₂′ on a queried (M′, ctx₂) yields the composite forgery (σ₁, σ₂′)." |
| F8 | nit | AI disclosure, l. 440 ("brute-forces or simulates every closed-form result in Sections 3–4 and Corollary 2"); Contributions item 5, l. 74 ("check every closed-form result numerically") | `verify_math.py` runs 16 checks (T1–D1). None of them tests Proposition 1 (throughput) or the storage formula λTθ, both closed-form results of Section 3. | Write "the closed-form results of Section 4, Lemma 1 and Corollary 2" in the disclosure, and "check the closed-form results numerically" in item 5. |
| F9 | nit | QR paragraph, l. 390 | "Falcon-512 fits version 20 at level L" is the figure with the 128-byte payload. Table 7 gives version 18 for the signature alone, and the previous sentence is about the payload case, so the claim is ambiguous. | Write "With the same payload, Falcon-512 fits version 20 at level L." |
| F10 | nit | Preamble | The PDF's Title and Author metadata are empty (`pdfinfo`). | Add `\hypersetup{pdftitle={Amortising Lattice Authentication in Retail Payment Systems}, pdfauthor={Nitai Baboolal}}`. |
| F11 | nit | `refs.bib` `cnsa2faq` (l. 524); §6.1 | The primary v2.2 PDF could not be opened from this sandbox: the site returned a client error, as it did for the previous referee. What I could corroborate: NIST's NCCoE PQC FAQ lists "October 2026, CNSA 2.0 FAQ Updated", which matches year and month. A secondary source quotes v2.1 (PP-24-4014) stating the CNSSP 15 requirement for new acquisitions from 1 January 2027, "unless otherwise noted". The footer U/OO/6072712-26, PP-26-3194 and the p. 17 wording rest on the repository's record of a browser read on 9 December. | No text change is needed if the author's browser read stands. Before posting, the author should open the PDF once and confirm the footer. Optionally, add "unless otherwise noted" to the §6.1 sentence. |
| F12 | nit | `research/reviews/README.md` | The README's table has no row for this report. Its sentence "Every finding marked blocker or should-fix was fixed, or is stated as a limitation" will be false until F1–F3 are settled. | Add a row for `paper1-final-referee.md`. Keep the sentence true by settling F1–F3 before the tag, or by recording their resolution there. |
| F13 | nit | `CITATION.cff` | The file has no `version` or `date-released` field, although both papers cite release `v1.0`. | Add `version: v1.0` and `date-released: <tag date>`. Add a `preferred-citation` once the ePrint number is known. |

## 3. Lean correspondence (task 1)

### Names and gate counts

- **Names.** All 81 declaration names in `tab:lean` exist in the module the table states. I checked them by script against the sources and against both `scripts/PrintAxioms.lean` files. `costR1` and `costR2`, which the table covers through "costR0–costR3", also exist.
- **Gates.** Running leancheck on `scripts/PrintAxioms.lean` gave:
  - lean-batching: **441** reports, all within {propext, Classical.choice, Quot.sound}, exit 0, no warnings.
  - lean-records: **496** reports, of which 463 "depends on" lines and 33 "no axioms" lines. All are within the same set; exit 0, no warnings.
- **Pins.** These match the paper:
  - lean-batching: `lean-toolchain` is v4.34.1, and Mathlib is `d13f23b723b8…`.
  - lean-records: v4.36.0, and VCVio is `3bfc878317f0…`.
- **CI.** `.github/workflows/lean.yml` runs `lake build --wfail` and `check_axioms.py` for both projects on every push or pull request that touches either project or the workflow. This is what the paper says.

### Statements I opened and compared clause by clause

| Paper | Lean | Verdict |
|---|---|---|
| Thm 1, minimiser and exact minimiser set | `nopt_isMinimiserR` (S ≥ 0, h > 0), `isMinimiserR_iff`, `minimisersR_eq`, `minimiserR_unique_iff'` with `tieR_iff`: the tie case is "r ≥ 2 and r = 2^j for an integer j" | equivalent |
| Thm 1 (i), (ii) | `nopt_octave` (unique 2^j, j ∈ ℤ, in [r/2, r)); `nopt_mem_floor_ceil` with `xstar = (S/h)·ln 2` | equivalent (r > 1) |
| Thm 1, last sentence | `nopt_not_mem_floor_ceil_iff`: for 0 < S, 0 < h, S/h ≤ 1, (ii) fails ⟺ S/h ≤ 1/(2 ln 2) | equivalent |
| Cor 1 | `corR_ratio`, `corR_gap_eq`, `corR_gap_le` (including the equality case), `FoptR_bounds`, `FoptR_eq_upper_iff`, `corR_gain` | equivalent |
| Prop 3 (timer) | `timer_cost_padded_exp` and `timer_cost_complete_exp`. Both are a.s. limits of (Σ window costs)/(Σ window counts) for the arrival times of `lem:delay` (i.i.d. Exp(λ)). `windowCost` charges S only if z ≥ 1, `pathPadded z = z⌈log₂ z⌉` (0 at z = 0) and `pathComplete` is 0 at z = 0, so the limit is (S(1 − e^{−λτ}) + h E[·])/(λτ) with Z ~ Poisson(λτ). `timer_delay_longrun_records_exp` gives the average delay of the first N records → τ/2 a.s. | equivalent, for the process the paper states. Conditional uniformity of offsets is not formalised, as the paper says. |
| Cor 2 | `dual_cost_bound_of_nonneg` (S₂ ≥ 0, h > 0, S₁/h > 1), with `Fopt` = min_n c_S(n) by `Fopt_isLeast`; `epsDual_lt` (ε < 0.0861); `dual_cost_bound_fails` (h = 4, S₁ = 1, S₂ = 7); `dual_nopt_mono`; `dual_R1` | equivalent |
| Thm 4 | `unforgeableAdvantage_le`: any `enc` injective in (γ, ω); explicit `reduction₁`, `reduction₂` and `collisionFinder`; bound min{·,·} + `crAdvantage`. `lcH1_unforgeableAdvantage_le` instantiates `Fmt LC-H1` (bytes as in the paper, |γ| ≤ 1024 as a subtype; injectivity from `Fmt_inj`). `queryCount_main₁/₂` give query counts. The `composite` definition matches Def. 2: M′ = enc γ (H m), σ₂ is computed on (M′, ctx), and verification accepts iff both components accept. | equivalent. Classical adversaries; running times not modelled, as stated. |
| Prop 4 (a) | `strongUnforgeableAdvantage_le` under `SignsDeterministically sig₁` (all signatures in the support coincide) | equivalent |
| Prop 4 (b) | `recoveryProb_sub_le_strongUnforgeableAdvantage` (recoveryProb − δ₂ ≤ Adv^suf, with `sig₂.Complete δ₂`; abstract `recover`, `good` and `hreSign`); `unforgeableAdvantage_recoveryAdversary` (= 0) | equivalent |
| Prop 4 (c) | `mixAndMatch_sub_le_strongUnforgeableAdvantage`: (1 − ε₁)(1 − ε₂) − (δ₁ + δ₂) ≤ Adv^suf. The hypothesis is "1 − εᵢ ≤ Pr[σ ≠ σ′]" for every key in the support and every message. This is the paper's "coincide with probability ≤ εᵢ", because `ProbComp` is VCVio's free monad and cannot fail. VCVio's `Complete δ` is "for every message, 1 − δ ≤ Pr[keygen; sign; verify]", as in the paper. | equivalent |
| Prop 6, first sentence | `prop_dual` (identifier-aware freshness, which is stronger) and `prop_dual_record` (the paper's literal game). The record carries the identifier, index, path and both root signatures. `wellFormed` checks path length d and index < 2^d. Leaf i is `leaf (i, m_i)`, and padding is `pad j` hashed in a domain disjoint from leaves (`RoleInjective`; `prop_dual_injective` covers the fully injective case). `recompute_padding_confusion` shows a forgery without that separation. | equivalent or stronger |
| Prop 6, second sentence | `prop_dual_second` / `prop_dual_second_lcH1` give min{LC-H1(B_P), Σ_A(B_A)} ≤ min{min{Σ₁(B₁(B_P)), Σ₂(B₂(B_P))}, Σ_A(B_A)} + Adv^cr_H(C(B_P)). This is the paper's display up to associativity of min. Root messages lie in Γ × Mc, and `canonicalCtx_hypotheses` shows that a fixed γ_D meets the hypotheses (see F5). `prop_dual_lcH1` chains both sentences. | equivalent |

### The "Machine-checked results" paragraph

The paragraph is exactly right.

- **Coverage.** It covers every theorem, proposition, lemma and corollary except Thm 5 (X-Wing, cited). Observation 1 is not checked.
- **Scope wording.** Each scope statement holds:
  - Prop 1 is checked in the fluid model.
  - Cor 1 and Cor 2 are checked for real S and h.
  - The failure range of Thm 1 is checked exactly.
  - Lemma 2 and Prop 3 are checked for i.i.d. Exp(λ) arrivals.
  - The security results assume classical adversaries and stateless schemes, so SLH-DSA is covered and LMS is not.
  - The query counts of Thm 4 are theorems. The counts for Prop 4(b) and (c) hold by construction.
  - Facts about Ed25519 and ML-DSA enter as hypotheses, and the correctness errors δᵢ are included.
- **"Not mechanised" list.** It matches what I found: running times, remarks (including the quantum remark), the work clauses of R1 and R3, the storage formula, Observation 1, Thm 5, and the numerical values.
- **Wording.** It does not overclaim.

## 4. Mathematics and numbers (task 2)

I re-read every proof. All are correct:

- Prop 1, Lemma 1, Prop 2.
- Thm 1, Steps 1–3, including the r ≤ 1 failure range (x\* > 1/2 ⟺ r > 1/(2 ln 2)).
- Cor 1 (φ convex, φ(1) = φ(2) = 1, minimum log₂(e ln 2)).
- Thm 2 (exchange argument: saving D + 1 against a cost of d_y + 2 ≤ D. Kraft gives L_{D−1} = 2^D − n and L_D = 2n − 2^D, hence D = ⌈log₂ n⌉. The block formula is continuous at 2^{d−1}).
- Lemma 2, Thm 3 (c(N) − c(2^a) = h − S(2^{−a} − N^{−1})), Example 1, Prop 3.
- Thm 4 (Coll, perfect simulations, freshness through injectivity).
- Prop 4 (a)–(c), Prop 5, Prop 6 (first agreement level, same role because both chains have length d), Cor 2.

The X-Wing label-position remark is correct for (i) and is honestly flagged for (ii).

**Numbers.**

- `make all` reproduces `generated/` byte for byte, and `verify_math.py` passes all 16 checks.
- I wrote an independent script and recomputed the following. All agree with the text and the macros:
  - LC-H1: n_opt 64, c\* 244.70, gain 13.78.
  - CT(200) = 269.025 < c(256) = 269.176, and 97 sizes in (128, 256) beat 256.
  - For N = 17: 338.81 against 350.88.
  - Example 1: 770.6, 907.25, 751.4, 757.8 and 168.65.
  - Arrival rates 16.07, 43.10 and 268.40 per second; N = 33, 87, 537; N = 65 at D = 2 s.
  - Dual-anchoring deltas 55.2 (+23%), 107.7 (+44%), 13.8 (+5%), 25.7 (h = 48) and HSS 28.0 (+11%).
  - Keys travelling with each batch: 265.9 and 307.7 (+16%). Keys cached at the same n: 250.4, 299.9 and 372.1.
  - Storage at card volume over five years: 142.8, 10.36 and 2.71 TB.
  - ε = 0.0860713; H20 lasts 12.1 days; signer utilisation 80%.
- I also checked the timer example of Observation 1 by hand (2345.8 B at λτ = 0.8).
- The committed `main.pdf` has text identical to a fresh build of HEAD.

## 5. References (task 3)

### Entries changed since the previous review

| Entry | Opened | Result |
|---|---|---|
| `rfc10073` | WebFetch, rfc-editor.org | Title, five authors, November 2026, Proposed Standard: match. The RFC defines MLDSA65-Ed25519-SHA512 with a SHA512 pre-hash. M′ = prefix ‖ label ‖ len(ctx) ‖ ctx ‖ PH(M), and the label is "passed into the underlying ML-DSA primitive as the ctx". On security, it says the composite is EUF-CMA if one component is (§9.2.1, with PH collision resistant), "will not be SUF-CMA secure" against quantum adversaries (§9.2.2), and provides WNS (§9.2.3). Every claim citing it (§1, §5.1, the remark after Thm 4, the text after Prop 4, Prop 5, related work) is supported. |
| `rfc9162` | WebFetch, rfc-editor.org | Laurie, Messeri, Stradling; December 2021; Experimental; obsoletes RFC 6962. Its split point is the largest power of two below n (k < n ≤ 2k). The §4.2 claim is supported. |
| `cnsa2faq` | Primary PDF: site client error (not opened). WebSearch: NIST NCCoE FAQ page; secondary summaries of v2.1 | The date (October 2026) is corroborated. The CNSSP 15 requirement from 1 January 2027 is corroborated for v2.1. The v2.2 footer was not confirmed by me (F11). The §1 claim (ML-KEM-1024 and ML-DSA-87 are the CNSA 2.0 algorithms) is consistent with the sources found. |

### Spot checks of five other entries

| Entry | How | Result |
|---|---|---|
| `rfc6962` | WebFetch | The split is k < n ≤ 2k, and leaves and interior nodes are domain-separated by 0x00/0x01 ("required to give second preimage resistance"). Experimental; obsoleted by RFC 9162. This supports §4.2 and Remark (b). |
| `circl740` | WebFetch | Issue #740, opened by NitaiB1 on 8 December 2026. The title matches the bib entry, and the issue is about the ML-DSA AVX2 code omitting VZEROUPPER. This supports §7(4). |
| `nistir8547` | WebSearch (the csrc page fetch was blocked) | The nvlpubs PDF is dated October 2026, and secondary sources give the final date as 27 October 2026. EdDSA (≥ 128 bits) is deprecated after 2030 and disallowed after 2035. This supports §1. |
| `ficact` | WebSearch (acts.co.za s23; JSE copy of FIC PCC 02) | Records must be kept at least five years from the end of the business relationship or the conclusion of the transaction. This supports §1 and §8. |
| `xwingdraft` | WebSearch (the html fetch was blocked) | Version -11 is dated 23 September 2026, by Connolly, Schwabe and Westerbaan. The ciphertext is 1120 bytes, and the ML-KEM-768 ciphertext is not hashed. The label-last combiner was seen in the -10 text; I could not open -11's combiner section. Consistent with §5.3. |

Three WebFetch requests were blocked because their URLs had not appeared in this conversation: the xwing -11 html, the `dang25slh` PDF and the csrc IR 8547 page. Search results substituted where shown above. The previous referee verified `dang25slh`, and the entry is unchanged since.

## 6. Release hygiene (task 4)

### Paper sources and PDF

- `main.tex`, `refs.bib`, `paper/README.md`, the scripts and the PDF contain no TODOs, internal notes or local paths.
- The only placeholder text is the script fallback for missing benchmark JSON, which is not triggered.
- The PDF has no "??", no overfull boxes and no undefined references. BibTeX gives no warnings. The PDF has 29 pages.

### Repository URL and version

- The URL `https://github.com/NitaiB1/latticecore-research` is identical in paper 1, paper 2, `refs.bib` (paper 2) and `CITATION.cff`.
- `\artefactversion` renders as "release `v1.0`", which matches paper 2's "release tag `v1.0`". Whether the tag exists at posting is F3.

### Release tree

A fresh release tree from HEAD has 149 files and contains every path the Data-availability paragraph names: `pq-core/results-xeon2-20261208/{bench,sizes,env}.json`, both Lean projects with their axiom scripts, `research/reviews/`, `paper/LICENSE` (CC BY 4.0) and `LICENSE` (Apache-2.0). Its trace scan fails only on paper 2 (F3).

### AI disclosure

- **Accurate:** the disclosure correctly says that the referee reports in `research/reviews/` were written by separate AI agents.
- **Inconsistent with other public files:** see F1 and F2.
- **Author-review sentence:** the author must confirm it (F1).

## 7. Overclaims (task 5)

- **"First" claims.** The paper never claims a "first proof" or a "first" result. The novelty sentence in related work is hedged ("We have not found these closed forms … but we make no stronger novelty claim").
- **Quantum wording.** There is no "quantum-proof" or "quantum-safe" wording.
- **Quantum adversaries.** The quantum-adversary statement after Thm 4 is a paper remark. It is listed as not mechanised, and the Limitations section restricts the machine-checked versions to classical adversaries. The X-Wing post-quantum claim is cited, not proved.
- **Runtime facts.** No runtime fact is attributed to Lean: running times are explicitly not modelled. The performance claims are measurements on one VM, and the paper says so.
- **Remaining wording issues.** The only ones left are the small scope points in F7 and F8.
- **Outside paper 1's scope.** `lean-records/README.md` l. 202 makes a hedged novelty statement ("To our knowledge no mechanised batch signature proof exists", with its search basis). This belongs to paper 2's review.

## 8. What I ran

1. **Changes since the previous review.** `git log --oneline 437d00a..HEAD -- paper`, `git diff 437d00a -- paper/refs.bib paper/main.tex paper/scripts paper/README.md`, and `git diff 437d00a --stat -- lean-batching lean-records`.
2. **Build.** `cd paper && make all`. `verify_math.py` printed ALL CHECKS PASSED (16/16), and the case-study, dual and timer scripts and `make_figures.py` ran. latexmk reported `main.pdf` up to date after one pdflatex run. `diff -r` against a copy taken before the build showed `generated/` byte-identical. Text extracted with `pdftotext` was identical for the rebuilt and the committed `main.pdf`; only CreationDate and ModDate differed.
3. **Restoring tracked files.** `git checkout -- paper/figures`, as instructed. I also copied the committed blob of `paper/main.pdf` back over the rebuilt one, which differed only in its dates. `git status` then showed only the pre-existing uncommitted edit to `release/make_release_tree.py`, which was there before I started.
4. **Lean.** Leancheck on `scripts/PrintAxioms.lean` in `lean-batching` and in `lean-records` (441 and 496 reports, standard axioms only). A name-existence script for `tab:lean`. Reading the statements and definitions listed in §3, plus VCVio's `OracleComp`, `ProbComp` and `SignatureAlg.Complete`.
5. **Release tree.** `python3 release/make_release_tree.py <empty temp dir> HEAD`, which reads the repository only through `git archive`. It produced 149 files and two trace-scan problems, both in paper 2.
6. **Web.** WebFetch: `rfc10073`, `rfc9162`, `rfc6962` and `circl740` opened. The `cnsa2faq` PDF failed at its site, and three URLs were blocked by provenance. WebSearch: the CNSA 2.0 FAQ, NIST IR 8547, FIC Act s23 and X-Wing -11.
7. **Independent recomputation.** A scratch Python script outside the repository, run with `python3 -I`, produced the values in §4.

## Fixes applied (9 Dec)

Applied by a separate AI agent after this report. Line references above are to the reviewed version. No git state was changed apart from restoring `paper/figures` after the build.

| ID | Change |
|---|---|
| F1 | **Not changed; open for the author.** The author-review sentence of the AI disclosure is the author's decision and was left word for word as it was, including its parenthesis on `verify_math.py`. The conflict with the `refs.bib` header remains until the author settles it. |
| F2 | The first sentence of the disclosure now reads "AI tools (large-language-model agents) wrote the Lean formalisation, the analysis and verification scripts and the prototype, drafted the text, and assisted with deriving and checking the proofs", matching paper 2's "AI tools (large-language-model agents) wrote the Lean formalisation … and drafted this text". "The Lean formalisation was written with AI assistance and its proofs are checked by Lean" became "Lean's kernel checks the proofs of the Lean formalisation". The root `README.md` sentence on AI assistance now says the same. |
| F3 | **Open; handled later** (release tree, tag `v1.0`). |
| F4 | `\date{Version of 9 December 2026}`. |
| F5 | `tab:lean`: `kstarR_eq_max_ceil_logb` added to the Thm. 1 row and `canonicalCtx_hypotheses` to the Prop. 6 row. Both are in the axiom gates (`lean-batching/scripts/PrintAxioms.lean`, `lean-records/scripts/PrintAxioms.lean`). |
| F6 | Docstrings only. `DualAnchorP1.lean`: the section header and the docstring of `prop_dual_second` quote the current second sentence of `prop:dual`, and "which the paper does not name" is gone. `Relaxation.lean` and `Batching.lean` (which had the same stale "Proposition 1") refer to `prop:smooth`, `thm:batch` and `cor:bounds` by label. `lean-records/README.md` (status table and scope paragraph) quotes the current sentence and says the paper names 𝓑₁(𝓑_P), 𝓑₂(𝓑_P) and 𝒞(𝓑_P); `lean-batching/README.md` no longer cites `Relaxation.lean` as its example of an old header. A comment-stripping comparison with HEAD shows identical code in all three files, and each file keeps its line count. leancheck on each edited file: exit 0, no output. |
| F7 | One sentence after the proof of `prop:suf`, outside the proposition: an adversary that queries (γ, m), obtains (σ₁, σ₂) and finds a valid ML-DSA signature σ₂′ ≠ σ₂ on the same (M′, ctx₂) outputs the composite forgery ((γ, m), (σ₁, σ₂′)), which was never returned and is valid unless the honest σ₁ is rejected. |
| F8 | Contributions item 5 now says "check the closed-form results numerically". The disclosure's parenthesis lies inside the author-review sentence (F1), so it was not reworded. Instead `paper/scripts/verify_math.py` gained checks that make it hold for the results this report found unchecked, and for the other closed-form clauses of Sections 3–4 that had no direct check: P0 (`prop:throughput`, bisection on the fluid-model constraints, including the signer bound), S0 (the storage formula λTθ and the R0–R3 per-record costs, by simulating Poisson arrivals), T1c (`thm:batch` (i), (ii) and the failure range for 0 < r ≤ 1, by brute force), U5 (`thm:unpadded`(d), by brute force), P3b (`prop:timer` for complete trees, by simulation with Huffman depths), and in X1 the values c(4) = 907.25 and S(1/4 − 1/5) = 168.65 of `ex:latency`. The docstring now names results by label. The new checks run after the old ones with their own random stream, so the other 15 earlier checks give the same output as before. |
| F9 | "With the same payload, Falcon-512 fits version 20 at level L." (`tab:qr`: 794 bytes with the payload, version 20 at L). |
| F10 | `\hypersetup{pdftitle={…full title…}, pdfauthor={Nitai Baboolal}}`; `pdfinfo` shows both. |
| F11 | **No text change.** The repository's record of the browser read of the v2.2 PDF says that the 1 January 2027 sentence on p. 17 has no "unless otherwise noted" qualifier (in v2.2 that qualifier is on the 31 December 2031 sentence), so the optional qualifier was not added. The footer confirmation recommended above is still for the author. |
| F12 | `research/reviews/README.md`: rows for this report and `paper2-final-referee.md` (the `gaps-referee.md` row was already there). The sentence on blocker and should-fix findings now covers the reports before the two final ones, and says that the final reports also list items for the author and the release and that this section records how each finding here was resolved or why it is open. Added: commit hashes and CI run numbers in the reports refer to the development repository, which is not public. |
| F13 | `CITATION.cff`: `version: "1.0"` and `date-released: "2026-12-09"`. `preferred-citation` waits for the ePrint number. |

**Release constraint (new).** The public release is a new repository with one commit, so commit hashes and CI run numbers of this repository must not appear in released files outside `research/reviews/`. The CI sentences of `lean-batching/README.md` and `lean-records/README.md` now name no run or commit: CI runs the build and the axiom check on every push and pull request that touches the project, and the release v1.0 passed it with 441 and 496 (492 + 4) theorems. That clause is true once the tag is cut after a green CI run on the release commit. The other hashes in `lean-records/README.md` (follow-ups and last additions) were replaced by descriptions. A scan of the released files outside `research/reviews/` for 7-hex-digit words that are commits of this repository, and for 11-digit numbers starting with 4, finds none.

**Build.** `cd paper && make all`: ALL CHECKS PASSED (21 checks), 0 undefined references, 0 overfull boxes, 0 BibTeX warnings, 29 pages, no "??". After `git checkout -- paper/figures`, `git diff --stat paper/generated` shows only `verify_report.txt` (6 insertions, 1 deletion: the new checks and the longer X1 line). All tables and macros are unchanged.
