# Paper 2: re-review of the ref10 fix passes (9 December 2026)

Referee: an independent, adversarial AI agent. I did not write paper 2, the Lean code, ref10 or either fix pass. I changed no git state and edited no paper, bib, Lean or script file. I wrote only this report, plus scratch builds under `/tmp/reref/`.

Scope:

- `paper2/main.tex` and `paper2/refs.bib`, changed since `840cb05` by `b0d0127` and by the second pass.
- The second pass was uncommitted when this review started. During the review it was committed as **`640eae5`**, together with `research/reviews/paper2-ref10-status.md`. The `main.tex` and `refs.bib` of `640eae5` (and of HEAD `911075b`) are byte-identical to the working tree I reviewed.
- The status file was checked, not trusted.

## Verdict

**Not releasable as committed, because of one cheap factual error (R1). After R1, and ideally R2, the paper is releasable apart from the Nitai-owned items and the release-time CI citation.**

- **R1.** The CI paragraph says that `840cb05` is "the latest commit that changes a Lean source file of either project". That is already false at the commit that introduced the sentence. `b2663bb` was committed 11 s before `640eae5` and changes `lean-batching/LeanBatching/RealOptimum.lean`. Push run 48262601663 (on `911075b`) was in progress during this review.
- **No mathematical overstatement.** Every changed sentence that describes a Lean result matches its declaration or is weaker than it. HANDOFF §5's "Never claim" list is respected.
- **Ref10 coverage.** Every ref10 finding is resolved or correctly left open:
  - B1, B2 and the S5 reading are left to Nitai.
  - The B3 release run is for C, after the tag.
  - The VCVio PR scan is left to Nitai.
- **Regression.** The `b0d0127` regression (two related-work sentences inside a comment) is fixed. No other prose sits in comments, no other text was lost, and there are no broken references.

## Findings

| ID | Severity | Location | Problem | Suggested wording |
|---|---|---|---|---|
| R1 | **blocker** (cheap) | §8 "Continuous integration", main.tex l.479 | "on commit `840cb05`, the latest commit that changes a Lean source file of either project" is false at `640eae5`/HEAD. `b2663bb` (lean-batching `RealOptimum.lean`, `PrintAxioms.lean`) is later. Any wording with "latest" goes stale with the next Lean commit. The status file (B3, X3) presents this sentence as the fix. | "Run 48232045940, on commit `a6a7f91`, succeeded: it built both projects and passed both axiom gates. So did run 48233738261, on the later commit `840cb05`. The sources of `lean-records/` are the same at both commits (only its README differs)." Keep the dated "not public as of 9 December 2026" clause. Keep the l.480 comment for the release run. |
| R2 | should-fix | §6 "Correspondence", l.415, last two sentences | "its other requests (a public artefact, a CI run on the release commit, the author's statement, a reading by hand of two references) are open" and "One should-fix item … remains open" describe the state of the draft. They become false when B1–B3 and S5 close, and no marker says so. The old `\nitaitodo` was removed. | Add a comment directly after the item: `% RELEASE: rewrite the last two sentences when B1-B3 and S5 are closed (paper2-full-referee.md).` At release, write for example: "…its other requests are met in Section 8 and in the author's statement." |
| R3 | nit | §2 "How the theorems are stated", l.115 | The list of results whose side conditions are implicit omits Theorem 11(b)–(c). `Hashed.hadvantage_backdate_eq_one` and `hadvantage_collide_eq_one` take `[DecidableEq D] [DecidableEq Dg] [DecidableEq S]`, and Theorem 11 does not state them. The general clause and §6 cover them, but the list reads as exhaustive. The status file's N5 check missed this. | "…as for Propositions 2, 3 and 4 and Theorems 9 and 11(b)–(c), they are implicit." |
| R4 | nit | Intro bullet 2, l.80 | Theorem 6(c) also needs the adversary class to contain `strip_ML` (`hstrip`). "It holds exactly when" is relative to such a class. The pointer to Theorem 6(c) mitigates this. | "…, it holds, for adversary classes that contain the one-query attack, exactly when the composite's label is refused as a context (Theorem 6(c))". |
| R5 | nit | §7 "Mechanised signatures", l.429 | "(Sections 3.1 and 7 of the authors' pre-print)" has no locator: no reference or URL for the pre-print. I could not open the pre-print (the permission request was not answered), so the content of this sentence rests on ref10 and pass 2 (**UNVERIFIED** by me). | Add the URL to `firsov20`, e.g. `note = {… Authors' pre-print: \url{https://firsov.ee/blt-verified/blt-verified.pdf}}`. Or cite `\cite[Sects.~3.1, 7]{firsov20}` once the CPP numbering is confirmed. |
| R6 | nit | §6 "Correspondence", l.415 | "found no mismatch beyond the unstated side conditions" follows ref10's own verdict. But ref10 also asked (N6) to reword Theorems 9(c) and 11(d), whose text described the witness rather than the existential. | "…beyond the unstated side conditions now covered in Section 2 and the description of two existential witnesses (Theorems 9(c) and 11(d)), now corrected." |
| R7 | nit (Nitai) | l.105, unchanged | "on-paper proofs exist for every item" cites three sources that do not quite give such proofs. `rfc10073` only sketches (l.422). `bsr24` proves a different construction (l.160: "Neither theorem implies the other"). Janneck's ePrint abstract does not mention non-separability. The sentence is HANDOFF §5's mandated wording, and the issue errs toward crediting others. | Nitai's call. For example "on-paper proofs or arguments exist for every item", which only weakens the sentence. |
| R8 | nit | Abstract (3), hash part | "usable before, and trusted at, the hash's break time" is slightly stronger than the Lean hypotheses (`start i ≤ hbrk h`, `start i < brk i`, `hbrk h < pol i`). It excludes s_i = c_h. This is conservative, not an overstatement. | "usable no later than, and trusted at, the hash's break time". |
| R9 | nit (comment) | l.236 | "a stored copy of the ePrint PDF dated 2026-09-29" reads like a revision date and seems to conflict with the footnote's "revised February 2026". Spec §3.1 shows 2026-09-29 is the retrieval date, and the revision is 2026-02-27. | "…a stored copy of the ePrint PDF (revision 2026-02-27, retrieved 2026-09-29)". |
| R10 | nit (pre-existing) | §4.1, l.200 | "Hence Theorem 3, … are also stated for the RFC's order". `rfcOrder_unforgeableAdvantage_le` covers only the bound, not Theorem 3's completeness clause. Contributions item 2 now says "the EUF-CMA bound", which is exact. | "Hence the bound of Theorem 3, …". |
| R11 | nit (status file) | `research/reviews/paper2-ref10-status.md` | Three points: (i) B3/X3: the "fix" sentence was false at its own commit (R1). (ii) N5: the list is "correct" but misses Theorem 11 (R3). (iii) The file says its edits are uncommitted; they are in `640eae5`. | Update the status file after R1 and R3. |

## Ref10 findings: resolution check

| Ref10 | Status in `640eae5` | Checked against |
|---|---|---|
| B1 | Left to Nitai. Visible `\nitaitodo` at l.445 | — |
| B2 | Left to Nitai. Visible `\nitaitodo` at l.487. The disclosure makes no review claim (HANDOFF §5) | HANDOFF §5 |
| B3 | Partly resolved. `a6a7f91` is backed by green CI run 48232045940, which is correct. The release-commit run is open: the comment at l.480 and the "open requests" at l.415. **But R1.** | `gh api` runs and jobs |
| S1 | Resolved: abstract, intro l.81, remark l.359 | `advantage_backdate_eq_one` (`brk<pol`, `start≤brk`, perfect completeness, at `tver=brk i`); `hadvantage_backdate_eq_one` (+ `brk i < hpol h`); `hadvantage_collide_eq_one` (R8) |
| S2 | Resolved, l.80 (R4) | `snsSecure_mldsa_policy_iff` (`hred`, `heuf`, `hstrip`, `Complete δ`, `ε+δ<1`) |
| S3 | Resolved, l.415: AI-agent reports, not human review; no Lean blocker; the two lean-records wording blockers fixed (R2, R6) | `lean-records-referee.md` §2 (two blockers); the other four paper-2 reports say "no blockers" |
| S4 | Resolved: BLT comment l.92–96; BLT sentence and `firsov21` sentence l.429; VCVio PR scan kept as a TODO (Nitai) l.97–101; "to our knowledge" kept (R5) | ePrint 2021/528, Crossref, authors' repository README, CSF 2021 slides |
| S5 | Correctly left to Nitai. BHMS17 Fig. 5 is primary and Janneck is "following". There are a footnote and hedges (l.232, 246, 248), Devevey's game is marked unread (l.422), and comment TODOs at l.237, l.291. The related-work clause about Janneck's NS games (l.422) still rests only on the spec's stored copy, hedged "in the ePrint version". | Janneck ePrint page (stored copy): title and abstract (SUF combiners; concatenation does not preserve SUF); NS not named in the abstract |
| S6 | Resolved, l.115 and l.288 | Thm 6(c) hypothesis `heuf` over class `𝓑` |
| N1, N2 | Resolved (abstract) | `one_sub_le_snsAdvantage_stripEd` |
| N3 | Resolved, l.144 | `MerkleTree.extractCollision` (l.109–113: `findCollision` interior-node pair, else `(leafInput B i, leaf m)`) |
| N4 | Resolved, l.160 | — |
| N5 | Resolved, but incomplete (R3) | instance arguments of every cited theorem (script over `LeanRecords/`) |
| N6 | Resolved, l.354 and l.385 | `exists_late_policy_counterexample`, `exists_late_hash_policy_counterexample`: the existential conjuncts match exactly. "Every B_i has advantage 0" follows from the filtered sum being 0, plus `start ≤ tver`, which is forced by the win. |
| N7 | Resolved, l.89 | `prEvent_run_le_cutWhen` (`hagree`, `hinv` on handlers and invariant; `hpure`, `hstop` on the events) |
| N8 | Resolved, l.109 | advantages are `ℝ≥0∞` |
| N9 | Resolved, l.479 | `.github/workflows/lean.yml` path filters (push and PR) |
| N10 | Resolved, l.392 | ref10 N10 (I did not re-open gdb15) |
| N11 | Kept, which ref10 allows | — |
| N12 | Resolved. lean4 LNAI is verified. firsov20's pp. 244–257 are **UNVERIFIED** by me: the Crossref fetch failed (ref10 confirmed them) | see References |

## What I checked

- **Diffs.** I read the full diffs `840cb05→b0d0127→working tree`; the working tree is identical to `640eae5`.
- **Changed sentences against Lean and HANDOFF.** I compared every changed sentence with the Lean statement it describes:
  - `MerkleTree.lean`
  - `Renewal/Cut.lean`, `NonVacuity.lean`, `HashNonVacuity.lean`
  - `Rfc10073/NonSeparability.lean`, `RfcOrder.lean`: exactly seven `rfcOrder_*` theorems, including both δ-attacks and the EUF bound.

  I also compared each sentence with HANDOFF §5:
  - no "first proof";
  - no quantum claim;
  - no "mechanised RFC 10073/4998";
  - no strong unforgeability (SUF) or non-separability (NS) claim for dual anchoring: the "existential, not strong" remark is correct;
  - no runtime claim;
  - the reports are labelled AI and not human;
  - no author-review claim.
- **Builds.** I built `840cb05`, `b0d0127` and the current version in `/tmp/reref/`. All exit 0 with 0 LaTeX and BibTeX warnings. The current build has 23 pages, and the repository's `main.pdf` text equals the fresh build.
- **Lost text.** I compared sentences after stripping comments. Every 840cb05 sentence absent from the current source maps to an intentional rewrite. The two dropped sentences are restored, and the PDF contains "sketches its EUF-CMA…".
- **Comments.** All `%` lines are comments; there is no mid-line `%`. The mid-paragraph comment blocks (l.214–216, l.430–436) do not split paragraphs.
- **Section references.** The section references in comments are correct: §7 Related work, the TODO in §4.1, the end of §4.4, §4, §5. Ref10's own section numbers are off, as the status file says (checked in the `840cb05` .aux).
- **Names and keys.** There are no new `\lean` names: 154 distinct, as at `840cb05`. All 30 bib keys are cited and every citation resolves.
- **CI.** I checked via `gh api`:
  - 48232045940 (push, `a6a7f91`), 48233738261 (push, `840cb05`) and 48239168158 (push, `b0d0127`): success, both matrix jobs green, axiom step green.
  - The sources of `lean-records/` are unchanged from `a6a7f91` to HEAD (README only).
  - New runs 48262601663 (push) and 48262614019 (PR) on `911075b` were in progress.

## References opened

| Key | Opened | Result |
|---|---|---|
| firsov21 | ePrint 2021/528 page; Crossref record of 10.1109/CSF51468.2021.00051; `dfirsov/easycrypt-multiple-time-blt-signature` README; CSF 2021 slides | **Verified.** Authors Firsov, Lakk, Truu; the title matches; 2021 IEEE 34th CSF; pp. 1–13; IEEE; June 2021; the DOI matches; ePrint 2021/528 ("IEEE CSF 2021"). The text's claims are supported: EasyCrypt; "stateless multiple-time tag system from one-time signatures"; "motivated by authentication trees of Merkle and Goldreich"; ideal timestamping model; tree leaves are one-time public keys (from the slides' figure). |
| lean4 | Chapter PDF hosted at KIT (stored copy); Springer chapter page (stored copy) | **Verified.** The footer reads "CADE 2021, LNAI 12699, pp. 625–635, 2021" and the DOI matches. The Springer page lists the series as LNCS, vol. 12699; LNAI is its subseries, so `series = {LNAI}` is correct. |
| rfc10073 (DOI) | Crossref | Verified: 10.17487/RFC10073, RFC Editor, Nov 2026 |
| mathlib20 (pages) | Crossref | Verified: pp. 367–381 |
| firsov20 (pages; §3.1, §7) | Crossref (client error); pre-print PDF (permission request not answered) | **UNVERIFIED** in this run. Blocked URLs: `api.crossref.org/works/10.1145/3372885.3373828` and `firsov.ee/blt-verified/blt-verified.pdf` |
| janneck25 | ePrint page (stored copy) | Title, author, EUROCRYPT 2026 line and revision 2026-02-27 match the bib and the footnote. The NS-game content is not checkable from the abstract (S5, Nitai). |
