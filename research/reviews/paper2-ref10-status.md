# Paper 2: status of the full referee report (ref10) after the fix pass of 9 December 2026

Scope: `research/reviews/paper2-full-referee.md` (ref10) against `paper2/main.tex` and `paper2/refs.bib`.
"Before" means at commit `b0d0127` (branch `proofs/complete`), which applied a first pass (`git diff 840cb05 b0d0127`).
"Changed" lists the edits of this pass, uncommitted in the working tree. Line numbers refer to the files after this pass.
Written by an AI agent. No git state was changed. Only `paper2/main.tex`, `paper2/refs.bib` and this file were edited; `make` regenerated `paper2/main.pdf`, `main.bbl` and `main.blg`.

Ref10's section numbers are partly off: its "§7 Location / Build" is the paper's §8 (Artefact), its "§8 Mechanised signatures" is §7 (Related work), and its "§5.4 interface deviation" and "§5.5" are §5.3 and §5.4. The labels in `main.aux` confirm this.

## Audit table

| Finding | Status before (b0d0127) | Changed in this pass (lines) | Still open, owner |
|---|---|---|---|
| B1 public artefact | Nitai-owned. `\nitaitodo` in Location | none | Public URL, tag, archive DOI: **Nitai** (C updates the text at release). `\nitaitodo` at main.tex l.445 |
| B2 author statement | Nitai-owned. `\nitaitodo` in AI disclosure; the text says the draft makes no claim of author review | none | **Nitai** writes it truthfully. `\nitaitodo` at l.487 |
| B3 CI evidence | Partly applied. Stale run 48180374772 replaced by 48232045940 (a6a7f91) and 48233738261 (840cb05), both checked green this pass (l.477, 479). But "840cb05, the latest commit that changes either Lean project" stopped being true at b0d0127, which changes `lean-batching/README.md` and triggered run 48239168158 | l.479: "…the latest commit that changes a Lean source file of either project". l.480–482: a LaTeX comment saying the release run goes here and that 48239168158 is a draft-commit run, not a release run. l.415: "a continuous-integration run on the release commit" added to the referee's open requests | Cite the CI run on the tagged release commit: **C at release**, after Nitai tags |
| S1 side conditions of the attacks | Applied: abstract l.63 (perfect completeness, s_i ≤ b_i; a hash trusted at b_i; Thm 11(c) conditions); intro l.81 ("under the side conditions of Theorems 9 and 11") | l.359: the remark after Thm 9 now opens with "under a late policy and the other conditions of (a)". This restores conditions in prose and changes no statement | none |
| S2 qualifiers of the ML-DSA iff in the intro | Applied (l.80) | none | none |
| S3 §6 Correspondence | Applied (l.415): the reports are by AI agents and are not human peer review; none found a Lean blocker; the two wording blockers of lean-records are fixed | l.415: open-requests list completed (see B3) | Optional: whether to cite repository-internal paths (`research/reviews/`) in the published paper is **Nitai's** choice |
| S4 BLT and the VCVio PR search | Applied: TODO replaced by a resolution comment (l.92–101); BLT sentence extended (l.429); date and scope of the PR search recorded in the comment (l.97–101); "to our knowledge" kept (l.105). Optional CSF 2021 citation missing | l.429: one sentence on Firsov–Lakk–Truu (CSF 2021): EasyCrypt; tag system from one-time signatures after Merkle–Goldreich authentication trees; ideal timestamping; the tree organises one-time keys, not batched messages. Provenance comment l.430–436. refs.bib l.296–312: new `firsov21` entry (opened this run: ePrint 2021/528 page, Crossref record of DOI 10.1109/CSF51468.2021.00051, authors' code-repository README, CSF 2021 slides; the PDF is robots-blocked). l.95–96: the comment's wrong "see Section 8" corrected to Section 7 | Finish the VCVio PR scan by hand and re-check the Wathiqa Datatracker page: **Nitai (browser)**; comment TODO at l.97 |
| S5 Janneck and Devevey provenance | Partly applied (hedged): BHMS17 Fig. 5 is now the primary game and Janneck is "following" (l.232); footnote saying the claims come from formalisation notes written from the ePrint version (l.232); "as our formalisation notes describe them" (l.246); context-string sentence hedged (l.248); Devevey "we have not read their formal game" (l.422); provenance comments (l.233–239, 423–425) | none of substance (the restoration at l.422, below, is next to it) | Read Janneck ePrint 2025/1844 (Def. 17, Fig. 8) and Devevey et al.'s Hybrid EU-CMA game: **Nitai (browser)**. Comment TODOs at l.237, l.291; refs.bib l.108, l.124 |
| S6 Thm 6(c) quantifies over a class | Applied (l.115; remark l.288) | none | none |
| N1 fixed depth | Applied (l.63) | none | none |
| N2 Ed25519 1 − δ | Applied (l.63) | none | none |
| N3 extractCollision | Applied (l.144). Checked this pass against `MerkleTree.lean` l.109–113: interior-node collision if `findCollision` finds one, otherwise `(leafInput B i, leaf m)` | none | none |
| N4 randomised leaves not mechanised | Applied (l.160) | none | none |
| N5 decidability and inhabitedness | Applied (l.115, l.402). Checked this pass: Thm 9 also needs these side conditions (`Renewal/NonVacuity.lean` l.307, 338, 372), so listing it is correct | none | none |
| N6 existential witnesses | Applied (l.354, l.385) | none | none |
| N7 cut lemma | Applied ("related event"), but it named only conditions on the handlers. `prEvent_run_le_cutWhen` (`Renewal/Cut.lean` l.86–98) also assumes `hpure` and `hstop` on the events | l.89: "under hypotheses on the oracle handlers and on the two events" | none |
| N8 [0,1] typed in ℝ≥0∞ | Applied (l.109) | none | none |
| N9 CI path filter | Applied (l.479); confirmed against `.github/workflows/lean.yml` (push and PR path filters, plus `workflow_dispatch`) | none | none |
| N10 modified ERS analogy | Applied (l.392) | none | none |
| N11 Appendix D bytes | Current wording kept, which ref10 allows (l.207, 213, 415) | none | Optional: transcribe the M′ hex dumps into Lean: **C (optional)**; comment TODO at l.214 |
| N12 bib fields | Applied: firsov20 pp. 244–257 (refs.bib l.290), mathlib20 pp. 367–381 (l.402), rfc10073 DOI (l.89, re-confirmed via Crossref this pass), rogaway06 note on the Crossref title (l.184–187; title with subtitle kept). lean4's volume not fixed | refs.bib l.379–387: `lean4` series LNCS → **LNAI** 12699, from the chapter's first-page footer ("CADE 2021, LNAI 12699, pp. 625–635"), opened this pass | Optional: bsr24's volume comment still says "not opened" (ref10 confirmed it via dblp) |

## Findings outside ref10 (fixed in this pass)

| ID | Problem | Fix |
|---|---|---|
| X1 | **Regression in b0d0127.** In related work, "Hybrid signatures", the last two sentences ("RFC 10073 specifies … sketches …"; "Our games follow …; our contribution is …") ended up on a `%` comment line and were missing from the PDF (checked with `pdftotext`). They were in the 840cb05 PDF | l.422: both sentences restored, unchanged from 840cb05. The provenance comment now follows them (l.423–427) |
| X2 | Contributions item 2 said "The bounds and attacks also hold … in the RFC's order". Ref10's Claims vs Lean, and `Rfc10073/RfcOrder.lean`, show that only seven statements are proved in RFC order. Thm 4(b) with the Label recognizer and Thm 6(c) are not | l.87: "Seven of these statements, listed in Section 4 and including the EUF-CMA bound and both δ-attacks, are also proved … in the RFC's order". Narrower prose; no theorem changed |
| X3 | The CI sentence about 840cb05 (see B3) | l.479 |
| X4 | The intro comment pointed to "Section 8" for related work, which is §7 | l.95–96 (comment only) |

No mathematical statement was weakened or strengthened. X2, N7 and S1 (l.359) only make descriptive prose match the Lean statements.

## Other checks (task A.2, A.3)

- **Lean names.** The paper cites 154 distinct `\lean{…}` names, 174 occurrences outside comments. 150 resolve directly: 146 in `LeanRecords/`, plus 4 in VCVio at the pinned checkout (`simulateQ`, `SignatureAlg.unforgeableExperiment`, `PerfectMerkleTree.findCollision`, `HashAndSign.unforgeableAdvantage_le`). The 4 abbreviated forms also resolve: `_right`, `_left`, `queryCount_main`₁/₂ and `wnsAdvantage_le`₁/₂. Every cited theorem is in `scripts/PrintAxioms.lean`, which has 456 entries and no duplicates. Every module named in Table 1 and in the text exists, and the per-module gate counts reproduce exactly (18/12/28/93/20/35/70/22/60/16/57/21/4). `LeanRecords/` has 22 modules and 10,739 lines.
- **CI.** Checked with `gh api`:
  - 48232045940 (push, a6a7f91): success, both jobs green, lean-records log "check_axioms: OK, 456 theorems".
  - 48233738261 (840cb05): the same.
  - 48239168158 (b0d0127): the same. Not cited as a release run (comment only).
  - A `pull_request` run, 48239203423, also exists on b0d0127 (success). That implies an open PR, although HANDOFF §1 says none is open.
- **Claims against HANDOFF §5 and ref10's Claims vs Lean.** I checked the abstract, introduction, contributions and §6, which stands in for the conclusion because the paper has none.
  - None of the claims HANDOFF §5 forbids appears: no "first proof" (l.105 disclaims it), no quantum-security claim (l.117 is a labelled, unmechanised expectation), no "mechanised RFC 10073/4998", no SUF or NS for dual anchoring (l.79, l.177), no runtime or tightness claims, AI reports labelled (l.415, l.485), no author-review claim (l.487).
  - The "to our knowledge" sentence (l.105) is HANDOFF §5's wording verbatim, with its four companions.
  - The only mismatch with Claims vs Lean was X2.
  - Observation for Nitai, not changed because it is mandated wording: "on-paper proofs exist for every item" cites `rfc10073`, which l.422 says only *sketches* its properties.
- **Concurrent edits by other processes.** The tree was clean when this pass started. By its end, other processes had modified these files, and I left all of them untouched:
  - `paper/scripts/case_study.py` and `paper/scripts/params.py` (at 10:16 SAST);
  - `CITATION.cff`, `README.md`, `docs/latticecore-architecture.md`;
  - `lean-batching/LeanBatching/RealOptimum.lean`, `lean-batching/README.md`, `lean-records/README.md`;
  - an untracked `paper2/LICENSE`.

  This pass changed only `paper2/main.tex`, `paper2/refs.bib`, this file, and the build outputs `paper2/main.{pdf,bbl,blg}`.
- **HANDOFF.md is stale.** It still says "Last updated … at 437d00a" and "Ref10's findings are in no commit yet". I did not edit it.

## Build (`cd paper2 && make`)

- latexmk exit 0, 23 pages.
- 0 LaTeX warnings: no undefined references or citations, no errors. BibTeX: 0 warnings.
- No overfull boxes. Two underfull boxes (badness 4927 and 10000) are in the bibliography, `main.bbl` l.218–223: the `vcviorepo` entry with its 40-character commit hash. They were present before this pass (old `main.bbl` l.209–214).

## Open markers after this pass

- Visible `\nitaitodo`: l.445 (B1), l.487 (B2).
- Comment TODOs in main.tex: l.97 (VCVio PR scan, Wathiqa), l.214 (Appendix D), l.237 (Janneck), l.291 (Devevey).
- Comment TODOs in refs.bib: l.28 (paper 1 ePrint), l.108 (Janneck), l.124 (Devevey), l.270 (Wathiqa).
- Nothing added in this pass is UNVERIFIED.

## Addendum (9 December 2026, after the re-review)

A fresh referee re-reviewed this pass (`paper2-reref-20261209.md`). Corrections to the table above: the B3/X3 sentence ("the latest commit that changes a Lean source file") was already false when committed, because `b2663bb` changes `lean-batching/`; it is now replaced by wording that does not go stale (R1). The N5 list missed Theorem 11(b)–(c) (R3, now added). The edits described above as uncommitted are in `640eae5`. R2, R4, R6, R8, R9, R10 and R5 (pre-print URL for `firsov20`) are applied too; R7 is left to Nitai (HANDOFF §5 wording). BHMS17's figure and theorem numbers are now cited to the ePrint full version (`bhms17full`), where Fig. 5 and Thm 6 are found (`../prior-art/open-checks-20261209.md` §2).
