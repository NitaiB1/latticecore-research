# Paper 2: final pre-release referee report (9 December 2026)

Referee: an independent, adversarial AI agent. I did not write paper 2, its Lean code or any earlier report. I changed no git state and edited no paper, bib, Lean or script file. I wrote only this report. Scratch files (a copy of `paper2/` for the build, one Lean scratch file, the regenerated Appendix D literals and my Python helpers) are under `/tmp/ref14/`, outside the repository.

Reviewed: `paper2/main.tex` and `paper2/refs.bib` at HEAD `0659828`. The working tree's paper files equal HEAD; the only uncommitted change in the repository is to `release/make_release_tree.py`. I also checked `lean-records/` at HEAD (24 modules). The release tree built from HEAD has the same `paper2/main.tex` and `refs.bib`.

## Verdict

**Minor fixes, no blockers.** Every numbered result and every `\lean{...}` citation names an existing declaration, and the declaration says what the text says (equivalent, or Lean is stronger). That includes everything changed today. Every count matches the files except one line count (F1). The CI paragraph is accurate and will not go stale.

What remains before posting:

- four cheap wording fixes (F2–F5);
- the line count (F1);
- the release steps that are expected anyway: the author statement, making the repository public, tag `v1.0`, citing the release CI run, and deleting the two author-facing markers (F7, F8).

F2 is a real error in a remark that is not mechanised: the qualifier is the wrong way round. F3 and F4 misdescribe the hypothesis of Theorem 6(c) (`thm:sns-ml`(c)).

## Findings

| ID | Severity | Location | Problem | Exact fix |
|---|---|---|---|---|
| F1 | should-fix | §8 "Contents", l.407 | "11{,}658 lines of Lean in 24 modules" was true at `be1556d` and `d9e0f8c`. `0659828` added docstring lines to `DualAnchorP1.lean` (+5), `MerkleBatch.lean` (+2) and `Renewal/LiteralPST.lean` (+2 net), so `LeanRecords/` now has **11,667** lines (`wc -l`, 24 files). | Write "11{,}667". Recompute at the tagged commit. |
| F2 | should-fix | §4.4 "Hypotheses and non-vacuity", l.267 | "under key reuse, with a stand-alone signer that signs Prefix-led messages, Theorem 4(a) would fail" (`thm:wns`(a)) has the qualifier backwards. R_Prefix flags Prefix-led messages, so stand-alone signatures on them cannot win the weak game. What breaks Theorem 4(a) is one stand-alone Ed25519 signature on any message that does **not** start with Prefix. The game has no freshness condition, so that pair wins outright. (Prefix-led stand-alone signers for *both* components would instead threaten the composite's EUF-CMA, which is the RFC's §9.3 concern.) The sentence predates `840cb05`, and no earlier report caught it. | Replace with: "under key reuse, Theorem~\ref{thm:wns}(a) would fail: one query to a stand-alone Ed25519 signer under the composite's key, on any message that does not start with $\Prefix$, gives an accepted pair that $R_{\Prefix}$ does not flag." |
| F3 | should-fix | §6, "Abstract components", l.378 | "Their security is how one reads the bounds, not a hypothesis of any theorem." This is false for Theorem 6(c). `snsSecure_mldsa_policy_iff` assumes `heuf : ∀ B ∈ 𝓑, Adv_euf(B) ≤ ε`, and §2 itself calls this "the one exception". The sentence predates `840cb05`. | "…not a hypothesis of any theorem, except that Theorem~\ref{thm:sns-ml}(c) assumes a bound on the EUF-CMA advantage of every forger in a class $\mathcal F$ (Section~\ref{sec:prelim})." |
| F4 | should-fix | Intro, bullet 2, l.80 (wording from `8f9ea3a`) | "it holds, for forger classes that also contain the one-query attack" puts strip_ML in the forger class 𝓑 (= ℱ). In Lean, `hstrip : stripML … ∈ 𝒜` is about the *adversary* class (𝒮); ℱ only has to contain the reductions (`hred`). The re-review's R4 asked for "adversary classes". | Replace from "with ML-DSA" to "as a context" with: "it holds for every adversary in a class that contains the one-query attack exactly when the composite's label is refused as a context, provided ML-DSA is $\delta$-complete and $\varepsilon$-EUF-CMA over (message, context) pairs against a class of forgers that contains the reductions of those adversaries, with $\varepsilon+\delta<1$". |
| F5 | should-fix | §6 "Correspondence", l.385 | "Their other requests are met as follows: … of the two references to be read by hand, Janneck's games are cited to Definition 17 and Figure 8 …". The request was a reading by hand. That has not happened: the Janneck numbering rests on an AI agent's reading of a cached ePrint PDF, and Devevey et al.'s formal game is unread. "Met" overstates. | "Their other requests are addressed as follows: …; and, of the two references they asked to be read by hand, Janneck's games are cited, as read by an AI agent, to Definition~17 and Figure~8 of the ePrint version, while …". Keep the current wording only if the author statement records a reading by hand. |
| F6 | nit | §6 "Correspondence", last sentence | The gaps report "found no problem in the Lean". In fact it accepted the Lean with no blockers but raised items about Lean docstrings and provenance (S6, N2–N4), since fixed. | "…found no error in the Lean statements or proofs, and this version makes the changes of wording it asked for." |
| F7 | release (expected) | §6 "Correspondence"; §8 "Location", "Continuous integration"; `refs.bib` `paper1` | The repository is not public yet (`gh api`: `"visibility":"private"`), and it has no tags. The text already asserts "the artefact is public … at the release tag … which also cites the continuous-integration run on the tagged release" and "checked at the tagged release". The four cited runs and commits (`a6a7f91` … `12d8087`) resolve only in *this* repository. If the public release is a fresh history assembled by `release/make_release_tree.py`, they will not exist there. | Before posting: (i) make this repository public, keeping its history. If a fresh history is used instead, delete the CI sentences about the four earlier runs and cite only the release run. (ii) Tag `v1.0` at a commit whose `lean-records/` sources are the ones counted (24 modules, 496 gate lines, F1). (iii) Fill the one `% RELEASE-RUN` marker (l.440) with that run. Run 48274434024 (push of HEAD `0659828`) succeeded with `check_axioms: OK, 441` / `OK, 496`. It is citable if the tag's Lean sources equal HEAD's. |
| F8 | should-fix (at release) | l.51–52, l.440 | After the author statement is written, the to-do macro definition and its comment ("Visible to-do markers for the author.") stay in the source. The repository's own release scan forbids the macro's name outside `research/reviews/`, so `paper2/main.tex` keeps failing that scan. The `RELEASE-RUN` comment is likewise author-facing. | Delete l.51–52 when l.445 is replaced. Delete l.440 when the run is cited. |
| F9 | nit | Lemma 2(c) (`lem:encoding`(c)), leanref l.197 | Two clauses of (c) have no direct citation. "The digest literal δ₀ … is the printed PH(M)" is `AppendixD.sha512Example_eq_phD`; `appendixD_bytes` implies it only through injectivity. "M' is by definition the instance at Label" is `AppendixD.mPrime_eq_mPrimeWith`. | Add `\lean{AppendixD.sha512Example_eq_phD}` and `\lean{AppendixD.mPrime_eq_mPrimeWith}` to the (c) list. |
| F10 | nit | §6 "Mechanised", l.372 | "Every numbered result … is a Lean theorem, under exactly the hypotheses stated with it". For Lemma 2(c), that the Lean literals *are the RFC's printed bytes* rests on the extraction script, not on Lean. §4.1 says so, but §6 does not. | After "Lemmas~\ref{lem:binding} and~\ref{lem:encoding}" add: "(for Lemma~\ref{lem:encoding}(c), that the Lean byte literals are the RFC's printed bytes is established by the extraction script of Section~\ref{sec:composite})". |
| F11 | nit | §2 "How the theorems are stated", l.102 | `prop_dual_composite` and `prop_dual_record_composite` also need `[DecidableEq Γ]` (application contexts). The list of types with decidable equality does not name contexts. | "(of messages, contexts, batch identifiers, data, digests, encoded hash inputs or signatures)". |
| F12 | nit | `refs.bib` `bhms17full` note | The note says "Extended version of the PQCrypto 2017 paper". The ePrint page calls it "Major revision. PQCrypto 2017". The cited numbers (Fig. 5, Thm 6) are right. | "ePrint version (a major revision) of the PQCrypto 2017 paper; the figure and theorem numbers we cite are those of this version". |
| F13 | nit | l.248–253 (leanref of Theorem 5, `thm:sns-ed`) | Underfull `\hbox` (badness 10000) in the fresh build. Cosmetic. | Optional: allow a break, e.g. `\allowbreak` between the (a) and (b) groups. |
| F14 | nit (pre-existing) | `refs.bib` `devevey26`, `xmss23` | `devevey26` has `series = {LNCS}` but no volume; `xmss23` has no volume or pages. | Add them if known, or drop `series` from `devevey26`. |

## 1. Lean correspondence

**Citations.** `main.tex` has 189 `\lean{…}` occurrences, 167 distinct names. All of them exist:

- 161 resolve to declarations in `LeanRecords/` through my namespace-aware index. The short forms `_left`, `_right`, `rfcLabel_eq_ascii` and similar resolve to siblings of the declaration named just before them.
- `Composite.queryCount_main` and `wnsAdvantage_le` carry the subscripts ₁ and ₂ in the source (`Composite.lean` l.2004 and l.2018; `NonSeparability.lean` l.289 and l.375).
- `simulateQ`, `unforgeableExperiment`, `HashAndSign.unforgeableAdvantage_le` and `PerfectMerkleTree.findCollision` exist in VCVio at the pinned `3bfc878`.

**Numbered results.** I opened every theorem cited for Lemmas 1–2, Propositions 1–5 and Theorems 1–11 and compared hypotheses and conclusions. Matches include:

- `MerkleBatch.advantage_le`; `DualAnchor.*`; `prop_dual`, `_record`, `advantageMessage_le_advantageRecord`;
- `Rfc10073.unforgeableAdvantage_le`, `complete_scheme`; all wNS and sNS statements; `snsSecure_mldsa_policy_iff` (`hred`, `heuf`, `hstrip`, `Complete δ`, `ε+δ<1`);
- `Renewal.advantage_le`, `reduction_eq_of_cut_eq`, `reduction_isQueryBoundP`, `honest_*`, `advantage_forger_eq_one`, `one_le_sum_reduction_forger`, `advantage_backdate_*`, `reduction_backdate_eq_idle`, `exists_late_policy_counterexample`;
- `Hashed.hadvantage_le` (with `[NeZero m]`), `hreduction_isQueryBoundP`, `hhonest_*`, `hadvantage_backdate_eq_one`, `hadvantage_collide_eq_one`, `exists_late_hash_policy_counterexample`;
- `prEvent_run_le_cutWhen`.

Each states what the text says, up to the side conditions of §2 (F11 is the one gap there). The only wording problems are in the prose around Theorem 6(c) (F3, F4) and in the remark of F2, which is not mechanised.

**Today's text, item by item:**

- **Lemma 2(c) and the Appendix D paragraph: equivalent.** `mPrimeWith_appendixD_emptyCtx` and `_ctx` are the 130- and 138-byte equalities for the printed label, `PH(M)` and contexts. `appendixD_bytes` adds `rfcPrefix = prefixD` and the library constants. `mPrime_example` is the 127-byte vector. The Lean is about the library's `mPrimeWith`, and `mPrime = mPrimeWith rfcLabel` holds by `rfl`.
  - `scripts/appendixD_extract.py` is committed, and it does what the paragraph says. I re-ran it on a copy of the RFC text: every check printed OK, including `hashlib` SHA-512 = printed `PH(M)` = `sha512Example`. All six literals it generated equal those in `AppendixD.lean`, byte for byte.
  - The RFC has exactly two Appendix D examples, both with the ECDSA-P256 label, and full test vectors in Appendix E. The section numbers used in the text (2.2, 6, 9.2.1, 9.2.3, 9.3, 9.4) match the RFC text.
  - Sensitivity, checked in scratch with `decide`: `mPrimeWith rfcLabel emptyCtx sha512Example ≠ mPrimeDEmpty`.
- **B_sig query count: equivalent; Lean slightly stronger.** In Lean the hypothesis covers only hash keys in the support of key generation. `(sigReduction …).main = reductionMain …` holds by `rfl` (scratch), so the count is about the reduction in Theorem 1's bound (`thm:beuf`). The §6 claim that this also covers B_sig in Theorem 2(b) (`thm:dual`(b)) holds, because the theorem is generic in the root scheme.
- **Composition paragraph (§3.4): equivalent.** `prop_dual_composite` gives exactly min{min{B₁(B_P), B₂(B_P)}, B_A} + Adv_cr(H, C(B_P)) + Adv_cr(treeHash, C), under `hR`, `hT` and `henc`. `prop_dual_record_composite` is the same bound for `advantageRecord`. In `prop_dual_lcH1`, `Fmt_inj` discharges `henc`. The anchor signs the same `Γ × Mc` messages, as "root messages are then composite messages" says.
- **Literal-PST paragraph (before Theorem 9, `thm:hash-renew`): accurate.** `hadvantageLit_renewForge_eq_one` has the hypotheses listed. It needs no collision hypothesis, so it is stronger than "the adversary just described". `hadvantage_renewForge_eq_zero` needs only `hpol h ≤ t₀`.
  - The toy instance is exactly as described: one perfectly complete service that anyone can forge, constant hash 0, `pol = brk`, `hpol = hbrk`. B'₀ outputs a default pair that does not verify. The reductions on the right-hand side are those of `hadvantage_le`.
  - The disclaimer that the result "says nothing about bounds with other reductions" is present.
- **§6 and Correspondence.** Consistent with the Lean, except F3, F5, F6, F7 and F10. The statement that no Lean report found a blocker matches `lean-records`, `dualanchorp1`, `composite`, `rfc10073`, `renewal` and `gaps`. The two wording blockers of the `lean-records` report are as described.
- **Abstract and contributions: accurate.** "Reproduces byte for byte the two example representatives … (which use the label of its ML-DSA-65/ECDSA-P256 composite)" matches. So does the query-count clause, and `not_hadvantageLit_le` as "fails for our reductions".

**leancheck** (`leancheck lean-records <file>`):

- `Rfc10073/AppendixD.lean`, `Renewal/LiteralPST.lean`, `DualAnchorP1.lean` and `MerkleBatch.lean` at HEAD: exit 0, no output.
- Scratch file `/tmp/ref14/scratch.lean`: exit 0. `#print axioms` for `appendixD_bytes`, `queryCount_sigReduction_le`, `prop_dual_composite`, `prop_dual_lcH1`, `not_hadvantageLit_le` and `exists_literal_verifier_counterexample` lists only `propext`, `Classical.choice` and `Quot.sound`. `sha512Example_eq_phD` depends on no axioms.

## 2. Counts (recomputed)

| Claim | Text | Files | |
|---|---|---|---|
| Modules in `LeanRecords/` | 24 | 24 (`find … -name '*.lean'`) | OK |
| Lines | 11,658 | 11,667 at HEAD (11,658 at `be1556d`) | **F1** |
| Gate lines | 496 = 492 + 4 | 496 `#print axioms` lines, 496 distinct; 4 VCVio | OK |
| Table 1, per row | 20, 12, 35, 93, 20, 35, 70, 22, 9, 60, 16, 57, 21, 22, 4 | identical (each gate name mapped to its declaring file) | OK |
| Seven RFC-order statements | 7 | 7 `rfcOrder_*` theorems cited | OK |
| Lemma 2(b), (d) sizes | 127+\|c\|; 3,309+64; 1,952+32 | `length_mPrime`; `mldsa65SigLen` and related constants | OK |
| Pins | Lean v4.36.0; VCVio `3bfc878…`; Mathlib v4.36.0 `fc4f59e5` | `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | OK |
| Pages | — | 25 (fresh build) | — |

## 3. CI

Checked with `gh api …/actions/runs?per_page=20`, the jobs of each run, and `…/jobs/<id>/logs | grep check_axioms`:

| Run | Commit | lean-batching | lean-records | Text |
|---|---|---|---|---|
| 48232045940 | `a6a7f91` | success, OK 436 | success, OK 456 | "built both projects and passed both axiom gates": OK |
| 48233738261 | `840cb05` | success, OK 436 | success, OK 456 | OK |
| 48262601663 | `911075b` | success, OK 441 | success, OK 456 | "441 … and 456": OK |
| 48270887672 | `12d8087` | success, OK 441 | success, OK 496 | "441 … and 496": OK |
| 48274434024 | `0659828` (HEAD) | success, OK 441 | success, OK 496 | not cited (see F7) |

Further checks:

- `git diff --stat` between `a6a7f91`, `840cb05` and `911075b` shows only `lean-records/README.md`, so "sources … the same at these three commits" holds.
- `be1556d` is an ancestor of `12d8087`, and it is the commit that adds the 40 gate lines.
- The workflow's path filters are as the text describes.
- No "latest"-type wording remains. There is exactly one `% RELEASE-RUN` marker (l.440).

## 4. References

**Opened, changed since `840cb05`:**

| Key | Result |
|---|---|
| bhms17full | **Verified.** ePrint 2017/460 page and PDF: Fig. 5 is the τ-non-separability experiment with a recognizer; Thm 6 is EUF-CMA of the concatenation combiner if either component is; §4.1 says it is neither 1- nor 2-non-separable; §4.4 discusses labels. Citing sentences in §3.3, §4.2 and §4.3 are supported. Note wording: F12. |
| firsov20 | **Verified.** ePrint 2020/028 and Crossref give the author order Firsov, Buldas, Truu, Laanoja, CPP 2020, pp. 244–257. In the authors' pre-print, §3.1 is the idealised repository (a finite map, no Merkle tree) and §7 lists Merkle aggregation per round as future work. The §7 sentence is supported. |
| firsov21 | **Verified.** ePrint 2021/528 (EasyCrypt; tag system from one-time signatures; "IEEE CSF 2021"). Crossref gives 2021 IEEE 34th CSF, pp. 1–13, IEEE, June 2021. The code repository README describes an "ideal model" of timestamping and trees after Merkle and Goldreich. The README does not say what the leaves hold; "one-time keys" is the natural reading of an OTS authentication tree and agrees with the earlier report's reading of the slides. |
| devevey26slides | **Verified.** Title, the three authors and 22 July 2026 match. The "Backward Compatibility" slide has traditional and PQ key generation, a traditional and a hybrid signing oracle (a PQ oracle may be swapped in or added), forgery on a message not queried to that scheme's oracle, and "Stronger than non-separability". The meeting (IETF 126, CFRG) is taken from the URL, as the bib comment says. |
| devevey26 (abstract) | **Verified.** Hybrid EU-CMA covers cross-protocol, separability and recombination attacks; Fiat–Shamir from two identification schemes. |
| lean4 | **Verified.** The KIT PDF footer reads "CADE 2021, LNAI 12699, pp. 625–635". |
| rfc10073 (DOI) | **Verified.** Crossref record for 10.17487/RFC10073: title, the five authors, RFC Editor, November 2026. Content checked against the RFC text (see §1). |
| rogaway06, mathlib20 (pages) | **Verified.** Crossref gives pp. 211–228 and pp. 367–381. |
| janneck25 | ePrint page **verified**: title, Ruhr University Bochum, "major revision of an IACR publication in EUROCRYPT 2026", revised 2026-02-27. **Def. 17 and Fig. 8 UNVERIFIED** by me: the PDF is robots-blocked and the Springer chapter page is blocked. |
| karagiannis26 | **UNVERIFIED.** arXiv was rate-limited on two tries; a DataCite record request got no answer; a web search did not find the paper. |
| paper1 | **UNVERIFIED** as a public reference: the repository is not public and the tag `v1.0` does not exist yet (F7). The title matches `paper/main.tex`. |

**Spot checks of other entries:**

- rfc9955: **verified** (July 2026, Informational, §1.3.3 weak and §1.3.4 strong non-separability).
- zain26: **verified** (Barkhausen Institut; EasyCrypt; FS-FS shared challenge after Bindel–Hale; EUF-CMA; ROM; last revised 2026-09-01).
- ghinea22: title, authors and venue **verified**; Def. 4 not checked.
- bsr24: title and authors **verified**; Fig. 3, Def. 3.2 and Thm 5.1 not checked (abstract page only).
- geihs18 and wathiqa02: **UNVERIFIED**. The fetches of their pages were not permitted in this run.

The bibliography has 33 entries, and all 33 are cited.

## 5. Release hygiene and claims

- **Build.** I built a copy of `paper2/` in `/tmp` with `make` (latexmk): exit 0, 25 pages, no LaTeX or BibTeX warnings apart from F13. The text of the committed `main.pdf` equals the fresh build, and `main.bbl` is identical. The PDF has no local paths.
- **Comments.** The only `%` comments are l.48 (macro note), l.51 (F8) and l.440 (`RELEASE-RUN`). The internal provenance comments of earlier drafts were removed, and no prose was lost: every removed non-comment line has a replacement.
- **TODOs.** The only TODO is the author statement (l.445), as expected. `refs.bib` comments are verification notes, with no TODOs and no internal paths.
- **Repository URL and tag.** `https://github.com/NitaiB1/latticecore-research` and `v1.0` agree across §8, `refs.bib` `paper1`, paper 1's `\artefactversion` and `CITATION.cff`.
- **Claims.**
  - There is no "first proof" claim. "To our knowledge … first machine-checked proofs" is kept, followed by "We do not claim the first proofs".
  - There is no "quantum-proof". There is no quantum-security claim for a mechanised result: the §2 expectation about quantum adversaries is labelled "not mechanised", and §6 states that no result is post-quantum.
  - RFC 10073 is described as "the RFC 10073 composite with abstract components", and §6 says RFC 4998 and RFC 3161 are not mechanised.
  - There are no runtime facts.
  - The AI assistance disclosure is accurate and makes no claim that the author reviewed anything.

## What I ran

- `git log`, `git show --stat`, `git diff` (word diff of `8f9ea3a..0659828` and `840cb05..HEAD` for `paper2/`), `git merge-base --is-ancestor`, `git ls-files`, `git check-ignore`.
- A Python index of `LeanRecords/` declarations by namespace, used to resolve all cited names and to map the 496 gate names to files.
- Signature extraction for every cited theorem, and reading of `AppendixD.lean`, `Encoding.lean`, `MerkleBatch.lean` (l.340–418), `DualAnchorP1.lean` (l.640–1018) and `LiteralPST.lean` in full.
- `leancheck lean-records <file>` on the four changed modules and on `/tmp/ref14/scratch.lean`.
- `python3 -I lean-records/scripts/appendixD_extract.py <rfc10073.txt> <Encoding.lean> /tmp/ref14/lits.lean`, then a comparison of its literals with `AppendixD.lean`.
- `wc -l` at `be1556d`, `d9e0f8c` and HEAD.
- `gh api` for the repository, its tags, the runs, the jobs and the job logs.
- `make` in a copy of `paper2/`, then `pdftotext` and `diff` against the committed PDF.
- `grep` scans of `main.tex` and `refs.bib` for comments, TODOs, paths and claim wording.
- WebFetch on the references listed in §4.

## Fixes applied (9 Dec)

An AI agent applied these fixes to `paper2/main.tex` and `paper2/refs.bib` only. It read the Lean declarations that each fix describes (`snsSecure_mldsa_policy_iff`, `wnsExperiment`, `Rprefix`, `wnsAdvantage_ed25519_le`, `AppendixD.lean`, `prop_dual_composite`, `prop_dual_record_composite`).

| ID | Change |
|---|---|
| F1 | §8 "Contents" now says 11,667 lines. Recomputed at the current tree: `git ls-files` over `lean-records/LeanRecords` gives 11,667 lines in 24 `.lean` files, with no untracked `.lean` files. The other counts were not touched; 496 gate lines confirmed. |
| F2 | §4.4: the key-reuse remark now says that one stand-alone Ed25519 signature, on a message that does not start with Prefix, gives a pair that R_Prefix does not flag. Since the wNS game has no freshness condition, that pair wins (checked against `wnsExperiment`). |
| F3 | §6 "Abstract components" now names the exception: Theorem 6(c) assumes the EUF-CMA bound for every forger in 𝓕 (`heuf`). |
| F4 | Intro bullet 2 now uses the referee's wording. The one-query attack is in the *adversary* class (`hstrip`), and the forger class only has to contain those adversaries' reductions (`hred`). |
| F5 | Correspondence now says "addressed", not "met". It says that Janneck's games are cited, as read by an AI agent, to Definition 17 and Figure 8 of the ePrint version, and that Devevey et al. is described only from the abstract and the authors' slides. |
| F6 | The last sentence of Correspondence now says that the report found no error in the Lean statements or proofs. |
| F7 | Every hash of a commit in this repository and every CI run ID was removed, along with the sentences that relied on them. That covers the four run URLs and `a6a7f91`, `840cb05`, `911075b`, `be1556d` and `12d8087`. The CI paragraph now describes the workflow and its failure condition, and says that release `v1.0` of the public repository was built and checked by it. The single `% RELEASE-RUN` comment is on the line right after that sentence. "Location" now says the results are checked at the tagged release `v1.0`. Still to do at release: make the repository public, tag `v1.0` and cite the run. |
| F8 | Deferred, as instructed: the to-do macro and the author-statement marker stay for now. |
| F9 | Added `AppendixD.sha512Example_eq_phD` and `AppendixD.mPrime_eq_mPrimeWith` to the Lemma 2(c) leanref. Both are in the axiom gate. |
| F10 | §6 "Mechanised" now says that, for Lemma 2(c), the extraction script (not Lean) establishes that the Lean byte literals are the RFC's printed bytes. |
| F11 | §2: "contexts" added to the list of types with decidable equality. `prop_dual_composite` and `prop_dual_record_composite` take `[DecidableEq Γ]`. |
| F12 | The `bhms17full` note now calls it the ePrint version (a major revision) of the PQCrypto 2017 paper. |
| F13 | The underfull box was in `main.bbl` (lines 248–253, the `vcviorepo` entry), not in the Theorem 5 leanref. The commit hash in that entry is now wrapped in `\nolinkurl`, so it can break across lines. The fresh build has no underfull or overfull boxes. |
| F14 | `devevey26`: added `volume = {16492}`, from the book DOI in Crossref (PQCrypto 2026 Part II) and booksellers' listings of that volume. `xmss23`: added `volume = {14085}`, from library catalogue records for CRYPTO 2023 Part V, and `pages = {421--454}`, from Crossref. Source comments added in `refs.bib`. |

**Build** (`cd paper2 && make`): exit 0, 25 pages. No undefined references or citations, no overfull or underfull boxes, 0 BibTeX warnings.

**Scans.** `release/make_release_tree.py` scans the committed HEAD, so it still reports the old `paper2/main.tex` lines. Its checks were therefore also run on the edited working-tree `main.tex`, `refs.bib` and `main.pdf`: the forbidden patterns, 7-hex-digit words that match `git rev-list --all`, and 11-digit numbers starting with 4. The only hits are the two expected `nitaitodo` lines (macro and author statement). The HEAD scan also flags private commits and run IDs in `lean-batching/README.md` and `lean-records/README.md`. Those files are outside this fix's scope and still need the same treatment before release.
