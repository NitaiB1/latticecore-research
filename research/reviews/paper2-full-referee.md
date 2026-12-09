# Referee report: paper 2 as a whole (`paper2/main.tex`, draft of 9 December 2026)

Referee: ref10. I worked independently and adversarially on 9 December 2026, and I did not write the paper or the Lean code. I changed no git state and edited no library, paper, script or spec file. I created three files: this report, `lean-records/drafts/scratch_ref10.lean` and `lean-records/drafts/scratch_ref10_axioms.lean`, plus scratch output under `/tmp/ref10/`.

The paper is "Mechanised security for long-lived signed records: batch signatures, hybrid non-separability and renewal chains in Lean 4" by Nitai Baboolal. Its theorems are checked in `lean-records/` (Lean v4.36.0, VCVio `3bfc878`). The sources have not changed since commit `a6a7f91`, which the paper cites: `git diff --stat a6a7f91 HEAD -- lean-records` shows only `README.md`.

## Verdict

**Minor revision of the content. The draft is not releasable until its own TODOs B1–B3 are closed.**

- I found no false mathematical statement and no mismatch between a numbered result and its Lean declaration. Every numbered result in Sections 3–5 matches its cited Lean theorem clause by clause: same model, same hypotheses (up to the decidability and inhabitedness side conditions in N5), same conclusion.
- The scope qualifiers that `HANDOFF.md` §5 and the earlier reports demand are in the body text:
  - classical adversaries only;
  - no running times;
  - abstract components;
  - RFC 10073 bytes exact, but no RFC-printed vector is checked;
  - TS-LTIS/PST-style renewal, not RFC 4998, with the D8 interface deviation;
  - the qualifiers of the ML-DSA iff.
- The remaining problems are of three kinds:
  - release items the author has already marked as TODOs (B1–B3);
  - places in the abstract, the introduction and §6 that drop side conditions the body states (S1–S3);
  - provenance of two references (S5).

**BLT question (`HANDOFF.md` §4.2).** Firsov, Buldas, Truu and Laanoja (CPP 2020) do **not** mechanise hash-tree aggregation. I read the authors' pre-print, which is linked from the CPP 2020 program page.

- The timestamping service is an idealised repository, a finite map from times to stored values (§3.1).
- There is no Merkle tree and no per-round aggregation in the formal model.
- §7 lists storing several entries per round, combined into a Merkle tree, as future work.

The CSF 2021 follow-up (Firsov, Lakk, Truu) also uses an ideal timestamp model. Its Merkle structure is over one-time keys, not over signed messages. So BLT does not affect the claim "to our knowledge, the first machine-checked proof of BEUF-CMA for a Merkle batch signature".

The second check of §4.2, a scan of VCVio's pull requests, is still incomplete:

- GitHub's PR list is robots-blocked for the fetch tool, and the `gh` API is not enabled for VCVio in this session.
- Web search found no batch-signature or signature-combiner PR. It found aggregate signatures (#961, BGLS and synchronized Pointcheval–Sanders), Merkle vector commitments with batch openings (#450, #1242) and synchronized signatures (#1119). None of these is a batch signature in the BSR sense.

---

## What I reproduced

| Check | Result |
|---|---|
| Gate count | `grep -c '^#print axioms' lean-records/scripts/PrintAxioms.lean` gives **456**, with no duplicates. Mapping each name to its defining module reproduces Table 1 row by row: 18 / 12 / 28 / 93 / 20 / 35 / 70 / 22 / 60 / 16 / 57 / 21 / 4. That is 452 project declarations plus 4 VCVio theorems. |
| Size | `LeanRecords/` has 22 modules and 10,739 lines, all imported by `LeanRecords.lean`, as §7 says. |
| Paper names in the gate | All 154 `\lean{...}` names in the paper exist. Every cited *theorem* is in the gate, including the subscripted `queryCount_main₁/₂` and `wnsAdvantage_le₁/₂`. The names not in the gate are definitions (`scheme`, `experiment`, `cutWhen`, and so on). |
| Full axiom gate | `drafts/scratch_ref10_axioms.lean` = `import LeanRecords` plus all 456 `#print axioms` lines. `leancheck … drafts/scratch_ref10_axioms.lean` returns 0. All 456 reports are present, and each is a subset of {propext, Classical.choice, Quot.sound}. No olean is older than its source. |
| Source scan | `check_axioms.scan_sources()` (pure Python, no Lean) returns clean. `grep` finds no `implemented_by`, `unsafe`, `opaque` or `extern` in `LeanRecords/`. |
| `#check` spot checks | `drafts/scratch_ref10.lean` checks `MerkleBatch.advantage_le`, `DualAnchor.advantage_le_right`, `DualAnchorP1.prop_dual`, `Rfc10073.unforgeableAdvantage_le`, `Rfc10073.snsSecure_mldsa_policy_iff`, `Renewal.advantage_le`, `Renewal.exists_late_policy_counterexample`, `Renewal.Hashed.hadvantage_le` and `Renewal.Hashed.hadvantage_collide_eq_one`. Each statement is as transcribed below. The same file proves `|M'| = 127 + |ctx|`, `|Label| = 30`, `|Prefix| = 32` and `|mPrimeExample| = 127` (by `rfl`/`decide`). It returns 0 after one fix to my own scratch (a `maxRecDepth` for the 127-byte `decide`). |
| Bytes | Independent Python check of the `Encoding.lean` literals: the Prefix is `b"CompositeAlgorithmSignatures2025"`, with the hex printed in RFC 10073 §2.2. The Label is `b"COMPSIG-MLDSA65-Ed25519-SHA512"`. `sha512Example = sha512(00..09)`, starting `0f89ee1f` and ending `…4c342f903533`, which matches the start and end of the PH(M) printed in RFC Appendix D. `mPrimeExample = Prefix‖Label‖00‖PH`, 127 bytes. |
| Build at `a6a7f91` | I did **not** run `lake build --wfail` (agent rules), and no CI run exists for `a6a7f91`. The claim "the build and the axiom check pass at that commit" rests on the commit message ("pass locally"). The two checks above are consistent with it. See B3. |

---

## Findings

| ID | Severity | Location | Finding | Fix |
|---|---|---|---|---|
| B1 | blocker (release) | §7 "Location", TODO | The artefact is in a private repository. There is no public URL, tag or archive, so a reader cannot check any claim of the paper. | Before release: a public repository, a tagged commit, and ideally a Zenodo/Software Heritage DOI. |
| B2 | blocker (release) | AI disclosure, TODO | There is no statement of what the author personally checked, and no statement of responsibility. `HANDOFF.md` §5 forbids implying checks the author has not done. The draft currently says it makes no such claim, which is honest but cannot be published as is. | The author completes the statement truthfully. |
| B3 | blocker (release) | §7 "Build and axiom gate", "Continuous integration" | "The build and the axiom check pass at that commit" is backed only by a local run. The last green CI run, 48180374772, predates §§4–5. I re-ran the full 456-entry gate against the current oleans, and it passes. That is not the `--wfail` build. | Insert a green CI run on the release commit. Until then, write "passed in a local build on 9 December 2026". |
| S1 | should-fix | Abstract (3); Intro bullet 3; §5.5 first paragraph | Two statements drop the attacks' side conditions. "A late policy admits a backdating attack that succeeds with probability one" needs a perfectly complete scheme and s_i ≤ b_i (Thm 9(a)); in the hashed game it also needs a hash still trusted at b_i (Thm 11(b)). The intro's "lets an adversary backdate a datum with certainty" has the same gap. The body (end of §5.5, and the remarks after Thms 9 and 11) states the conditions correctly. The renewal referee (S5) asked that sharpness be stated per policy and under its side conditions. | Add "(for a perfectly complete scheme with s_i ≤ b_i)" in the abstract, and "under the side conditions of Theorems 9 and 11" in the intro. |
| S2 | should-fix | Intro bullet 2 | "For ML-DSA EUF-CMA and complete, it holds exactly when the label is refused" states the iff without its qualifiers: ε-EUF-CMA over (message, context) pairs against a class containing the reductions, and δ-complete with ε + δ < 1. The abstract and Thm 6(c) have them. | Add "(over (message, context) pairs, δ-complete with ε + δ < 1; Theorem 6(c))". |
| S3 | should-fix | §6 "Correspondence" | (a) "Independent referee reports … All found no blockers" is inaccurate. `lean-records-referee.md` raised two **wording** blockers in the headline: the missing CR term, and the missing classical-only qualifier. Both are now fixed, and no report found a blocker in the Lean. (b) The reports were written by AI agents. That is disclosed only at the end of the paper, so a reader of §6 may take them for human review. | Write: "AI-agent referee reports (see the AI disclosure) … none found a blocker in the Lean; the two wording blockers of the lean-records report are fixed." Consider not citing repository-internal paths in the published paper. |
| S4 | should-fix | Intro TODO (lines 92–97); §8 "Mechanised signatures" | The BLT question is now answered (see the Verdict). The related-work sentence understates how far BLT is from batch signing. | Replace the TODO and extend the sentence: "…in EasyCrypt, with an idealised timestamping repository that stores one value per round; hash-tree aggregation is left as future work (their §7)". Optionally cite CSF 2021 (Firsov, Lakk, Truu; ePrint 2021/528), whose Merkle structure is over one-time keys. Keep "to our knowledge", and record the date and scope of the VCVio PR search (see the Verdict). |
| S5 | should-fix | §4.3 (game provenance); related work on Janneck and Devevey et al. | Janneck's ePrint PDF is robots-blocked, so in this run I could confirm only the title, author and EUROCRYPT 2026 line. Three statements therefore rest on the result-2 spec's stored copy: that the games are "Janneck's" weak/strong forms (Def. 17, Fig. 8 in the spec), that "Janneck's syntax has no context strings", and that Janneck credits SNS to Bindel–Hale. Devevey et al.'s formal game is likewise unread; only the key-reuse scope is confirmed, by the ANSSI announcement and the CFRG slides. Both points are already TODOs. | Read both by hand before submission (Nitai, browser). If unconfirmed, cite BHMS17 Fig. 5 as the primary game and Janneck as "see also". |
| S6 | should-fix | §2 "How the theorems are stated" | "Every security theorem below therefore has the form Adv(A) ≤ Σ Adv(R_j(A))" is contradicted by Thm 6(c). Its hypothesis is "Adv^euf(B) ≤ ε for every B ∈ F", over a parameter class. That is not vacuous, but the paragraph should say so. The class "adversaries with a given running-time bound" mentioned after Thm 6 cannot be defined in VCVio, so the meaningful instantiation of 6(c) is on paper. The Lean non-vacuity witness has F a singleton and ML-DSA accepting everything. | Add "except Theorem 6(c), whose hypothesis quantifies over a parameter class F; a running-time class is not definable in VCVio, so instantiating F that way is a step on paper". |
| N1 | nit | Abstract (1) | The theorem is for a fixed depth d. | Write "a fixed-depth, padded, domain-separated Merkle batch signature". |
| N2 | nit | Abstract (2) | The Ed25519 stripping attack wins with probability ≥ 1 − δ for δ-complete Ed25519. The abstract states the ML-DSA attack with its δ but not the Ed25519 one. | Add "(probability ≥ 1 − δ for δ-complete Ed25519)". |
| N3 | nit | §3.2 sentence after Lemma 1 | `extractCollision` returns an interior-node collision if one exists on the path, and only otherwise `(pad(i), leaf(m))`. | "yields a collision, such as (pad(i), leaf(m)), never a preimage". |
| N4 | nit | §3.2 comparison with BSR | "Randomising the leaves … would not change the unforgeability proof" is plausible: (r_i, B[i]) ≠ (r, m) still gives a collision. It is not mechanised. | Add "(not mechanised)". |
| N5 | nit | Prop 2, Prop 3, Prop 4 (second sentence) | The Lean statements need `DecidableEq` on M, Bid, D and X (Prop 2), and `DecidableEq`/`Inhabited` on D and S (Prop 3; Prop 4's reduction clause). Theorems 1, 7 and 10 state such side conditions; these do not. | State them, or say once in §2 that equality tests are decidable and default outputs exist. |
| N6 | nit | Thm 9(c), Thm 11(d) | The Lean statements are existentials. "An instance of A_bd", "one constant hash" and "an adversary of the kind in (c)" describe the proof's witness, not the statement. | "…; the witness is an instance of A_bd". |
| N7 | nit | Contributions item 4 | `prEvent_run_le_cutWhen` bounds an event E of the full run by a related event E′ of the cut run, under hypotheses. It does not bound "the same event". | Reword. |
| N8 | nit | §2 "Oracle computations" | "An advantage is the probability …, a value in [0,∞]". | "a probability in [0,1], typed in ℝ≥0∞". |
| N9 | nit | §7 CI paragraph | The workflow's path filter is per workflow, so a push touching either project runs both matrix jobs. | "on every push and pull request that changes either Lean project". |
| N10 | nit | §5.4 interface deviation | In the modified ERS of [gdb15] it is the archive (notary) that receives the data and hashes it. The timestamp service still receives only a digest. | Make the analogy explicit. |
| N11 | nit | §4.1 TODO; §6 | rfc10073-referee S4 is still open: the Appendix D M′ hex dumps are not transcribed. The paper says so correctly. | Close it, or keep the current wording. |
| N12 | nit | `refs.bib` | Missing or optional fields, all confirmed online: firsov20 pages 244–257 (Crossref); mathlib20 pages 367–381 (Crossref). The Crossref title of rogaway06 is "Formalizing Human Ignorance" (the subtitle is ePrint's). Lean4's LNCS volume 12699 is confirmed only via secondary sources. rfc10073 could carry DOI 10.17487/RFC10073; the RFC page did not show it, so confirm it first. bsr24 volume 14643 is confirmed by dblp. | Optional. |

---

## Claims vs Lean

All declarations are under `LeanRecords.`. Verdict key:

- **eq**: the paper and the Lean say the same thing.
- **eq\***: equal up to an unstated decidability or inhabitedness side condition (N5).

| Paper result | Lean declaration(s) | Hypotheses / model | Verdict |
|---|---|---|---|
| Def 1 (batch scheme, perfect completeness, BEUF-CMA) | `BatchSignatureAlg`, `.PerfectlyComplete`, `.experiment`, `.advantage` | Message-level freshness (`signedIn`). The adversary gets pk, coins and a logged batch oracle. Matches BSR Fig. 3/Def. 3.2. | eq |
| Def 2 (Merkle batch) | `MerkleBatch.scheme`, `MerkleTree.root`, `recompute` | Tagged inputs; padding `pad i`; public key `(pk, s)`; verification checks `wellFormed` (`|path| = d ∧ i < 2^d`) together with the root-scheme verification. | eq |
| Lemma 1 | `MerkleTree.extractCollision_isCollision_of_ne` | Any `h` into a type with `DecidableEq`; `|path| = d`; `i < 2^d`; `leafInput B i ≠ leaf m`. | eq |
| Thm 1 | `MerkleBatch.advantage_le` (`sigReduction`, `crReduction`) | `DecidableEq M, D`; `Σ : SignatureAlg ProbComp`; keyed `H`; bound EUF + keyed CR. The reduction descriptions match the definitions. The proof follows `HashAndSign` (simulation `map_runWithSigningOracle_reductionMain`, bad event `collides_of_mem`, `evalDist_bind_and_le_add_of_not_bad`), as §3.2 says. | eq |
| Prop 1 | `MerkleBatch.perfectlyComplete_scheme` | VCVio `PerfectlyComplete` of Σ. | eq |
| Thm 2 (a)–(c) | `DualAnchor.unforgeableAdvantage_both_le_left/_right`, `advantage_le_left/_right`, `perfectlyComplete_both`, `perfectlyComplete_scheme` | The same `crReduction` in both bounds of (b). | eq |
| Prop 2 (LC-D1) | `DualAnchorP1.prop_dual`, `prop_dual_injective`, `prop_dual_record`, `advantageMessage_le_advantageRecord` | `encRoot` injective; `RoleInjective encTree` (same-role injectivity, exactly as stated); unkeyed `crAdvantage treeHash`; game with identifier-aware record freshness. | eq\* |
| Lemma 2 (a)–(d) | `Rfc10073.mPrime_injective`; `length_mPrime`, `isPrefixOf_mPrime`; `mPrime_example`, `length_appendixD`; `deserialize_serialize`, `serialize_of_deserialize`, `length_serializeSig/Pk` | `Ctx = {c // |c| ≤ 255}`; 64-byte digests; the vector in (c) is self-generated, and Appendix D is checked by length only. All of this is stated in the paper. | eq |
| Thm 3 | `Rfc10073.unforgeableAdvantage_le` (from `_le_mldsa`, `_le_ed25519`); `complete_scheme`; `perfectlyComplete_scheme` | Abstract `ml : SignatureAlg (Bytes × Ctx)`, `ed`, `sha512`; min form plus `crAdvantage sha512`; δe + δm completeness. Query counts: `Composite.queryCount_main₁/₂` (equal in distribution). | eq |
| Def 3 | `Rfc10073.NSAdversary`, `wnsExperiment`, `wnsAdvantage`, `snsAdvantage` | No component oracle; returns 0 if R flags; otherwise `ver (ext pk)`. | eq |
| Thm 4 (a), (b) | `wnsAdvantage_ed25519_le`, `wnsAdvantage_mldsa_le`, `wnsAdvantage_mldsa_le_label`; generic `wnsAdvantage_le₁/₂` | No hypothesis on the components. The generic versions need only "R flags every encoded message". | eq |
| Thm 5 (a), (b) | `one_sub_le_snsAdvantage_stripEd`, `snsAdvantage_stripEd_eq_one`, `unforgeableAdvantage_nsReductionEd_stripEd`; `snsAdvantage_ed25519_guarded_le`, `snsAdvantage_ed25519_guarded_stripEd` | `ed.Complete δ` (VCVio, averaged over keys). | eq |
| Thm 6 (a), (b), (c) | `snsAdvantage_mldsa_le_of_refuses`, `snsAdvantage_mldsa_fipsDefault_le`; `one_sub_le_snsAdvantage_stripML`, `snsAdvantage_stripML_eq_one`, `unforgeableAdvantage_nsReductionML_stripML`, `snsAdvantage_mldsa_plain_stripML`, `one_sub_le_…_plain_stripML`; `snsAdvantage_mldsa_policy_dichotomy`; `snsSecure_mldsa_policy_iff` | (c): `stripML ∈ 𝒜`, `nsReductionML A ∈ 𝓑` for all `A ∈ 𝒜`, `∀ B ∈ 𝓑, Adv ≤ ε`, `ml.Complete δ`, `ε + δ < 1`; the verifier is `policyVerify accepts`. These are word for word the three qualifiers. Non-vacuity: `snsSecure_mldsa_policy_iff_nonvacuous`. The outside-class counterexample is `guardedAllCtx_label` with `snsSecure_guardedAllCtx`. | eq (see S6) |
| §4.1 order claims | `evalDist_scheme_*`, `evalDist_rfcOrder_*`, `unforgeableAdvantage_swapAdv`, `wnsAdvantage_swapNSAdv/_unswapNSAdv`, seven `rfcOrder_*` theorems | The list in §4.1 matches the seven RFC-order theorems exactly. Thm 4(b) with the Label recognizer and Thm 6(c) are not in RFC order, as §6 says. | eq |
| Def 4 | `Renewal.Env`, `gameImpl`, `ChainOK`, `Wins`, `experiment`, `advantage` | Literal Geihs link check (`start ≤ nextTime < pol`); freshness "no logged stamp `(t, (d, []))`"; `now ≤ tver`. | eq |
| Thm 7 | `Renewal.advantage_le` (`reduction`) | `DecidableEq`/`Inhabited` on D and S; `∀ i, pol i ≤ brk i`; sum over `start i ≤ tver`. The proof outline (`exists_forgeryVisible_of_wins` with `logBefore_run`, union bound, `prEvent_full_le_cut`, `prEvent_cut_le_unforgeableAdvantage`) matches `Main.lean`. The case b_i = 0 is handled separately and trivially. | eq |
| Prop 3 (a), (b) | `reduction_eq_of_cut_eq`, `reduction_isQueryBoundP` | Cut at the first `clock t` with `t ≥ b_i`. | eq\* |
| Thm 8 | `honest_verifies`, `honest_chainOK` | `ScheduleOK`: non-empty, `s ≤ t_k ≤ n_k < pol`. | eq |
| Prop 4 | `advantage_forger_eq_one`, `one_le_sum_reduction_forger` | A universal forgery under every generated key; `s_i ≤ tver < pol i`. | eq\* |
| Thm 9 (a)–(c) | `advantage_backdate_eq_one`; `advantage_backdate_conservative_eq_zero`, `reduction_backdate_eq_idle`; `exists_late_policy_counterexample` | (a) `brk < pol`, `start ≤ brk`, perfect completeness. (c) is an existential (N6). | eq |
| Def 5 | `Renewal.Hashed.HEnv`, `HLinkOK`, `HChainOK`, `hexperiment`, `hadvantage` | Payload-carrying stamps (D8); the extra check `P[j].time < hpol alg` is present. | eq |
| Thm 10 | `Hashed.hadvantage_le`; `hreduction_eq_of_cut_eq`, `hcrReduction_eq_of_cut_eq`; `hreduction_isQueryBoundP`; `exists_bad_of_wins` | `DecidableEq`/`Inhabited` on D, Dg and S; `NeZero m`; `pol ≤ brk`, `hpol ≤ hbrk`; the CR sum is over all h; `C_h` embeds its key via `Function.update`. | eq |
| Thm 11 (a)–(d) | `hhonest_chainOK`, `hhonest_verifies`; `hadvantage_backdate_eq_one`; `hadvantage_collide_eq_one`; `exists_late_hash_policy_counterexample` | (b) `brk i < hpol h`. (c) `hbrk < hpol`, `start ≤ hbrk`, `start < brk`, `hbrk < pol`, perfect completeness, and a second preimage for every generated key. (d) is an existential (N6). | eq |
| "Every theorem depends only on standard axioms" | `scripts/PrintAxioms.lean` (456) | Re-run in full against the current oleans: all pass. | eq (modulo B3) |

Proof sketches against Lean structure: the sketches of Thm 1, Thm 4, Thm 7 and Thm 10 follow the Lean proofs step for step. The informal argument after Def 5, an attack without the `time < hpol` check, is correctly labelled "argued, not mechanised". I checked the scenario myself: the token is forged at time t1 < c_h ≤ t0 and legitimately re-signed at t0. The reduction then sees the message as signed, and the collision found after c_h falls outside C_h's cut. The argument is sound for these reductions.

---

## References

"Opened" lists what I read in this run. ✓ means correct or supported. "UNV." means I could not confirm it in this run.

| Key | Opened in this run | Metadata | Claims in the paper |
|---|---|---|---|
| bsr24 | ePrint 2023/492 page and PDF; Crossref; dblp (via search) | ✓ CT-RSA 2024, LNCS 14643, pp. 163–186, DOI | ✓ Fig. 3/Def. 3.2 message-level freshness; Thm 5.1 EUF + q_s·SM-TCR for classical or quantum adversaries; signs id‖root‖N; randomised leaves, tweaked nodes; privacy (Def. 3.4, Thm 5.2) |
| paper1 | local `paper/main.tex` (not a web reference) | ✓ title matches | n/a |
| bhms17 | ePrint 2017/460 page and PDF | ✓ PQCrypto 2017. LNCS volume, pages and DOI not re-opened in this run. | ✓ Thm 6 (concatenation, max of the levels); Fig. 5 game with recognizer; §4.1 concatenation not non-separable; §4.4 labels |
| bindelhale23 | ePrint 2023/423 page and PDF | ✓ | ✓ defines WNS and SNS (§1.2); no proofs |
| rfc9955 | rfc-editor info page | ✓ Informational, July 2026, DOI | ✓ §§1.3.3–1.3.4 (table of contents via search). One mirror PDF has an "April 2026" header; rfc-editor says July. |
| rfc10073 | rfc-editor info page and HTML (§§2–4, 6, 9, App. D) | ✓ Proposed Standard, Nov 2026. DOI not shown on the page. | ✓ M′ formula and Prefix hex (§2.2); a ctx longer than 255 bytes is an error (§3.2); ML-DSA uses ctx = Label, Ed25519 signs M′; ML-DSA first in serialization; §9.2.1 either-component EUF-CMA plus collision-resistant PH; §9.2.3 WNS for both and "limited form" of SNS for ML-DSA, with the §9.4 mitigation giving stronger NS in practice; §9.3 no key reuse; App. D uses the ECDSA-P256 label, M = 00..09, ctx empty or 0813061205162623, lengths 130/138 |
| ghinea22 | ePrint 2022/1225 page and PDF | ✓ ACNS workshop SCI (workshop year not confirmed) | ✓ Def. 4 (t, X, U)-NS, U_label; Thm 1, nested hybrid |
| janneck25 | ePrint 2025/1844 page (PDF robots-blocked) | ✓ EUROCRYPT 2026 revision | **UNV.**: wNS/sNS games, "no context strings", SNS credited to Bindel–Hale (S5) |
| devevey26 | ePrint 2025/2059 page; Crossref; ANSSI and PQShield pages, CFRG slides (search) | ✓ PQCrypto 2026, LNCS, pp. 143–177, DOI | ✓ Hybrid EU-CMA covers cross-protocol, separability and recombination attacks, and key reuse; formal game **UNV.** |
| zain26 | ePrint 2026/1086 page (PDF blocked; search snippet) | ✓ | ✓ EasyCrypt, Bindel–Hale FS-FS, EUF-CMA in the ROM; no NS or composite combiner mechanised |
| fips204 | CSRC page | ✓ Aug 2024, DOI | ✓ (context details from the spec) |
| rfc8032 | rfc-editor info page | ✓ | ✓ |
| brendel21 | ePrint 2020/823 page; dblp (search) | ✓ S&P 2021, pp. 1659–1676 | ✓ EUF-CMA/SUF-CMA analysis |
| rogaway06 | ePrint 2006/281 page; Crossref | ✓ pp. 211–228 (Crossref title is shorter) | ✓ explicit reductions for unkeyed CR |
| rfc4998 | rfc-editor info page and HTML | ✓ Aug 2007, DOI | ✓ two renewal types; weakening tracked "out-of-band" (§1.2, §7); no break-time field |
| gdb16 | researchr; author full version (TU Darmstadt) | ✓ PST 2016, pp. 449–456 | ✓ Construction 1 re-hashes (d, P); the TSA receives only a digest; per-link check at the next link; Thm 2 with constant c; ROM |
| geihs18 | tuprints record; InspireHEP mirror of the full text | ✓ PhD thesis, TU Darmstadt 2018, URN | ✓ Constr. 4.1, Def. 4.3, Thm 4.2 (sum of ε_TSi(ρ(t2)), no ROM). That the mirror is identical to the tuprints file is UNV. |
| gdb15 | researchr; author PDF | ✓ C2SI 2015, LNCS 9084, pp. 27–44 | ✓ modified ERS, Canetti et al. framework (N10) |
| bgb17 | ePrint 2017/754 page | ✓ ProvSec 2017 | ✓ cubic degradation |
| wathiqa02 | Datatracker; the -02 text | ✓ individual I-D, -02, 29 Oct 2026 | ✓ App. B.3 "machine-checked model" sentence, no tool named; no break-time field |
| firsov20 | ePrint 2020/028 page; Crossref; CPP 2020 program page; author pre-print PDF (firsov.ee/blt-verified/blt-verified.pdf) | ✓ CPP 2020, pp. 244–257, DOI (add pages) | ✓ EUF-CMA of BLT variants in EasyCrypt; **ideal timestamping, no hash-tree aggregation (§3.1, §7)** |
| xmss23 | ePrint 2023/408 page | ✓ CRYPTO 2023, DOI | ✓ EasyCrypt; 2020 flaw |
| sphincs24 | ePrint 2024/910 page; TU/e record | ✓ ASIACRYPT 2024 IV, LNCS 15487, pp. 35–67, DOI | ✓ EasyCrypt; Merkle-tree libraries; 2020 flaw |
| vcvio24 | ePrint 2024/1819 page | ✓ | ✓ |
| vcvio26 | ePrint 2026/899 page | ✓ | ✓ free monad, handlers, relational logic, forking lemma, Schnorr |
| vcviorepo | GitHub page (stored copy); local checkout at `3bfc878` | ✓ Apache-2.0 | ✓ HashAndSign, Merkle `findCollision`, ML-DSA `euf_cma_*` (LatticeCrypto/MLDSA/SecurityCMA), SLH-DSA (HashSig), `OracleComp.truncate`; no combiner and no batch signature |
| hopscotch26 | arXiv 2608.06261 | ✓ | ✓ |
| lean4 | Springer page (body only); lean-lang PDF; search (CADE 28, pp. 625–635) | ✓ (volume 12699 from secondary sources) | ✓ |
| mathlib20 | arXiv 1910.09336; Crossref | ✓ CPP 2020 (add pp. 367–381) | ✓ |

**Other searches for overlapping mechanised work**:

- EasyCrypt, CryptHOL, SSProve and Lean, for batch signatures and for hybrid non-separability.
- In Lean, a `complexitylib` PR (#1037; search snippet only, the page was rate-limited twice) adds Merkle signatures over one-time keys. That is not batch signing.
- No machine-checked non-separability result was found anywhere.
- No mechanised renewal-chain proof was found besides the unpublished model the Wathīqa draft mentions, which the paper already cites.

**Could not open**:

- the ePrint PDFs of 2020/028, 2025/1844 and 2026/1086 (robots);
- dl.acm.org and firsov.ee/blt-verified (permission requests not answered);
- VCVio's GitHub PR list (robots; `gh` API not enabled);
- complexitylib PR #1037 (rate limit).
