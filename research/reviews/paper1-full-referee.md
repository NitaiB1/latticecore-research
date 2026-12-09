# Full referee report: "Amortising Lattice Authentication in Retail Payment Systems" (paper 1)

Referee: ref9 (independent; I did not write the paper, its scripts or its Lean code). Date: 9 December 2026.
Reviewed version: `paper/main.tex` at commit `57f7662`. During the review, commits `a6a7f91`, `840cb05` and `a65269c` changed one row of Appendix A (the module name for Prop. 3) and some Lean docstrings. I re-checked those changes, and none of them affects a finding below. `paper/generated/` is byte-identical before and after the review.

I made no git state changes. I created only this file, scratch files under `/tmp/ref9/`, and the two Lean scratch files `lean-batching/drafts/scratch_ref9_axioms.lean` and `lean-records/drafts/scratch_ref9_axioms.lean`. Running `verify_math.py` rewrote `generated/verify_report.txt` with identical content.

## 1. Verdict

**Minor revision.** I found no mathematical error that invalidates a theorem, and no blocker in the paper as written.

- **Proofs.** Every proof step I checked is correct. One location clause (Theorem 1(ii)) is stated correctly but its failure range is not sharp (S6).
- **Numbers.** All numbers in the text and tables reproduce from the scripts, from the committed benchmark JSON and from my own independent recomputation. Two benchmark sentences are wrong or stale (S1, S3). One paragraph misdescribes what the prototype's measured encodings contain (S2).
- **References.** All 60 bib entries exist and are substantially correct. Every claim the paper makes from them is supported, with small attribution and metadata nits. A few primary URLs could not be opened from the sandbox; Section 4 says which and how each was corroborated.
- **Lean.** Every Appendix A theorem exists, states what the paper says within the declared scope, and depends only on `propext`, `Classical.choice` and `Quot.sound` (I re-ran this check). The pins match.
- **Presentation.** Three wording overclaims (S4, S5, and S10's attribution) and one stale sentence (S9) need fixing.
- **Before posting.** Two honesty and reproducibility items concern the AI disclosure and the repository (S7, S8). S7 becomes a blocker if any statement in the disclosure is not literally true when the paper is posted.

## 2. Findings

Severity: **blocker** means a claim would be false or materially misleading. **should-fix** means a careful referee would object. **nit** means polish. Line numbers refer to `paper/main.tex`.

| ID | Severity | Location | Finding | Suggested fix |
|---|---|---|---|---|
| S1 | should-fix | §7 item (3), l. 397 | The text says composite signing (237.9 µs) "is the most expensive operation". The paper's own Table 8 contradicts this: ML-DSA-87 sign takes 255.8 µs, LC-P1 sign 251.1 µs, webhook sign 257.4 µs, audit-log append 256.0 µs, and SLH-DSA-SHAKE-128s sign 765 ms. | Say "the most expensive per-message LC-H1 operation" or "the most expensive operation in the LC-H1 model". |
| S2 | should-fix | §6.3 "Per-record accounting", l. 365 | **The measured encodings do not include public keys.** In `sizes.json`, `root_sig_encoded` is 3,449 B for LC-H1 (3,373 + 76 B framing) and 11,323 B for LC-D1 (3,373 + 7,856 + 94 B framing). `raw_S` does include the keys (5,357 and 13,245 B). So 266.9 B (LC-H1, n=128), 317.2 B (LC-D1, n=256) and 388.9 B (LC-P1, n=128, h=48) are keys-cached costs plus framing, measured at batch sizes that are the optima of the keys-travel model. The paragraph places them straight after the keys-travel model, and the reader infers "keys travel, plus framing". The closeness of 266.9 to 265.9 is a coincidence: about 16 B/record of proof framing offsets the 15.5 B/record key share that is absent. The closing "between about 16% and 23%" survives only roughly. | State that the measured objects exclude public keys and carry framing. Either measure with keys attached or compare with the keys-cached model at the same n (for example, LC-H1 at n=128 cached is 250.4 B unframed). Then restate the 16–23% sentence accordingly. |
| S3 | should-fix | §7 item (1), l. 395 | Stale sentence: "LC-C0 verification adds encoding and SHA3-512 work …, yet its median is 44.2 µs against 39.3 µs". With these data there is no contradiction, since LC-C0 is slower, as expected. The added claim that the 4.9 µs difference "lies within the run-to-run IQRs" is also doubtful: it exceeds Ed25519's IQR of 2.6 µs. | Delete the sentence, or replace it with "LC-C0 adds encoding and SHA3-512 work (44.2 vs 39.3 µs)". |
| S4 | should-fix | Conclusion, l. 425 | "is exactly as unforgeable as its stronger component" overclaims. Theorem 4 gives only an upper bound, min{Adv₁, Adv₂} + Adv^cr, so the collision term is dropped, and no matching lower bound is stated. | Write "at least as unforgeable as its stronger component, up to a SHA3-512 collision term". |
| S5 | should-fix | Conclusion, l. 425 | Two claims are over-general. "Recovers more than 90% of the tag overhead" holds for ML-DSA and LC-H1 (92.7%) but not for Falcon-512 (74%, gain 3.9×) or Falcon-1024 (84%), both lattice signatures. "QR-based flows exceed single-symbol capacity" is contradicted by Table 7: ML-DSA-44 fits version 36, and Falcon fits version 18 or 26. | Qualify both claims: "for ML-DSA and the LC-H1 composite"; "ML-DSA-65/87 and the composite exceed …". |
| S6 | should-fix | Thm 1, l. 140; Lean `nopt_not_mem_floor_ceil` | "Without r>1, (ii) can fail: it fails whenever r ≤ 1/2" is true but not sharp. Clause (ii) fails **exactly** for 0 < r ≤ 1/(2 ln 2) ≈ 0.7213. For example, at r = 0.6 we have n_opt = 1 and the set is {1/4, 1/2}. It holds for 0.7213 < r ≤ 1. I checked this numerically on 10⁵ points (`/tmp/ref9`). As worded, readers will infer that (ii) holds on (1/2, 1]. | State the exact range. Optionally extend the Lean lemma to r ≤ 1/(2 ln 2); the current lemma covers r ≤ 1/2 only. |
| S7 | should-fix (blocker if not literally true) | AI disclosure, l. 438; Machine-checked ¶, l. 433; Data availability, l. 441 | **(a)** The paper twice cites "independent clause-by-clause reviews" in `research/reviews/`. Those reports were written by AI agents (their headers say "Referee: refN, independent and adversarial"), but the disclosure does not mention AI-written referee reports, and "independent" will be read as human review. **(b)** The disclosure states that the author reviewed the derivations and checked every reference. Meanwhile `paper/README.md` ("Before submitting", item 1) still asks the author to read every proof. | Add a sentence such as "AI agents also produced the referee reports in `research/reviews/`, which were checked by the author". Post only once (b) is literally true. |
| S8 | should-fix | Data and code availability, l. 441 | No commit, tag or archive is pinned, and the repository changed three times during this review. The repository is said to be public "from the date this paper is posted"; I cannot verify that. | Cite a tag or commit hash (ideally with a Zenodo or Software Heritage DOI) for the posted version, and make the repository public before posting. |
| S9 | should-fix | Future work, l. 435 | "measurements of hash-based signing in the prototype are next" contradicts the paper itself: Table 8 and §6.3 already report SLH-DSA-SHAKE-128s signing (765 ms). | Write "measurements of stateful (LMS/XMSS) signing", or delete the sentence. |
| S10 | should-fix | §6.1, l. 325 | The paper says CIRG "found no improvement in classical attacks or in quantum attacks on unstructured lattices". CIRG's statement actually relays this as **Anthropic's** statement, saying Anthropic said it found no such improvement. | Write "reported Anthropic's statement that it found no improvement …". |
| S11 | should-fix | `refs.bib` `cnsa2faq` | The entry has no year. BibTeX warns ("empty year in cnsa2faq") and the reference prints undated. The URL (`…CSI_CNSA_2.0__FAQ_v2.2.PDF`) returned 403 to me; Quantum Computing Report links the same URL as "CNSA 2.0 FAQ (v2.2)". | Add the year and month of v2.2 and its PP number from the PDF itself, and confirm the URL in a browser. |
| N1 | nit | Abstract, l. 55 | "a power-of-two ratio S/h makes a whole octave … optimal" needs S/h ≥ 2: at r = 1 the minimiser is n = 1 alone (Thm 2(c) requires j ≥ 1). | Write "a ratio S/h ≥ 2 that is a power of two". |
| N2 | nit | Prop 3, l. 225 | Z⌈log₂Z⌉ is undefined at Z = 0. The complete-tree case was fixed; the padded case was not. Lean reads it as 0 via `Nat.clog 2 0 = 0`. | Add "(read as 0 for Z = 0)". |
| N3 | nit | Throughout | Several symbols are overloaded: **δ** is the digest in Fmt, the correctness error δᵢ (Prop 5) and ML-KEM's error (Thm 5). **ε** is the Cor 3 constant and εᵢ (Prop 5). **ρ** is the Lemma 2 ratio, the batch root, and an undefined symbol in Table 6's header "h log₂(1+ρ)" (meaning S₂/S₁). **N** is the batch cap and also the number of transactions in Lemma 3. | Rename some of these, and define ρ = S₂/S₁ in the Table 6 caption. |
| N4 | nit | l. 333 | "Paper 1's NTRU result" is ambiguous in a paper that its own repository calls "paper 1". | Write "the NTRU result of [anthp1]". |
| N5 | nit | Thm 2(a) proof, l. 181 | The step from "two consecutive levels" to "levels d−1, d" with d = ⌈log₂ n⌉ is left implicit. It follows from Kraft with L_D ≥ 1 and L_{D−1} ≥ 0. | Add one line. |
| N6 | nit | Prop 5(c), l. 278 | The quantifier on εᵢ is ambiguous. Lean assumes the bound for every key pair in the support of KeyGen and every message. | Say so in the statement. |
| N7 | nit | §8 Data | The arrival rates use 365.25-day years (`case_study.py`). N = 537 at card volume depends on this choice: 365 days gives 538. | State the year convention. |
| N8 | nit | App. A; Machine-checked ¶, l. 431 | `Overhead.A/V`, `costR0`–`costR3`, `composite` and `lcH1Scheme` are definitions, yet they are listed under "Main theorems". Also, "with the query counts that the statements give" holds as a theorem only for Thm 4 (`queryCount_main₁/₂`); for Prop 5(b),(c) the counts hold by construction, and Props 6 and 7 state none. | Label the definitions as such, and narrow the query-count sentence. |
| N9 | nit | §2, l. 81 | "specified in draft FIPS 206": I found no published initial public draft of FIPS 206 as of today. NIST IR 8547 (final) lists FN-DSA as under development, and the only NIST source cited is a 2025 status talk. | If there is still no initial public draft, write "to be specified in FIPS 206 (not yet published)" and cite IR 8547. |
| N10 | nit | §6.1, l. 325 | The NSA advisory PDF is dated 1 Dec 2026 in its URL; the press release is dated 2 Dec. The 1 January 2027 acquisition requirement comes from the CNSA 2.0 FAQ and CNSSP 15, not from the advisory itself. | Attribute the 2027 date to `cnsa2faq`. |
| N11 | nit | §8 QR, l. 388 | "The SARB is piloting … QR+": the cited deck describes "MVP 1 – Enabling QR+ on PayShap" with a first-adopter cohort. | Write "is rolling out (MVP 1, first-adopter cohort)". |
| N12 | nit | §1, l. 60 | The FIC Act s23 duty applies to accountable institutions' records of business relationships and transactions. "South African law requires payment records…" is slightly broad. | Narrow the wording. |
| N13 | nit | §6.1, l. 325 | "halves the effective key size of … HAWK": the source reduces key recovery to a lattice of about half the dimension (HAWK-256 cost falls from 2⁶⁴ to 2³⁸). | Write "roughly halves the lattice dimension of key recovery". |
| N14 | nit | `refs.bib` `kganyago2026`; `paper/README.md` | The 2025 volumes are in footnotes 6 and 7 of the speech. Footnote 4 is the cumulative PayShap total since inception. The speech also says "2025", not "calendar year"; the calendar-year reading rests on the NPS report's "as at 31 December 2025". | Write "footnotes 6 and 7", and soften "These are calendar-year figures" to "These are 2025 figures, consistent with the NPS report's 31 December 2025 totals". |
| N15 | nit | `refs.bib` `rfc10073` | The URL points to the Internet-Draft, the month is missing (the RFC is dated November 2026), and the RFC's title capitalises "for Use". | Use rfc-editor.org/rfc/rfc10073 or DOI 10.17487/RFC10073, and add month = nov. |
| N16 | nit | §4.2 | RFC 6962 is Experimental and has been obsoleted by RFC 9162, which keeps the same tree-hash split. | Mention RFC 9162 once. |
| N17 | nit | `refs.bib` | There is a stray `}` after `iso18004` (harmless). `bellarerogaway93` and `ewn2026` are never cited. DOIs are missing for `kyber18` (10.1109/EuroSP.2018.00032), `kemtls20` (10.1145/3372297.3423350), `brendel21` (10.1109/SP40001.2021.00042) and `buff21` (10.1109/SP40001.2021.00093). The Springer title of `rogaway06` has no subtitle. | Tidy these. |
| N18 | nit | §7 item (4); `env.json` | The VZEROUPPER explanation invokes SHA-NI, but `env.json` records no CPU flags, so SHA-NI on the benchmark VM cannot be confirmed. I independently confirmed the root cause: CIRCL v1.6.5's generated `sign/internal/dilithium/amd64.s` has 10 AVX2 functions, 8,178 YMM operands and no `VZEROUPPER`, and its avo generator (`asm/src.go`) never emits one. A quick search found no existing upstream report. | Record `sha_ni`/`avx2` in `env.json`. File the upstream issue; a ready-to-file draft is in Appendix B. |
| N19 | nit | §5.3, l. 306 | "reproduces all three test vectors … covering … encapsulation": encapsulation is reproduced component by component (CIRCL `EncapsulateTo` plus the package's combiner), not through the production `Encaps` path. §7 explains this, but §5.3 does not. | Add "(component-wise, see §7)". |
| N20 | nit | Abstract and intro vs Cor 1/Cor 3 | The constant appears as 0.087h in some places and 0.0861h in others. Both are valid bounds. | Harmonise. |
| N21 | nit | Title block, l. 49 | "Draft of 9 December 2026 (third revision)". | For ePrint, drop "Draft" and put the version in the ePrint metadata. |
| N22 | nit | `HANDOFF.md` (repository, not the paper) | It says lean-batching has "68 theorems"; the axiom script now has 436 reports. | Update it before the repository goes public. |

## 3. Mathematics: proof-by-proof check

Every step was checked by hand. Constants were also checked numerically.

| Result | Status | Notes |
|---|---|---|
| Def 1, regimes R0–R3 | OK | R3 is strictly greater than R0 only for n ≥ 2 and h > 0, as stated. |
| Prop 1 (throughput) | OK | A fluid-model definition; the hypotheses are exact. |
| Lemma 1 (capacity ratio) | OK | ρ > 0 because u₀, w₀ > 0. |
| Prop 2 (relaxation) | OK | f′, x\* = r ln 2 and f(x\*) = h(log₂ r + log₂(e ln 2)) are all verified. |
| Thm 1 | OK (S6) | Steps 1–3 are verified. Δ(k) is strictly increasing, so k₀ = ⌈log₂ r⌉ − 1 for r > 1, and the tie occurs iff r = 2^{k\*+1}. Clause (ii) fails exactly for r ≤ 1/(2 ln 2). |
| Cor 1 | OK | t ∈ (1, 2], φ is convex with min log₂(e ln 2) at 1/ln 2 and φ(1) = φ(2) = 1, and 1 − log₂(e ln 2) = 0.0860713… < 0.0861. |
| Thm 2 (unpadded) | OK (N5) | The exchange argument (saving D+1 against cost d_y+2 ≤ D) and Kraft give the sum (d+1)n − 2^d (checked for n ≤ 3000 by U1). The block formula and the continuity at 2^{d−1} are verified. |
| Lemma 2 (delay) | OK | Renewal–reward over i.i.d. batches. N := ⌊1 + 2λD⌋ is correct. |
| Thm 3 (latency) | OK | c(N) − c(2^a) = h − S(2^{−a} − 1/N) is verified. Part (b) relies on b being strictly decreasing on [1, n_opt]. |
| Example 1 | OK | 168.65 > 32; c(5) = 770.6, c(4) = 907.25, b(5) = 751.4, b_CT(5) = 757.8. |
| Prop 3 (timer) | OK (N2) | The window representation is standard; c_τ and τ/2 are verified. |
| Obs 1 | OK | Numerical; I reproduced all six thresholds independently (below). |
| Fmt injectivity | OK | Fixed prefix, length-prefixed s and γ, and a 64-byte δ last. The Lean byte layout matches. |
| Thm 4 (composite EUF) | OK | Coll, the perfect simulations and the freshness-via-injectivity argument are verified. The bound is tight (factor 1). |
| Prop 5(a)/(b)/(c) | OK (N6) | (a): the partition into "fresh or σ₁\* ≠ σ̄₁" and "σ₁\* = σ̄₁, σ₂\* new" is correct. (b): a re-signed Ed25519 signature with a non-deterministic nonce verifies (S < L, group equation), and the δ₂ union bound holds. (c): key independence gives the product (1−ε₁)(1−ε₂), followed by a union bound. |
| Prop 6 (strip) | OK | The suite fields differ, so Fmt injectivity separates them. The ML-DSA clause is correct, and LC-P1 cannot share a key. |
| Thm 5 (X-Wing) | OK | Matches Barbosa et al. Theorems 1–3 exactly (2Δ_N, SDH with 2q_h DH queries, C2PRI; two IND-CCA terms, two PRF terms and 2δ; C2PRI ≤ (q_G+q_J+2)/2²⁵⁶; Δ_N < 2⁻¹²⁶). The label-position remark is correct for (i) and honestly flagged for (ii). |
| Prop 7 (dual) | OK | First-agreement-level collision extraction, same role by equal depth; padding separation is necessary. Chaining with Thm 4 is correct because Adv^cr ≥ 0. |
| Cor 3 (dual cost) | OK | Upper and lower bounds give ±εh. The counterexample h=4, S₁=1, S₂=7 gives a deviation of 5 against εh = 0.344. |

## 4. References

"Opened" means opened in this run. Most entries were opened with WebFetch; others were opened through WebSearch result text, or with `curl` where WebFetch was refused (robots or provenance), as noted.

| Entry | Opened? | Metadata correct? | Claim supported? |
|---|---|---|---|
| fips203 | yes (csrc) | yes (13 Aug 2024) | yes |
| fips204 | yes (csrc) | yes (13 Aug 2024) | yes |
| fips202 | yes (csrc) | yes (Aug 2015) | yes |
| fips205 | yes (csrc) | yes (13 Aug 2024) | yes |
| nistir8547 | yes (csrc page and nvlpubs PDF) | yes (final 27 Oct 2026; 5 authors) | yes: Table 2 lists EdDSA (≥128-bit) as deprecated after 2030 and disallowed after 2035 |
| fips206status | yes (search: csrc slide text) | yes (Perlner, 6th PQC Conf., 25 Sep 2025) | yes for "not final"; see N9 on "draft" |
| falconspec | yes (falcon-sign.info) | authors and sizes yes; "v1.2" not shown on the page | yes (897/666, 1793/1280) |
| regev09 | yes (Crossref) | yes | yes |
| langloisstehle15 | yes (Crossref) | yes | yes |
| kyber18 | yes (ePrint and Crossref) | yes (pp. 353–367); DOI missing | yes |
| dilithium18 | yes (search: DOI page, CWI, dblp) | yes | yes |
| ed25519 | yes (Crossref) | yes | yes |
| rfc8032 | yes (rfc-editor) | yes (Jan 2017, Informational, IRTF) | yes |
| rfc7748 | yes (rfc-editor) | yes (Jan 2016, Informational) | yes |
| brendel21 | yes (Crossref; CISPA/core text) | yes (pp. 1659–1676) | yes (SUF-CMA with the S < L check) |
| buff21 | yes (search: TUbiblio, CPS-VO) | yes (pp. 1696–1714) | yes |
| gmr88 | yes (Crossref) | yes | yes |
| bellarerogaway93 | yes (Crossref) | yes | not cited (N17) |
| merkle89 | yes (Crossref) | yes (CRYPTO '89, pp. 218–238; LNCS 435, published 1990) | yes |
| rfc6962 | yes (rfc-editor) | yes (Jun 2013, Experimental; obsoleted by RFC 9162) | yes (split at the largest power of two below n) |
| shor97 | yes (Crossref) | yes | yes |
| mosca15 | yes (ePrint) | yes | yes, broadly: the abstract stresses long-term confidentiality |
| bhms17 | yes (Crossref) | yes | yes |
| rfc9955 | yes (rfc-editor) | yes (Jul 2026, Informational, 4 authors) | yes (WNS and SNS; "at least one component" aim) |
| ghp18 | yes (Crossref) | yes | yes |
| bbfgs19 | yes (Crossref) | yes | yes |
| xwing24 | yes (CiC page and ePrint PDF) | yes (CiC 1(1) 2024, DOI 10.62056/a3qj89n4e) | yes (Thms 1–3, label first) |
| xwingdraft | yes (ietf.org) | yes (-11, 23 Sep 2026, 3 authors) | yes (label last, ek check required, FO caveat, 3 vectors, RO + gap-CDH statement) |
| sikeridis20 | yes (Crossref) | yes | yes |
| paquin20 | yes (ePrint and Crossref) | yes (pp. 72–91) | yes |
| kampanakis24 | yes (NDSS PDF, ePrint) | yes (the printed title matches; Crossref metadata differs) | yes |
| kemtls20 | yes (ePrint) | yes; DOI missing | yes |
| sarbnps2526 | yes (search: text of the PDF) | yes (1 Apr 2025 – 31 Mar 2026) | yes (date-only "as at 31 December 2025" notes) |
| ewn2026 | yes | yes (20 Oct 2026, EWN) | not cited (N17) |
| ficact | yes (search: acts.co.za and FIC PCC text; the direct URL was refused) | yes | yes (5 years from termination or conclusion); N12 |
| iso18004 | yes (search: iso.org listing) | yes (Ed. 4, 2024-08) | yes (2,953 B at v40-L; Structured Append up to 16 symbols) |
| sarbpem2026 | yes | yes (23 Sep 2026) | mostly (N11) |
| kganyago2026 | yes (SARB PDF; BIS copy) | yes (20 Oct 2026) | yes: 507 m, R485.6 bn, 1.36 bn, 8.47 bn in fn. 6–7 (N14) |
| rogaway06 | yes (Crossref) | yes (title subtitle: N17) | yes |
| batchsig24 | yes (Crossref, ePrint, PDF) | yes (pp. 163–186, 8 authors) | yes; the paper derives no closed-form optimum, which supports the novelty sentence |
| rfc10073 | yes (rfc-editor) | RFC 10073, Nov 2026, Standards Track, 5 authors; URL and month: N15 | yes (M′ layout, Label as ML-DSA context, EUF-CMA if one component is EUF-CMA and PH is CR, not SUF-CMA vs quantum, WNS) |
| mtcdraft | yes (ietf.org) | yes (-05, 6 Jul 2026, 5 authors) | yes |
| haberstornetta91 | yes (Crossref) | yes | yes |
| bhs93 | yes (Crossref) | yes | yes |
| crosbywallach09 | yes (search: usenix page; WebFetch refused) | yes | yes |
| anthp1 | yes (raw GitHub README and PDF via curl; GitHub tree page blocked by robots) | yes (Nov 2026, Apache 2.0) | yes: abstract; Lean time 2^(c·rank⁸·log²n); rank over ℤ > 2^10400 for ML-KEM-512; "galactic" |
| anthp2 | yes (PDF) | yes | yes (Ajtai/Regev reductions extended below the smoothing parameter) |
| anthp3 | yes (PDF) | yes | yes |
| anthp4 | yes (PDF) | yes | yes |
| anthhawk26 | yes (search: anthropic.com page) | yes (28 Jul 2026, Frontier Red Team) | approximately (N13) |
| cirg26 | yes (curl; WebFetch refused) | yes (30 Nov 2026) | yes, except the attribution in S10 |
| nsapr26 | primary URL returned 403; the same URL is linked by Quantum Computing Report, and the content is corroborated by Security Affairs, CSO and eWeek | yes (2 Dec 2026) | yes |
| nsaadv26 | primary URL returned 403; same corroboration | PP-26-4956 yes; PDF dated 1 Dec (N10) | yes (EdDSA flagged in the inventory step, per CSO) |
| jointstmt26 | yes (White House PDF via curl) | yes (2 Dec 2026, ONCD/NSA/CISA) | yes ("no immediate and widespread threat") |
| cnsa2faq | primary URL returned 403 (UNVERIFIED primary); Quantum Computing Report links the same URL as v2.2 | year missing (S11) | yes (CNSA 2.0 suite; 2027 acquisitions) |
| sp800208 | yes (Crossref) | yes | yes |
| rfc8554 | yes (rfc-editor) | yes | yes (LMS sizes reproduce: 1,772 / 2,828 / 3,604 B) |
| nistir8545 | yes (Crossref) | yes (11 Mar 2025, 17 authors) | yes (HQC selected) |
| frodo16 | yes (Crossref) | yes | yes |
| dang25slh | yes (csrc PDF via curl) | yes (25 Sep 2025) | yes (about 0.2 s, SLH-DSA-SHA2-128s, 3.1 GHz Xeon E3-1220 Haswell) |

**RFC and FIPS status as of 9 Dec 2026:**

- RFC 10073: Standards Track, November 2026.
- RFC 9955: Informational, July 2026.
- RFC 6962: Experimental, obsoleted by RFC 9162.
- RFC 8032: Informational (IRTF).
- RFC 8554: Informational (IRTF).
- FIPS 203, 204 and 205: final, 13 Aug 2024.
- FIPS 206: not final, and I found no published draft (N9).

## 5. Numbers

All figures below match. The checks were:

- `verify_math.py`: all 16 checks pass.
- Independent scripts in `/tmp/ref9/`: `check_timer.py`, `case.py` and `qr.py`, which hard-codes the ISO byte-mode capacity table.
- Hand computation.
- A comparison of every benchmark sentence with `bench.json` and `sizes.json`.

| Quantity (location) | Paper | Recomputed / source | OK? |
|---|---|---|---|
| ε = 1 − log₂(e ln 2) | < 0.0861 | 0.0860713 | yes |
| LC-H1 n_opt, c\*, gain (§4, Table 2) | 64, 244.7, 13.8 | 64, 244.70, 13.78 | yes |
| Table 2, all 14 rows | — | identical | yes |
| CT(200) vs c(256); 97 sizes; N=17 CT | 269.03 / 269.18; 97; 338.8 vs 350.9 | 269.025 / 269.176; 97; 338.81 / 350.88 | yes |
| Ex. 1 (λ, N, costs) | 16.1, 65, 5; 770.6 / 907.3 / 751.4 / 757.8 | 16.07, 65, 5; identical | yes |
| Obs. 1 thresholds (padded / complete) | 2.50, 10.88, 21.45 / 1.49, 1.99, 2.50 | 2.495, 10.882, 21.453 / 1.495, 1.99, 2.495 | yes |
| Obs. 1 examples | 3373.0 vs 2345.8; 3373.0 vs 2250.7; 244.7 vs 261.4 | identical | yes |
| λ (PayShap, EFT, card) | 16.1, 43, 268 | 16.07, 43.10, 268.40 (365.25-day year; N7) | yes |
| Storage table, all cells (R0/R1/R2 × 3 suites) | — | identical (e.g., 142.85, 0.266, 10.36 TB at card volume) | yes |
| R1 N at 1 s; gains | 537; 537× / 33× | 537 (538 with 365-day years); 537, 33 | yes |
| Bandwidth | 3.37 / 4.63 MB/s per 1k tx/s; 0.91 | 3.373 / 4.627; 0.905 | yes |
| QR table (7 rows × 5 columns) | — | identical | yes |
| Dual table (17 rows); 55.2 (+23%), 107.7 (+44%), 13.8 (+5%), 25.7, HSS 28.0 (+11%) | — | identical (brute force D1, and by hand for 5 rows) | yes |
| Keys-travel 5,357 / 265.9 / 13,245 / 307.7 / +16% | — | identical | yes |
| Measured 266.9 / 317.2 / 388.9, +19% | — | `sizes.json` identical, but keys excluded (S2) | value yes, description no |
| Bench medians and IQRs (Table 8, 37 rows) | — | `bench.json` identical | yes |
| VerRatio 0.58; 4,405 tx/s/core; 3.7 µs | — | 0.585; 4,405.0; 3.717 | yes |
| SLH sign 765 ms (IQR 69); 1.31 roots/s; verify 740 µs; 1.05 roots/s; 80% | — | 765.07 / 69.2; 1.307; 740.2; 1.048; 80.2% | yes |
| VZEROUPPER 16.1 vs 0.27 ms, ×60 | — | 16.099 / 0.2685; 59.96 | yes |
| "most expensive operation" (§7 item 3) | 237.9 µs | false against Table 8 | **no (S1)** |
| LMS/HSS sizes | 1,772 / 2,828 / 3,604 | from RFC 8554 formulas | yes |
| 2^20 signatures at 1 root/s | about 12 days | 12.14 days | yes |
| X-Wing sizes | 1,216 / 1,120 | draft -11 | yes |

## 6. Claims against Lean (Appendix A and "Machine-checked results")

- **Pins.** These are confirmed from `lean-toolchain` and `lake-manifest.json`:
  - lean-batching: v4.34.1 with Mathlib `d13f23b723b8…`.
  - lean-records: v4.36.0 with VCVio `3bfc8783…`.
- **CI.** `.github/workflows/lean.yml` runs `lake build --wfail` and `check_axioms.py` on each push or pull request that touches either project, as the paper says.
- **Names.** All 79 names in Appendix A exist in the stated modules; for Prop. 3 the module is now `PoissonProcess`.
- **Axiom spot check.** I ran `leancheck` on `drafts/scratch_ref9_axioms.lean` in both projects; both exit 0.
  - All 55 lean-batching headline theorems report `[propext, Classical.choice, Quot.sound]`.
  - All 16 lean-records headline theorems report the standard axioms or a subset: `Fmt_inj` and `recompute_padding_confusion` use only `[propext, Quot.sound]`.

| Paper | Lean (checked statement) | Faithful? |
|---|---|---|
| Prop 1, Lemma 1 | `throughput_le` / `isGreatest` (fluid-model `Sustainable`), `signer_*`, `capacity_ratio` (B, C > 0, P + Aᵢ > 0, Vᵢ > 0) | yes, with the same hypotheses |
| Prop 2 | `frel_*` | yes |
| Thm 1 | `nopt_isMinimiserR`, `minimisersR_eq`, `minimiserR_unique_iff'`, `nopt_octave`, `nopt_mem_floor_ceil` (r > 1), `nopt_not_mem_floor_ceil` (r ≤ 1/2) | yes; the last is not sharp (S6) |
| Cor 1 | `corR_*`, `FoptR_*` (r > 1) | yes |
| Thm 2 | `Trees.*` (h ≥ 0); `unpadded_b`, `minimisersB_of_*`, `unpadded_d` (IsGlobalMin over n ≥ 1) | yes |
| Lemma 2 | `delay_mean_per_batch` (needs marginals only), `delay_longrun` (a.s.), `exists_iid_exp` | yes |
| Thm 3, Ex 1 | `latency_*` (section hypotheses 1 ≤ N < n_opt, N not a power of two), `latency_example_*` (minimisers only) | yes |
| Prop 3 | `timer_cost_padded_exp`, `timer_cost_complete_exp`, `timer_delay_longrun_records_exp`, for i.i.d. Exp(λ) arrivals; empty windows cost 0 | yes (Lean reads ⌈log₂ 0⌉ as 0; N2) |
| Cor 3 | `dual_cost_bound(_of_nonneg)`, `dual_cost_bound_fails`, `dual_nopt_mono`, `dual_R1`, `epsDual_lt` | yes |
| Def 2, Fmt | `composite`, `lcH1Scheme`, `Fmt_inj`; bytes as in the paper | yes |
| Thm 4 | `unforgeableAdvantage_le` (generic components, injective encoding, explicit reductions and finder), `lcH1_*`, `queryCount_main₁/₂` | yes; classical adversaries, no running times (as stated) |
| Prop 5 | (a) `hdet`; (b) abstract `recover`/`reSign`/`good` with `Complete δ₂`; (c) per-key ε bounds with `Complete δᵢ` | yes (N6 on the quantifier) |
| Prop 6 | `stripAdvantageEd_le`, `stripAdvantageML_le` (identifier or context differs; different pre-hashes allowed), LC instances | yes |
| Prop 7 | `prop_dual` (identifier-aware freshness, which is stronger), `prop_dual_record` (the paper's literal game), `recompute_padding_confusion`; stateless anchor, abstract primary; chaining with Thm 4 done on paper | yes, as stated |

**Wording.**

- The paper never claims a "first proof" or "quantum-proof" security.
- It confines the security proofs to classical adversaries.
- It lists exactly what is not mechanised: running times, remarks, the R1 and R3 work clauses, storage, Obs. 1, Thm 5 and the numbers.
- The only scope wording to tighten is the query-count sentence (N8).

## 7. Presentation

- **Readability.** The paper is clear, and its statements are carefully hedged.
- **Abstract against body.** They are consistent apart from N1 and N20.
- **Licence line.** It matches the repository: `LICENSE` is Apache-2.0, and `paper/LICENSE` covers the paper text, figures and tables under CC BY 4.0.
- **AI disclosure and data availability.** See S7 and S8.
- **Build.** The PDF builds with no LaTeX warnings and no undefined references (28 pages). BibTeX gives one warning (S11).

## Appendix B. Ready-to-file upstream issue (CIRCL)

**Title:** `sign/internal/dilithium`: AVX2 assembly returns without VZEROUPPER, slowing later legacy-SSE code (e.g. SHA-NI SHA-256) on the same thread

**Body:**

- **What happens.** In v1.6.5, `sign/internal/dilithium/amd64.s` contains 10 AVX2 functions (`nttAVX2`, `invNttAVX2`, `mulHatAVX2`, `addAVX2`, `subAVX2`, `packLe16AVX2`, `reduceLe2QAVX2`, `le2qModQAVX2`, `exceedsAVX2`, `mulBy2toDAVX2`). They use YMM registers and return without `VZEROUPPER`, and the avo generator `sign/internal/dilithium/asm/src.go` never emits one.
- **Why it matters.** On x86-64 this leaves the upper YMM state dirty. Subsequent non-VEX SSE code on the same goroutine or thread then pays a state-transition or false-dependency penalty. This includes Go's `crypto/sha256` SHA-NI path.
- **Measurement.** One ML-DSA-65 `Verify` followed by 2,047 SHA-256 calls took a median of 16.1 ms (10 runs). With `VZEROUPPER` issued after the ML-DSA call it took 0.27 ms, about 60× faster. The setup was Intel Xeon @ 2.30 GHz, 2 vCPU, Go 1.25.0, linux/amd64.
- **Reproduction.** `pq-core` benchmark "ML-DSA-65 Verify + 2047×SHA-256" (with and without `internal/simdfix`).
- **Suggested fix.** Call `VZEROUPPER()` before every `RET()` in the avo generator for functions that touch YMM registers, and regenerate `amd64.s`. Outputs are unchanged.
- **Before filing.** Search the CIRCL issues once more, and add the CPU flags of the benchmark VM.
