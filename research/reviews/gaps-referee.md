# Referee report: the four "gap" additions to `lean-records` (Appendix D bytes, second sentence of `prop:dual`, `thm:beuf` query count, literal-PST attack)

Referee: ref13, an independent adversarial check, 9 December 2026. I did not write this work. I changed no library or paper file and ran no git command that changes state. My scratch file is `lean-records/drafts/scratch_ref13_gaps.lean`; my Python scripts are in `/tmp/ref13/` (outside the repository).

**Commit.** The brief names `12d8087`. That commit changes only `paper/main.tex`, `paper/main.pdf` and `research/paper1-corrections.md`. The Lean work is in its parent `be1556d`, which has the same timestamp: it adds `Rfc10073/AppendixD.lean` and `Renewal/LiteralPST.lean`, extends `DualAnchorP1.lean` and `MerkleBatch.lean`, updates the docstrings of `Encoding.lean` and `HashModel.lean`, and adds 40 `#print axioms` lines (456 to 496). I reviewed `be1556d` (Lean) and `12d8087` (paper 1 text).

Severity scale: **blocker**: a claim that rests on this work would be false. **should-fix**: fix before the claim is made, or before release. **nit**: polish.

## Verdict

**Accept the Lean, with no blockers.** All four additions are sound and non-vacuous, and each states what it is claimed to state:

- (a) My own re-extraction of RFC 10073 Appendix D agrees with all six Lean literals, byte for byte. The theorems are about the library's `mPrimeWith`, `rfcPrefix`, `labelP256`, `ctxAppendixD` and `sha512Example`, not about a copy.
- (b) `prop_dual_second` is exactly the paper's second sentence, with the adversaries named. The chained theorems are the two sentences together, for the paper's game and for a stronger one. The hypothesis the paper leaves implicit (that LC-H1 signs a pair (γ, m), so `M_rt` needs an application context) is explicit in Lean and shown to be satisfiable.
- (c) The query count is about `sigReduction`, the reduction in `thm:beuf`'s bound (`(sigReduction …).main = reductionMain …` holds by `rfl`).
- (d) The literal verifier is the library verifier minus exactly the token-time conjunct. The counterexample uses the same `hreduction` (B'_i) and `hcrReduction` (C_h), and the same right-hand side as `hadvantage_le`.

What has to change is the papers. Paper 2 still says, in seven places, that these four things are *not* mechanised; those sentences are now false (understatements, so not unsafe, but wrong). For (d), the toy instance is degenerate in one respect that the wording must carry: its scheme is universally forgeable. A trivial forger has EUF-CMA advantage 1 there (my `Ref13.triv_adv_one`). So the result shows that *the theorem's reductions* fail without the check. It does not show that a verifier without the check is insecure.

## Findings

| ID | Severity | Location | Problem | Fix |
|---|---|---|---|---|
| S1 | should-fix | `paper2/main.tex` l.211 (leanref of Lemma `lem:encoding`), l.212 (statement (c)), l.214–217 (paragraph and TODO), l.414 (Scope, "Standards"), l.419 (Correspondence: "One should-fix item … remains open: … Appendix D … by length only") | Now false: Appendix D's two representatives are checked byte for byte (`appendixD_bytes`). | Use the wording in §(a) below. |
| S2 | should-fix | `paper2/main.tex` l.161 ("By inspection, B_sig makes one signing query per batch query; no query count is proved for this theorem"), l.411 ("For Theorems thm:beuf and thm:dual the query counts are by inspection") | Now false for B_sig. | Use the wording in §(c). |
| S3 | should-fix | `paper2/main.tex` l.372 ("this attack is argued in the library's documentation …, not mechanised"), l.418 (Not mechanised: "The attack that motivates …") | The attack is now mechanised. The replacement must say what the toy shows: the bound fails *for these reductions*. In the toy, the scheme is forgeable by anyone (a no-query forger wins EUF-CMA with probability 1, `Ref13.triv_adv_one`), hash 0 is constant and hash 1 is a one-bit function. A reader must not come away with "PST's verifier is insecure". The attack also shows service i's forged token at t₁ < pol(i) ≤ b_i, inside service i's trusted period: a reduction that judged freshness when the token first becomes visible would catch it. | Use the wording in §(d). Keep "any bound for a hashed verifier without that check" under Not mechanised. |
| S4 | should-fix | `paper2/main.tex` §`sec:lcd1`, paragraph after `prop:lcd1` ("so composing the bound with the composite theorem of the companion paper is a step on paper") | Now false: `prop_dual_composite`, `prop_dual_lcH1`. | Use the wording in §(b). |
| S5 | should-fix | `paper/main.tex` l.343 (LC-D1 text: "by the LC-H1 composite on M_rt"), Prop. `prop:dual` second sentence | Def. `def:lch1` signs pairs (γ, m), so "LC-H1 on M_rt" does not type-check as written. Lean makes the root message a pair (`encRoot : L × Bid × D → AppContext × Mc`), and the anchor signs the same pair. The paper names none of the second sentence's adversaries. The Machine-checked paragraph (l.433, as changed in `12d8087`) is correct but narrower than the theorem ("under a fixed application context" is the witness `canonicalCtx`, not a hypothesis of `prop_dual_lcH1`). | Use the wording in §(b). |
| S6 | should-fix | `AppendixD.lean` module docstring and l.44 ("generated by `drafts/appendixD_extract.py`") | `lean-records/drafts/` is git-ignored (`.gitignore:11`), so the script that the docstring gives as the literals' provenance, and that it credits with the `hashlib` check of `PH(M)`, is not in the repository or a public release. The theorems do not depend on it (I re-extracted independently), but the provenance claim cannot be reproduced. | Commit the script under `lean-records/scripts/`, or reword: "extracted from the RFC text by script (not in the repository) and re-extracted independently in `research/reviews/gaps-referee.md`". |
| N1 | nit | Brief and provenance | The Lean is in `be1556d`, not `12d8087` (the coordinator confirmed this during the review). | Cite `be1556d` for the Lean. |
| N2 | nit | `DualAnchorP1.lean` "Main statements", `MerkleBatch.lean` "Main statements" | The new theorems are mentioned in Scope (DualAnchorP1) or not at all (MerkleBatch) in these lists. | Add `prop_dual_second(_lcH1)`, `prop_dual_composite`, `prop_dual_record_composite`, `prop_dual_lcH1`, `canonicalCtx_hypotheses`; `queryCount_reductionMain`, `queryCount_sigReduction_le`. |
| N3 | nit | `LiteralPST.lean` `exp_euf_forge`; paper wording | B'_0's advantage 0 rests on its fallback output `default = ((0,0,false), false)`: the `Inhabited Bool` signature `false` does not verify. With a verifying default, B'_0 would win. This is legitimate (the theorem is universal in the instance, and `thm:backdate`(c) relies on the same fact), but say it. | Paper: "B'_0 finds no fresh forgery and outputs a default pair that does not verify" (as for `thm:backdate`(c)). |
| N4 | nit | `not_hadvantageLit_le` docstring ("the literal-verifier version of `thm:hash-renew` is false"); module docstring item 3 and README row ("fails for the literal verifier") | Correct only with "for its reductions" understood. | Append "for its reductions `B'_i`, `C_h`", and note that a no-query forger wins EUF-CMA in the toy. |
| N5 | nit | Paper 2 l.372 (optional remark) | The literal check plus non-decreasing link times implies the token-time check: `time_j ≤ n_j < hpol(alg_j)`. The attack needs t₁ < t₀, so a verifier that orders link times also stops it. The library's earlier ordered verifier did. | Optional sentence: "A verifier that also requires non-decreasing link times implies this check." |
| N6 | nit | `DualAnchorP1` second-sentence section | The anchor `sigA` signs pairs `(γ, m)`, while the paper's anchor signs `M_rt`. With a fixed γ₀, every query and the output of B_A carry γ₀, so this is the same as an anchor on `M_rt`. That step is trivial but not mechanised. | Mention it in the paper's Lean correspondence, or leave it implied by "the anchor signs the same message". |
| N7 | nit | `canonicalCtx_hypotheses` | The witness takes tree inputs encoded by themselves (`X = TreeInput …`) and `Mc = L × Bid × D`, not byte strings. Byte-level injectivity stays an assumption, as paper 2's Scope ("Encodings") already says. | None needed. |
| N8 | nit | `lean-records/README.md` (uncommitted working copy) | It contains the literal placeholder `CI_SENTENCE` in the Status paragraph. It is outside this commit; noted in passing. | Fill in or remove before committing. |

---

## (a) `Rfc10073/AppendixD.lean`: RFC 10073 Appendix D byte for byte

**Independent extraction.** I wrote `/tmp/ref13/extract.py` without looking at the authors' script. It finds Appendix D in `rfc10073.txt` (body lines 3369–3468, after the table of contents), parses each `Prefix:`, `Label:`, `len(ctx):`, `ctx:`, `PH(M):` and `M':` field, and joins hex continuation lines. Results:

- `M'` is 130 bytes (empty context; RFC l.3426) and 138 bytes (ctx `0813061205162623`; l.3463).
- The two Prefix values agree, and both are the ASCII string `CompositeAlgorithmSignatures2025`; that string is also the §2.2 constant (l.447–451).
- The two `PH(M)` values agree, and `hashlib.sha512(bytes(range(10)))` equals them.
- Assembling Prefix ‖ Label ‖ len ‖ ctx ‖ PH(M) in Python reproduces both printed `M'` exactly.

`/tmp/ref13/cmp.py` then parsed the six `0x..` literals out of `AppendixD.lean`. `prefixD`, `labelD` (= `b"COMPSIG-MLDSA65-ECDSA-P256-SHA512"`, 33 bytes), `ctxD`, `phD`, `mPrimeDEmpty` (130) and `mPrimeDCtx` (138) all equal my bytes.

**In Lean** (scratch file), with literals generated from *my* extraction, not theirs:
- `mPrimeWith labelP256 emptyCtx sha512Example = refEmpty` and `mPrimeWith labelP256 ctxAppendixD sha512Example = refCtx` hold by `decide`;
- `mPrimeDEmpty = refEmpty ∧ mPrimeDCtx = refCtx` holds by `decide`;
- sensitivity: `mPrimeWith rfcLabel emptyCtx sha512Example ≠ refEmpty` (the Ed25519 Label), and a one-byte change of the context also gives `≠`.

**About the library, not a copy.** `appendixD_bytes` is stated with the library constants `rfcPrefix`, `labelP256`, `ctxAppendixD`, `sha512Example` and the library function `mPrimeWith` of `Encoding.lean` (l.111: `rfcPrefix ++ label ++ Composite.len8 ctx.1 ++ ctx.1 ++ h.1`). `mPrime` is `mPrimeWith rfcLabel` by definition (`mPrime_eq_mPrimeWith : … := rfl`). `mPrime` is the representative used by the security theorems (`Unforgeability.lean` l.64–131: `composite ed mldsa mPrime sha512 labelCtx`, `mPrime_injective`). This closes `rfc10073-referee.md` S4 exactly as it asked.

**Scope that must travel with the claim.** Appendix D is for the ECDSA-P256 composite, so it checks the Prefix, the field order, the length byte and the positions of the context and digest. The Ed25519 composite's 30 Label bytes are checked only against their ASCII string (`rfcLabel_eq_ascii`). The RFC's §6 Label (l.1510) is that string; I checked this by grep. SHA-512 is not computed in Lean: `PH(M)` is the printed literal. All proofs are kernel `decide`/`rfl`, with no `native_decide`.

**Safe wording, paper 2.**
- Lemma `lem:encoding`(c): "(c) With the ECDSA-P256 label of the RFC's Appendix~D, the message $M=\mathtt{00\,01\cdots09}$, its digest $\delta_0=\text{SHA-512}(M)$ given as the printed 64-byte literal, and the empty and the 8-byte context printed there, $\Mp$ equals the two printed message representatives (130 and 138 bytes) byte for byte, and $\Prefix$ is the printed Prefix. For the Ed25519 label and the empty context, $\Mp$ equals a 127-byte vector computed with Python from the same formula."
- leanref (c): `\lean{Rfc10073.AppendixD.appendixD_bytes}, \lean{mPrimeWith_appendixD_emptyCtx}, \lean{mPrimeWith_appendixD_ctx}, \lean{mPrime_eq_mPrimeWith}; \lean{Rfc10073.mPrime_example}`.
- Replace the paragraph at l.214 and delete the TODO: "Part~(c) checks our reading of the RFC against the only representatives it prints. Appendix~D gives them for the ECDSA-P256 composite, not for the Ed25519 one. The Lean construction takes the label as a parameter, and the Ed25519 representative $\Mp$ is by definition its instance at $\Label$ (\lean{mPrime_eq_mPrimeWith}). The check therefore covers the Prefix, the field order, the length byte and the positions of the context and the digest; the 30 bytes of $\Label$ are checked against their ASCII string only. SHA-512 is not computed in Lean: the digest enters as the 64-byte value printed in the RFC, which we recomputed with Python. The byte literals were extracted from the RFC text by script and re-extracted independently by a separate referee."
- Scope l.414: "Of the vectors printed in RFC~10073, only the two message representatives of Appendix~D (ECDSA-P256 label) are checked byte for byte in Lean; its full test vectors, which need real ML-DSA and Ed25519, are not checked."
- l.419: delete "One should-fix item of the earlier reports remains open: …", or say "The earlier should-fix item on the Appendix~D representatives is closed (Lemma~\ref{lem:encoding}(c))."

## (b) `DualAnchorP1.lean`: the second sentence of `prop:dual`

**Paper** (`paper/main.tex` l.343–351). (1) Pr[A wins] ≤ min{Adv(LC-H1, B_P), Adv(Sig_A, B_A)} + Adv_cr(H_tree, C); (2) "by Theorem `thm:composite` the first term is at most the minimum of the Ed25519, ML-DSA-65 and anchor advantages plus a SHA3-512 collision term."

**Lean.**
- `prop_dual_second`: min{Adv(composite, B_P), Adv(sigA, B_A)} ≤ min{min{Adv(sig₁, B₁(B_P)), Adv(sig₂, B₂(B_P))}, Adv(sigA, B_A)} + Adv_cr(H, C(B_P)). This holds for abstract components, any `enc` injective in (γ, δ), and any ctx. The proof is `Composite.unforgeableAdvantage_le` applied to `primaryReduction`, then `min_le_min_min_add_of_le`. That lemma (x ≤ min a b + c ⇒ min x y ≤ min (min a b) y + c in ℝ≥0∞) is correct: `min_add_add_right` plus `le_self_add`.
- `prop_dual_second_lcH1`: the same, for `lcH1Scheme = composite sig₁ sig₂ (Fmt lcH1) H ctxH1`, i.e. the paper's `Fmt`, suite "LC-H1" and ctx₂ = "LatticeCore/LC-H1". I checked the bytes of `ctxH1` and `lcH1`. Injectivity is discharged by `Fmt_inj`.
- `prop_dual_composite`, `prop_dual_record_composite`, `prop_dual_lcH1`: Pr[A wins] ≤ min{Ed, ML, anchor} + Adv_cr(H, C(B_P)) + Adv_cr(H_tree, C), for the identifier-aware game (stronger than the paper's) and the literal record game.

**Equivalent, stronger or weaker.** For the paper's composite the second sentence is **equivalent**: the same inequality, with the paper's encoding and context. Lean is **more general** (abstract components, any injective encoding) and **more specific** (it names B₁(B_P), B₂(B_P), C(B_P), which the paper does not). The chained bound is the paper's two sentences combined, proved for a game at least as strong as the paper's.

**Implicit hypotheses.**
1. *Injective encoding.* `henc` is a hypothesis of the generic version and is discharged by `Fmt_inj` in the `_lcH1` versions. `hR` (injective `encRoot`) and `hT` (role-injective tree encoding) are as in `prop_dual`.
2. *Application context.* LC-H1 signs (γ, m), so the root messages live in `AppContext × Mc` and `encRoot` must choose γ. The section docstring says this explicitly.
3. *The anchor signs the same pair* (N6).

**Satisfiable?** `canonicalCtx_hypotheses` gives `hR` and `hT` for `encRoot = fun x => (γ₀, x)` and `encTree = id`. In my scratch file, `prop_dual_lcH1` applied to `Params.canonicalCtx d th label γ₀` with `γ₀ : Composite.AppContext` elaborates, so the types line up and all hypotheses of the LC-H1 chain are dischargeable together. The game's non-triviality was established earlier (`advantage_noQueryAdversary`, `dualanchorp1-referee.md`).

**Safe wording.**
- Paper 1, LC-D1 text (l.341): "In LC-D1 the root is signed twice: by the LC-H1 composite on the message $(\gamma_{\mathrm D},M_{\mathit{rt}})$, for a fixed application context $\gamma_{\mathrm D}$, and by an anchor scheme $\Sig_A$ (SLH-DSA or LMS) on the same message."
- Paper 1, `prop:dual` second sentence: "…and, by Theorem~\ref{thm:composite} applied to $\mathcal B_P$, the first term is at most $\min\{\Adv_{\Sig_1}(\mathcal B_1(\mathcal B_P)),\Adv_{\Sig_2}(\mathcal B_2(\mathcal B_P)),\Adv_{\Sig_A}(\mathcal B_A)\}+\Adv^{\mathrm{cr}}_{H}(\mathcal C(\mathcal B_P))$, with $\Sig_1$ Ed25519, $\Sig_2$ ML-DSA-65 and $H$ SHA3-512."
- Paper 1, Machine-checked paragraph (replaces the last-but-one sentence of l.433): "For the second sentence of Proposition~\ref{prop:dual}, Lean applies Theorem~\ref{thm:composite}, with the paper's $\Fmt$ and $\mathit{ctx}_2$, to the reduction $\mathcal B_P$. There the root message is an LC-H1 message $(\gamma,M)$, for example $(\gamma_{\mathrm D},M_{\mathit{rt}})$ with a fixed context, and the anchor signs the same message; the chained bound holds for the explicit adversaries $\mathcal B_1(\mathcal B_P)$, $\mathcal B_2(\mathcal B_P)$, $\mathcal B_A$, $\mathcal C(\mathcal B_P)$ and $\mathcal C$." (The current sentence is not wrong, only narrower.) `tab:lean` row: add `\lthm{prop\_dual\_composite}`.
- Paper 2, after `prop:lcd1`: "The primary scheme is abstract in Proposition~\ref{prop:lcd1}. With the companion paper's composite as primary scheme, root messages are composite messages $(\gamma,m)$, and the bound composes with the composite theorem applied to $\B_P$ (\lean{DualAnchorP1.prop_dual_composite}, \lean{DualAnchorP1.prop_dual_lcH1}). The stateful anchor LMS, which that paper also considers, cannot be expressed (Section~\ref{sec:scope})."

## (c) `MerkleBatch.lean`: query count of B_sig

**Is it about the reduction in `thm:beuf`'s bound?** Yes. `advantage_le` bounds by `unforgeableAdvantage (sigReduction sig H d adversary)`. `sigReduction`'s `main` is `reductionMain H d adversary.main` (my scratch file checks `(sigReduction sig H d adv).main = reductionMain H d adv.main := rfl`). `queryCount_sigReduction_le` is stated with `sigReduction` itself.

**What it says.**
- `queryCount_reductionMain`: for *every* `(pk, sk)` (not only those in keygen's support) and every forger, the length of `sig.runWithSigningOracle`'s log for `reductionMain` has the same distribution as the length of the batch log of `(scheme sig H d).runWithBatchOracle ((pk, s), sk)`, with `s ← H.keygen`. VCVio's `runWithSigningOracle` logs only signing queries (`signingOracle` is `withLogging`), not coin queries, so the left side counts exactly signing queries. The proof is from the joint-distribution simulation lemma `map_runWithSigningOracle_reductionMain`, so "on each run they are equal" is justified as a coupling.
- `queryCount_sigReduction_le`: if every run of A against the batch oracle under `((pk, s), sk)`, for every s in keygen's support, makes ≤ q batch queries, then every run of B_sig against the signing oracle under `(pk, sk)` makes ≤ q signing queries.

This matches the paper's "one signing query per batch query" (l.159). It is the same pattern as `Composite.queryCount_main₁/₂`. Batches have at most 2^d entries by type, and an empty batch still costs exactly one signing query, on the all-padding root.

**Safe wording, paper 2.**
- l.161, replacing the last sentence: "$\B_{\mathrm{sig}}$ makes exactly one signing query per batch query: the number of its signing queries has the distribution of the number of batch queries of $\A$ in the real game, and it is at most $q$ whenever every run of $\A$ makes at most $q$ batch queries (\lean{MerkleBatch.queryCount_reductionMain}, \lean{MerkleBatch.queryCount_sigReduction_le})."
- Add to the `thm:beuf` leanref: `\lean{MerkleBatch.queryCount_sigReduction_le}`.
- l.411: "…the generic composite's equal query counts behind Theorem~\ref{thm:rfc-euf}, and one signing query per batch query for $\B_{\mathrm{sig}}$ in Theorem~\ref{thm:beuf}. The query counts of $\C$ in Theorem~\ref{thm:beuf} and of $L$ and $R$ in Theorem~\ref{thm:dual} are by inspection."

## (d) `Renewal/LiteralPST.lean`: the literal PST verifier

**Exactly the library verifier minus one check?** Yes. `HLinkOK` (`HashModel.lean` l.206) is six conjuncts, the last being `P[j].time < hpol P[j].alg`; `HLinkOKLit` is the first five, verbatim. `hLinkOK_iff_lit` proves `HLinkOK ↔ HLinkOKLit ∧ P[j].time < hpol P[j].alg` with `simp only [and_assoc]` alone, so the conjunct order is identical. `HChainOKLit`, `HWinsLit`, `hexperimentLit` and `hadvantageLit` are verbatim copies of `HChainOK`, `HWins`, `hexperiment` and `hadvantage`, with only the link predicate replaced (I compared them line by line). `hadvantage_le_hadvantageLit` holds. The literal check keeps PST's "valid when the next link is made" (`start ≤ n_j < pol`, `n_j < hpol`). Like the library, it does not order link times (see N5).

**The same reductions?** Yes. The right-hand side of `exists_literal_verifier_counterexample` is the right-hand side of `hadvantage_le` symbol for symbol: the sum over `Finset.univ.filter (fun i => E.start i ≤ tver)` of `unforgeableAdvantage (hreduction E i A)`, plus the sum over h of `keyedCRAdvantage (E.hash h) (hcrReduction E h A)`. The instance arguments are the ones `hadvantage_le` would use (`Inhabited Bool`, `NeZero 2`). The hypotheses of `thm:hash-renew` hold: `pol = brk`, `hpol = hbrk`, and m = 2. The filter is non-empty (`start 0 = 0 ≤ 3`), so B'_0 really is in the sum. `not_hadvantageLit_le` derives the negation of the universally quantified literal bound, at fixed small types, which suffices for a counterexample.

**Non-vacuous?** Yes. The literal advantage is 1 and the right-hand side is 0, so the bound fails strictly. With the check, the advantage is 0 (`forge_full_loses`), consistent with `thm:hash-renew`. I traced the run by hand (`run_forge`). The renewal at t=1 under hash 1 signs (1, 1, false); the stamp of `(false, [])` at t=3 under constant hash 0 signs (3, 0, false), which is the forged message. Literal link 0 then passes (next time 1 < hpol 0 = 2), link 1 passes at tver = 3, and the log has no (3, (true, [])) entry. The checked link 0 fails, since 3 ≥ hpol 0. B'_0 runs uncut (no clock query ≥ 10), and by its end (3, 0, false) has been signed, so it outputs its default, which does not verify. C_0 is cut at 2, before the stamp at 3. C_1 sees (true, [tok0]) both stamped and as the visible prefix, so it finds no collision. The witness clause exposes t₁ = 1 < hbrk 0 = 2 ≤ t₀ = 3 < brk 0 = 10 and x ≠ (d, []) with H_0(x) = H_0(d, []), which is the paper's scenario (l.372).

**Degeneracy that matters for the wording.** The scheme accepts σ = true for everything, so it is forgeable by anyone. Hash 0 is constant and hash 1 has one output bit. In this instance **another** reduction wins EUF-CMA with probability 1: `Ref13.triv_adv_one` (scratch) proves that the no-query forger outputting `((0,0,false), true)` has advantage 1. So `hadvantageLit ≤ Adv_EUF(B) + …` holds there for some B. The theorem shows that the reductions of `thm:hash-renew` (B'_i judges freshness at the end of its run) do not extend to the literal verifier. It does **not** show that the literal verifier is insecure with secure components. Indeed, under conservative policies the attack shows service i's forged token at t₁ < pol(i) ≤ b_i, during i's trusted period. The general theorem `hadvantageLit_renewForge_eq_one` assumes such a forgery `f` for all keys and puts no condition on H_h(x). The paper's current sentence "Our reductions need it" is the right framing. N3 (the default output) is a second, minor dependence.

**Safe wording, paper 2.**
- l.372, replacing the last sentence: "Lean confirms that without the check the bound below fails for these reductions (\lean{Renewal.Hashed.exists_literal_verifier_counterexample}, \lean{not_hadvantageLit_le}). The instance has one service, whose scheme is perfectly complete but forgeable by anyone, two hashes, one of them constant, and conservative policies. There this adversary wins the game with the literal verifier with probability~$1$ and the game with the check with probability~$0$, while $\B'_0$, $\C_0$ and $\C_1$ all have advantage~$0$: $\B'_0$ finds no fresh forgery and outputs a default pair that does not verify, and $\C_0$ stops before the second preimage is stamped. The instance shows that our reductions need the check, not that a verifier without it is insecure: in it, a forger that simply outputs a valid signature has advantage~$1$, and the attack shows its forged token at $t_1<\pol(i)\le b_i$, while service~$i$ is still trusted. In general the attack wins the literal game with probability~$1$ whenever such a forgery exists (\lean{hadvantageLit_renewForge_eq_one}), and it loses the game with the check once $\hpol(h)\le t_0$ (\lean{hadvantage_renewForge_eq_zero})." Optionally add N5's sentence.
- l.418: "\emph{Renewal chains.} Any bound for a hashed verifier without the check of each token's time against its hash policy; Lean shows only that the bound of Theorem~\ref{thm:hash-renew} fails for its reductions without it (Section~\ref{sec:renewal})."
- l.419 list of statements added after the reports: add `Renewal/LiteralPST`, `Rfc10073/AppendixD`, `MerkleBatch.queryCount_*` and the `prop:dual` composition, "reviewed in `research/reviews/gaps-referee.md`".

## For all four: axioms, listing, docstrings

- **`#print axioms`** (scratch, all 40 new names): every one depends on a subset of {propext, Classical.choice, Quot.sound}, or on none (the `decide`/`rfl` byte theorems). No `sorryAx`. `grep` finds no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `unsafe`, `opaque` or `extern` in the four files.
- **Listing.** `scripts/PrintAxioms.lean` has 496 lines with 496 distinct names (no duplicates). Each of the 9 theorems of `AppendixD.lean`, the 22 of `LiteralPST.lean`, and the 7 + 2 new theorems of `DualAnchorP1.lean` and `MerkleBatch.lean` appears exactly once (`/tmp/ref13/names.py`). 9 + 22 + 7 + 2 = 40 = 496 − 456.
- **Build.** Each of the four source files elaborates with `leancheck` (exit 0, no output). The oleans are newer than the sources, and `LeanRecords.lean` imports both new modules. The working tree does not modify any of these files.
- **Docstrings.** Accurate, apart from S6, N2 and N4. The `HashModel.lean` and `Encoding.lean` updates are correct. The docstrings of `canonicalCtx` and of the second-sentence section state the γ hypothesis honestly.

## What I ran

| Check | Command | Result |
|---|---|---|
| Commit contents | `git show --stat 12d8087`, `git show --stat be1556d`, `git show be1556d -- <files>` | Lean in `be1556d` (N1) |
| RFC extraction (independent) | `python3 -I /tmp/ref13/extract.py` | 130 / 138 bytes; SHA-512 matches; assembly matches |
| Lean literals vs RFC | `python3 -I /tmp/ref13/cmp.py` | all 6 literals equal |
| Listing | `python3 -I /tmp/ref13/names.py` | 496 distinct; 40 new names once each |
| Source elaboration | `leancheck lean-records LeanRecords/Rfc10073/AppendixD.lean`, `…/MerkleBatch.lean`, `…/DualAnchorP1.lean`, `…/Renewal/LiteralPST.lean` | exit 0, no output |
| Scratch checks and axioms | `leancheck lean-records drafts/scratch_ref13_gaps.lean` | exit 0, no errors or warnings; the (a) re-checks with my literals and the sensitivity checks, (b) `prop_dual_lcH1` on `canonicalCtx`, (c) `sigReduction`'s `main` = `reductionMain` by `rfl`, (d) `triv_adv_one`; 41 `#print axioms`, all standard |
| leancheck error sanity | a one-line false `example` | reported (exit 1); file deleted |
| Paper text | `paper/main.tex` l.236–351, 433, 479; `paper2/main.tex` l.140–175, 195–231, 330–420 | stale sentences S1–S5 |
