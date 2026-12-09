# Referee report: `lean-records/LeanRecords/Rfc10073/{Encoding,Unforgeability,NonSeparability}.lean` (paper 2, result 2)

Referee: ref7, independent and adversarial, 9 December 2026. I did not write these files. No library file, paper file, script or README was edited, and I ran no git commands. The only files I created are this report and the scratch file `lean-records/drafts/scratch_ref7.lean`.

**Under review.** Three files (274 + 184 + 950 lines) claim paper 2's result 2 for RFC 10073 `id-MLDSA65-Ed25519-SHA512`:

- the exact message representative M′ and its injectivity;
- EUF-CMA if either component is EUF-CMA, plus a SHA-512 collision term;
- weak non-separability (wNS) for both components;
- strong non-separability (sNS) failing for Ed25519 against plain RFC 8032 verifiers;
- sNS for ML-DSA "iff" the stand-alone verifier refuses the Label as context.

The spec is `research/specs/result2-composite-spec.md`. The files reuse `LeanRecords/Composite.lean`, which `composite-referee.md` already refereed.

**Short verdict.** The development is sound and non-vacuous, and every theorem uses only the standard axioms. The bytes match the RFC. The wNS and plain-verifier sNS games are Janneck's (Fig. 8) with classical adversaries. **No blockers.**

There are five should-fix items:

- The "iff" for ML-DSA is true only within the class of context-policy verifiers, and the Lean lemma is relative to one reduction (S1).
- The policy and guarded "sNS" notions are wNS under another name (S2).
- The component-order lemmas show only that sampling order does not matter (S3). I supply a pair-swap lemma that closes the gap.
- The only byte-level vector in Lean is self-generated (S4).
- The ML-DSA perfect-completeness caveat from paper 1 carries over (S5).

Severity scale (as in `composite-referee.md`):

- **blocker**: a claim built on the files would be false or materially misleading.
- **should-fix**: a referee at a crypto or formal-methods venue would object.
- **nit**: polish.
- **info**: a scope note with nothing to fix.

---

## 0. What I reproduced

- **Build state.** The oleans in `.lake/build/lib/lean/LeanRecords/Rfc10073/` (dated 03:05–03:06) are newer than the sources (02:41–02:56). All three modules are imported by the root `LeanRecords.lean`.
- **Forbidden tokens.** `grep` for `sorry|admit|native_decide|axiom|implemented_by|unsafe|opaque|extern|instance` finds nothing in code. The only `set_option` is `maxRecDepth 20000`, used for four `decide` proofs, which is harmless.
- **Axiom script coverage.** Every `theorem` in the three files is listed in `scripts/PrintAxioms.lean`: the `comm` of declared versus listed names is empty.
- **Scratch file.** `leancheck lean-records drafts/scratch_ref7.lean` exits 0 with no errors or warnings. It prints axioms for 43 headline library theorems and 9 new ref7 lemmas. Every line is `[propext, Classical.choice, Quot.sound]` or a subset, or "does not depend on any axioms". `sorryAx` never appears.
- **Byte constants, independent check.** I extracted the hex literals from `Encoding.lean` with Python (`hashlib`, standard library) and compared them with the ASCII:
  - `rfcPrefix` is exactly `b"CompositeAlgorithmSignatures2025"`: 32 bytes, hex `436F…3235`, equal to the spec's §1.2 hex.
  - `rfcLabel` is exactly `b"COMPSIG-MLDSA65-Ed25519-SHA512"`: 30 bytes, equal to the spec's hex.
  - `sha512Example` equals `hashlib.sha512(bytes(range(10)))`.
  - `mPrimeExample` equals `P ‖ L ‖ 00 ‖ SHA-512(00..09)` (127 bytes).
  - I checked the hex character by character against the ASCII table: C=43 o=6F m=6D p=70 … 2=32 0=30 2=32 5=35, and C=43 O=4F M=4D P=50 S=53 I=49 G=47 -=2D … S=53 H=48 A=41 5=35 1=31 2=32. Inside Lean, `rfcPrefix_eq_ascii` and `rfcLabel_eq_ascii` prove the same by `decide`, together with an "all characters < 128" check.
- **Spec against the RFC.** I re-opened RFC 10073 (rfc-editor.org stored copy, retrieved 2026-12-08 05:05 UTC). Everything below is consistent with the Lean files.
  - **Constants.** The §2.2 Prefix hex is `436F…3235`. In §6, the Label for `id-MLDSA65-Ed25519-SHA512` is `COMPSIG-MLDSA65-Ed25519-SHA512`, with OID 1.3.6.1.5.5.7.6.48, PH SHA-512 and component Ed25519.
  - **Message representative.** §2.1 gives M′ := Prefix ‖ Label ‖ len(ctx) ‖ ctx ‖ PH(M), and §2.2 makes len(ctx) "a single unsigned byte".
  - **Sign calls.** §3.2 calls `ML-DSA.Sign(mldsaSK, M', mldsa_ctx=Label)` and `Trad.Sign(tradSK, M')`, with any EdDSA ctx unused.
  - **Appendix D, example 1 (ECDSA-P256 Label).** PH(M) is `0f89ee1f…4c342f903533` in full, and the final line of M′ ends in PH(M).
  - **Appendix D, example 2.** The bytes after Prefix ‖ Label are `08 0813061205162623 0f89ee1f…`, which my Python M′ reproduces.
  - The fetch tool would not give me the two full M′ dumps, so this check of Appendix D is partial. See S4.

## 1. The eight checks of the brief

| # | Check | Verdict | Evidence |
|---|---|---|---|
| 1 | Bytes and structure | **Exact** | Prefix and Label: §0. `mPrimeWith label ctx h = rfcPrefix ++ label ++ len8 ctx.1 ++ ctx.1 ++ h.1`, with `len8 s = [UInt8.ofNat s.length]` and `|ctx| ≤ 255` by the `Ctx` subtype. That is the RFC's field order, a one-byte length, the digest last, and nothing else length-prefixed. `scheme = Composite.composite ed mldsa mPrime sha512 labelCtx`. `scheme_sign` and `scheme_verify` (by `rfl`) show that Ed25519 signs `mPrime ctx (sha512 M)` with no context, and ML-DSA signs `(mPrime ctx (sha512 M), labelCtx)`. So the ML-DSA context is the Label and Ed25519 signs M′. `mPrime_injective` is proved for every label; the fixed 64-byte digest makes `|M′|` determine `|ctx|`. |
| 2 | wNS/sNS games against Janneck Fig. 8 and RFC 9955 | **Standard** for wNS and plain-verifier sNS. **Relabelled wNS** for the "guarded" and "policy" sNS variants (S2). | `wnsExperiment`: the challenger runs `C.keygen`. The adversary gets the combined pk, uniform coins and the combined signing oracle, with no component oracle. It outputs `(x*, σ*)` and gets 0 if `R x*`, else the result of `ver (ext pk) x* σ*`. That is Janneck's τ-wNS_{C,R} (and BHMS17 Fig. 5 with X = Z = classical, y = c), with no extra freshness condition. `snsAdvantage` sets R ≡ false, which is Janneck's τ-sNS_C. `ext` is `Prod.fst`/`Prod.snd` (C.ExtPK), and the component verifier is the very `ed.verify`/`mldsa.verify` used inside the composite. RFC 9955 §1.3.4 SNS ("fails verification of the component scheme") is the plain-verifier sNS. Recognizers: `Rprefix` (the §9.4 test), `Rprefix ∘ fst` and `ctx = Label` for ML-DSA. The theorems hold for any R that flags all of the composite's component messages. |
| 3 | The "iff" for ML-DSA | **Genuine only with qualifiers** (S1) | `forall_snsAdvantage_mldsa_le_iff` says "∀A, sNS_Γ(A) ≤ Adv_EUF(nsReductionML A)" ⇔ Γ(Label) = false, for perfectly complete ML-DSA. As the author says, this is relative to one named reduction. The scheme-level content is in D1 (`snsAdvantage_mldsa_le_of_refuses`, a tight reduction) and D2 (`snsAdvantage_stripML_eq_one`, an absolute one-query attack of advantage 1, or ≥ 1 − δ). Together they give a genuine iff, **if** ML-DSA is EUF-CMA over (message, ctx) pairs, ML-DSA is (δ-)complete, and the stand-alone verifier is plain ML-DSA restricted to an accepted-context set Γ. The last qualifier is essential: `Ref7.sns_guardedAllCtx_le` exhibits a verifier that **accepts the Label** (`Ref7.guardedAllCtx_label`) yet satisfies the sNS bound for every adversary and defeats `stripML` (`Ref7.sns_guardedAllCtx_stripML`). That verifier is plain ML-DSA with a §9.4-style Prefix guard on the message. |
| 4 | Vacuity | **Not vacuous** | The games can be won: `wnsAdvantage_const`, `wnsAdvantage_ed25519_const`, `snsAdvantage_mldsa_fipsDefault_const`, `unforgeableAdvantage_trivial`. Over-flagging is shown to kill the game (`wnsAdvantage_true`), and `Rprefix` is non-trivial (`Rprefix_nil`, `Rprefix_cons_of_ne`). Freshness bites (`unforgeableAdvantage_replay`). The attacks are not component forgeries in disguise: their reductions have advantage 0 (`unforgeableAdvantage_nsReductionEd_stripEd`, `…ML_stripML`), and they lose wNS and the guarded and refusing games. The completeness hypotheses are satisfiable (`perfectlyComplete_acceptAll`, `stripAttacks_nonvacuous`), and H7 is satisfiable (`fipsDefaultCtx_labelCtx`). The attack is not an artefact of the model: it wins only because an honest Ed25519 signature on M′ verifies, which is the real attack. |
| 5 | Reordering lemma | **Correct, not sufficient alone** (S3) | `evalDist_scheme_keygen/sign/verify` correctly show that sampling ML-DSA before Ed25519 gives the same distributions (`evalDist_bind_bind_swap`, `Bool.and_comm`). But the tuples stay `(Ed, ML)`. Nothing relates the games for `(ML, Ed)` pairs, and the header's "which is all the security games see" is informal. `Ref7.unforgeableAdvantage_swapAdv` closes this for EUF-CMA: for any pair scheme `S`, every adversary against `swapScheme S` (keys and signatures swapped) maps to one against `S` with **equal** advantage. Theorem A for ML-DSA-first pairs then follows (`Ref7.rfcOrder_unforgeableAdvantage_le`), and `Ref7.evalDist_rfcOrder_sign` shows that the swapped scheme signs in the RFC's order and returns `(σML, σEd)`. The NS games are analogous (swap `ext`), but I did not mechanise them. The wire format (`serializeSig`) is disconnected from the abstract scheme (info I4). |
| 6 | SHA-512 CR term | **Concrete finder** | `crAdvantage sha512 (sha512CollisionFinder …)` is VCVio's `𝒟[crExperiment] {true}`, with `crExperiment` returning `decide (x ≠ x' ∧ f x = f x')`. It is not a supremum. The finder is `Composite.collisionFinder`: run both KGs and A honestly, then return the first logged `(ctx_i, M_i)` with `ctx_i = ctx*`, `M_i ≠ M*` and `SHA-512(M_i) = SHA-512(M*)`. Restricting to the same ctx is correct, because `mPrime_injective` forces equal contexts. The CR notion is unkeyed, so it must be read in Rogaway's sense (info I5). |
| 7 | Overclaims | **Minor** | The headers say "classical" and "abstract components", and the attack docstrings name H5/H6. Docstrings that go further: the NonSeparability header's unqualified "holds iff" (S1); "Janneck's literal sNS is accepts = fun _ => true" (S2); "all the security games see" (S3); `mPrime_example` called an "independently computed vector" (N1). "Mechanised RFC 10073" is acceptable only with "byte-exact M′; abstract ML-DSA-65, Ed25519 and SHA-512; classical adversaries". |
| 8 | `#print axioms` | **Clean** | See §0: 43 library theorems, all within {propext, Classical.choice, Quot.sound}. `mPrime_example`, `scheme_sign` and `scheme_verify` use no axioms at all. |

## 2. Clause table

| Paper 2 result 2 clause (spec §4) | Lean | Relation |
|---|---|---|
| Prefix, Label constants (§1.2) | `rfcPrefix`, `rfcLabel`, `rfcPrefix_eq_ascii`, `rfcLabel_eq_ascii`, `length_rfcPrefix/Label` | Equivalent (byte-exact; ASCII proved in-kernel) |
| M′ = Prefix ‖ Label ‖ len₈(ctx) ‖ ctx ‖ SHA-512(M); \|M′\| = 127 + \|ctx\| | `mPrime`, `mPrimeWith`, `length_mPrime`, `isPrefixOf_mPrime` | Equivalent (SHA-512 abstract, H3) |
| M′ injective | `mPrime_injective`, `mPrimeWith_inj`, `mPrimeBytes_inj` | Stronger: holds for every label, and the raw form needs no bound on \|ctx\| |
| Appendix D regression | `mPrime_example` (Ed25519 Label, self-computed), `length_appendixD` (P256 lengths only) | **Weaker** than spec §4.2 (no RFC bytes compared) (S4) |
| Sign/Verify (§3.2/§3.3) | `scheme_sign`, `scheme_verify` (`rfl`); `evalDist_scheme_*` (RFC order) | Equivalent up to pair order (S3; closed for EUF by `Ref7.unforgeableAdvantage_swapAdv`) |
| Wire format (§4) | `deserialize_serialize`, `serialize_of_deserialize`, `length_serializeSig/Pk` | Equivalent as stand-alone lemmas; not tied to the scheme (I4) |
| Theorem A, via Ed25519 / via ML-DSA / min | `unforgeableAdvantage_le_ed25519`, `_le_mldsa`, `unforgeableAdvantage_le` | Equivalent (classical; ML-DSA EUF over (M, ctx) pairs; concrete CR finder) |
| Correctness | `perfectlyComplete_scheme` | Equivalent (needs perfect completeness of both, S5) |
| B1 Ed25519 wNS (R = Prefix) | `wnsAdvantage_ed25519_le` (generic `wnsAdvantage_le₁`) | Equivalent; no CR, no injectivity, as the spec says |
| B1′ (image recognizer) | `Ref7.wnsAdvantage_ed25519_image_le` (scratch) | Not in library (N2) |
| B2 ML-DSA wNS (R = Prefix / R = Label ctx) | `wnsAdvantage_mldsa_le`, `wnsAdvantage_mldsa_le_label` | Equivalent |
| C Ed25519 sNS fails (plain verifier) | `snsAdvantage_stripEd_eq_one` (= 1), `one_sub_le_snsAdvantage_stripEd` (≥ 1−δ), `snsAdvantage_stripEd` (exact value) | Equivalent; absolute attack (cite this, not `not_forall_…`, N3) |
| C′ Ed25519 sNS vs §9.4-guarded verifier | `snsAdvantage_ed25519_guarded_le` | Equivalent, but definitionally B1 (`snsAdvantage_guardVerify`) (S2) |
| D1 ML-DSA sNS_Γ holds if Label ∉ Γ | `snsAdvantage_mldsa_le_of_refuses`, `snsAdvantage_mldsa_fipsDefault_le` | Equivalent, but definitionally wNS with R = (ctx ∉ Γ) (S2) |
| D2 ML-DSA sNS_Γ fails if Label ∈ Γ | `snsAdvantage_stripML_eq_one`, `one_sub_le_snsAdvantage_stripML` | Equivalent (absolute attack) |
| D "iff" | `forall_snsAdvantage_mldsa_le_iff` | Weaker: relative to the named reduction, and only over context-policy verifiers (S1) |
| Janneck's literal sNS for ML-DSA fails | `snsAdvantage_mldsa_plain_stripML` | Equivalent under the "all contexts" reading; see S2 for the other reading |
| H1–H9 (§4.8) | Section headers; H5/H6/H7 as explicit hypotheses | Matches the ledger |

## 3. Findings

| ID | Severity | Location | Finding | Fix |
|---|---|---|---|---|
| S1 | should-fix | `NonSeparability.lean` header ("holds iff the stand-alone verifier refuses the Label"), `forall_snsAdvantage_mldsa_le_iff`; spec §4.7 and §4.9 "holds exactly when…"; `paper2-plan.md` l. 35; `HANDOFF.md` l. 170 | **The "iff" has two qualifiers that the wording drops.** (a) The Lean iff is about one reduction: its left side is "this reduction's inequality holds for all A". (b) It ranges only over verifiers of the form `policyVerify Γ mldsa.verify`. Outside that class it is false: `Ref7.sns_guardedAllCtx_le` gives a verifier that accepts the Label as context (on messages not starting with the Prefix) and still meets the sNS bound for every A. Can the paper say "holds iff"? Yes, as a scheme-level statement built from D1 (tight reduction) and D2 (absolute advantage-1 attack), under three conditions: ML-DSA EUF-CMA over (message, context) pairs, (δ-)completeness, and "verifiers that differ from FIPS 204 ML-DSA.Verify only in the set of contexts they accept". | Cite D1 + D2, not the iff lemma, and state the three qualifiers (wording in §5). Optionally fix the docstring. Optionally move `Ref7.sns_guardedAllCtx_le` into the library as the counterexample. |
| S2 | should-fix (paper) | `snsAdvantage_guardVerify`, `snsAdvantage_policyVerify`; C′ and D1 | **"sNS against a guarded or policy verifier" is wNS under another name.** Both are definitionally equal to wNS with R = Prefix and with R = (ctx ∉ Γ), and the file says so. They are not RFC 9955 §1.3.4 SNS ("fails verification of the component scheme") unless one *defines* the stand-alone component as the guarded or context-restricted scheme. The claim that Janneck's literal sNS is the all-contexts case is one of two readings. Janneck's `Sig` has no context, and mapping ML-DSA to a context-free scheme with FIPS 204's default ctx = "" makes the literal sNS **hold** (it is D1 with Γ = {""}). | In the paper: (i) call C′ and D1 "sNS relative to a verifier policy (equivalently, wNS with recognizer …)". (ii) Give both readings of the literal game. (iii) Note that RFC 10073 §9.2.3 itself says "limited form of SNS". |
| S3 | should-fix | `Unforgeability.lean` header ("which is all the security games see"), `evalDist_scheme_*` | **The reordering lemmas prove only that sampling order is irrelevant.** Keys and signatures remain `(Ed, ML)` pairs, the reverse of RFC 10073 §§3–4, and no lemma relates the games under the pair swap. The gap is a trivial isomorphism, but it is not mechanised. | Move `Ref7.swapScheme`, `swapAdv`, `run_simulateQ_swapHandler`, `runWithSigningOracle_swapAdv`, `wasQueried_map_swapEntry`, `unforgeableAdvantage_swapAdv`, `evalDist_rfcOrder_sign` and `rfcOrder_unforgeableAdvantage_le` (about 90 lines, checked clean) into the library. Add the NS analogue, or say "up to the order of components in pairs". |
| S4 | should-fix | `Encoding.lean` `mPrime_example`, `length_appendixD` | **No RFC-printed bytes are checked in Lean.** The 127-byte Ed25519 vector was computed by the spec author from the same formula, so it tests transcription, not the reading of the RFC. Appendix D's two M′ values (ECDSA-P256 Label) are checked for length only. My partial re-read of Appendix D agrees on every fragment I could obtain (§0), so there is no evidence of an error. But "byte-exact" should rest on an RFC vector checked in Lean. | Transcribe both Appendix D M′ hex dumps (130 and 138 bytes) by hand from the RFC. Prove `mPrimeWith labelP256 emptyCtx sha512Example = […]` and the ctx version by `decide`, as spec §4.2 planned. |
| S5 | should-fix (inherited) | `perfectlyComplete_scheme`, `snsAdvantage_stripML_eq_one`, `forall_snsAdvantage_mldsa_le_iff`, `snsAdvantage_mldsa_plain_stripML` | As `composite-referee.md` S1 says, `mldsa.PerfectlyComplete` is false for any finite `ProbComp` model of FIPS 204 with a capped rejection loop. D2 has a δ-version; the iff lemma and the "literal sNS fails" lemma do not. | In the paper, cite `one_sub_le_snsAdvantage_stripML` (≥ 1 − δ). Optionally add a δ-version of `snsAdvantage_mldsa_plain_stripML`. Say "for ML-DSA idealised as perfectly correct" wherever perfect completeness is used. |
| N1 | nit | `mPrime_example` docstring ("independently computed vector") | The vector is independent code (Python) but the same reading of the RFC. | "a vector computed with Python from the same formula". |
| N2 | nit | Spec §4.5 B1′ | The image-of-M′ recognizer, which flags the fewest messages and so gives the strongest wNS, is missing. It is a one-line instance (`Ref7.wnsAdvantage_ed25519_image_le`). | Add it if the paper wants "the tightest recognizer". |
| N3 | nit | `not_forall_snsAdvantage_ed25519_le` | Says only that one named reduction fails, which is weaker than the attack. | The paper should cite `snsAdvantage_stripEd_eq_one` / `one_sub_le_snsAdvantage_stripEd`. |
| I1 | info | ML-DSA EUF over (M, ctx) pairs | This is implied by EUF-CMA of ML-DSA_internal, because FIPS 204's `0x00 ‖ len₈(ctx) ‖ ctx ‖ M` is injective. That bridge (spec §4.7, "optional") is not mechanised. | State the assumption as "EUF-CMA of pure ML-DSA-65 over (message, context) pairs". |
| I2 | info | H8 | No component signing oracle, so no key reuse. This matches Janneck and BHMS17 and RFC 10073 §9.3. Devevey et al.'s Hybrid EU-CMA game (key-reuse oracles) is still unread (spec R1). | Say "without key reuse". |
| I3 | info | Scope | Classical adversaries, standard-model `ProbComp` components and no ROM composition. RFC 10073 §9.2.1's quantum statements are not mechanised. | Do not claim anything quantum. |
| I4 | info | Wire format | `serialize`/`deserialize` are generic round-trips. Component signature and key encodings are abstract, so there is no wire-level Verify. | "Exact bytes" applies to M′, the Label context and the field order, not to signature parsing. |
| I5 | info | CR of SHA-512 | Unkeyed: some collision finder exists mathematically. The bound is meaningful because the finder is built explicitly from A (Rogaway's human-ignorance reading). | Say so once in the paper. |

## 4. Points checked and found correct (adversarial notes)

- **wNS reduction (`wnsAdvantage_le₁/₂`).**
  - The reductions use the refereed `Composite.handler₁/₂`. `runWithSigningOracle_nsMain₁/₂` are equalities of computations: the simulation is perfect.
  - Every log entry of the reduction has the form `prepare enc H q` or `(prepare enc H q, Label)`, so `hR` flags it. An unflagged output is therefore fresh, and the wNS experiment and the EUF experiment agree pointwise on unflagged runs.
  - The ML-DSA side swaps key-generation order with `evalDist_bind_bind_swap`. No hash or injectivity hypothesis is used, which is correct.
- **Strip attacks.**
  - `snsAdvantage_stripAdversary₁/₂` compute the exact success probability. ML-DSA's keygen and signing drop out (`evalDist_bind_const`), so the value is Ed25519's completeness on M′ for the empty ctx and message.
  - The attack makes one classical query and needs no key or collision.
- **The guard is the §9.4 guard.** `guardVerify Rprefix ed.verify` rejects every message that starts with the 32-byte Prefix. That is the raw-message test of §9.4, not a full parse of M′.
- **FIPS default policy.** `fipsDefaultCtx c = c.1.isEmpty`, which refuses the Label (`rfl`). This is the policy behind RFC 10073 §9.2.3's "limited SNS".
- **Contexts longer than 255 bytes.** They are excluded by typing, which matches the RFC's error branch. `len8_wraps` correctly documents why the subtype matters for the length byte.

## 5. Safe claim wording for paper 2

> We mechanise in Lean 4 (VCVio), for classical adversaries, the composite signature `MLDSA65-Ed25519-SHA512` of RFC 10073 with abstract ML-DSA-65, Ed25519 and SHA-512 components. The message representative M′ = Prefix ‖ Label ‖ len₈(ctx) ‖ ctx ‖ SHA-512(M) is byte-exact and injective, and ML-DSA is called with the Label as context. (i) The composite is EUF-CMA if either component is: the advantage is at most that of an explicit component forger plus that of an explicit SHA-512 collision finder. (ii) It is weakly non-separable for both components in Janneck's game, with tight reductions and no assumption on SHA-512. (iii) A one-query stripping attack breaks strong non-separability of the Ed25519 component against plain RFC 8032 verifiers, while verifiers with the RFC's §9.4 Prefix guard are protected (this is weak non-separability with the Prefix recognizer). (iv) Consider stand-alone ML-DSA verifiers that accept a set Γ of contexts, and assume ML-DSA is EUF-CMA over (message, context) pairs and perfectly (or δ-) complete. Then strong non-separability of the ML-DSA component holds if and only if the Label ∉ Γ (for example FIPS 204's default Γ = {""}). If the Label ∈ Γ, a one-query attack wins with probability 1 (at least 1 − δ).

Must not say:

- "mechanised RFC 10073" without "abstract components, classical adversaries";
- "strongly non-separable" without naming the component and the verifier class;
- "iff" without the context-policy qualifier;
- anything quantum;
- "checked against the RFC test vectors" (S4);
- "first model of non-separability" (BHMS17, Janneck).

## 6. Verdict

**Accept with minor revisions. No blockers.** The byte constants and the structure of M′ match RFC 10073 exactly. Theorem A, the wNS theorems (B1, B2) and the plain-verifier attacks (C, D2) are faithful to Janneck's games and RFC 10073 §9, use only standard axioms, and are not vacuous.

Should-fix:

1. S1: qualify the ML-DSA "iff" (context-policy verifiers; ML-DSA EUF-CMA; completeness), and cite D1 + D2 rather than the reduction-relative iff lemma.
2. S2: present C′ and D1 as policy-relative sNS, equivalently wNS, and give both readings of the literal game.
3. S3: adopt the pair-swap lemma from `drafts/scratch_ref7.lean`, or word "up to the order of components".
4. S4: check Appendix D's printed M′ bytes in Lean.
5. S5: use the δ-completeness versions.

## Appendix: reproduction

```
leancheck lean-records drafts/scratch_ref7.lean
```

`drafts/scratch_ref7.lean` (exit 0, no warnings, no `sorryAx`) contains:

- `Ref7.guardedAllCtx`, `guardedAllCtx_label`, `sns_guardedAllCtx_le` and `sns_guardedAllCtx_stripML`: the S1 counterexample.
- `Ref7.wnsAdvantage_ed25519_image_le`: B1′.
- `Ref7.swapScheme`, `swapHandler`, `swapAdv`, `swapEntry`, `run_simulateQ_swapHandler`, `runWithSigningOracle_swapAdv`, `wasQueried_map_swapEntry`, `unforgeableAdvantage_swapAdv`, `evalDist_rfcOrder_sign` and `rfcOrder_unforgeableAdvantage_le`: S3.
- `#print axioms` on the 43 headline library theorems and the ref7 lemmas.

The byte checks used Python's `hashlib`, run in `/tmp`. The RFC was read through the fetch service's stored copy of https://www.rfc-editor.org/rfc/rfc10073.html (retrieved 2026-12-08 05:05 UTC).
