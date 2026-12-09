# Referee report: `lean-records/LeanRecords/Composite.lean` (paper 1, Section "Security of the hybrid construction")

Referee: ref5, independent and adversarial, 9 December 2026. I did not write this file. No library file, paper file, script or README was edited. I ran no git commands. The only files I created are this report and the scratch file `lean-records/drafts/scratch_ref5.lean`.

**Under review.** `Composite.lean` (1,876 lines) claims paper 1's Theorem `thm:composite`, Proposition `prop:suf` (a)–(c), Proposition `prop:strip` and the injectivity of `Fmt` (`paper/main.tex`, lines 237–298). The author's notes are the `prop:suf`, `prop:strip` and `thm:composite` items of `research/paper1-corrections.md`.

**Short verdict.** The Lean development is sound and non-vacuous, and it formalises what the paper states, with the corrections already logged by the author. There are **no blockers**. Five should-fix items remain:

- (b) and (c) assume that ML-DSA is perfectly complete, which no finite `ProbComp` model of FIPS 204 signing satisfies (S1).
- The `lcP1` instance describes a key-sharing configuration that the prototype cannot have (S2).
- The library has no proof that the (b) hypotheses are satisfiable, which the project rules require. I supply one, with three more sanity checks (S3).
- Two paper-side scoping points (S4, S5).

Severity scale (same as `lean-records-referee.md`):

- **blocker**: a claim built on the file would be false or materially misleading.
- **should-fix**: a referee at a crypto or formal-methods venue would object.
- **nit**: polish.
- **info**: a scope note with nothing to fix.

---

## 0. What I reproduced

- `leancheck lean-records LeanRecords/Composite.lean`: exit 0 with no errors or warnings, elaborated from source (1 min 24 s). The olean, dated 02:32, is newer than the source, dated 02:26.
- Forbidden tokens: `grep` for `sorry|admit|native_decide|axiom |implemented_by|unsafe|opaque|set_option|extern|instance` finds nothing in code. The only hits are the words "instances" in a docstring and a section header.
- `leancheck lean-records scripts/PrintAxioms.lean`: exit 0. All 134 `#print axioms` lines are `[propext, Classical.choice, Quot.sound]` (108), `[propext, Quot.sound]` (22) or `[propext]` (4). The script lists every Composite theorem, from `Fmt_inj` to `stripOracles_inr_lcC0`.
- `drafts/scratch_ref5.lean` imports `LeanRecords.Composite`. It prints the axioms of the 21 headline theorems and proves the sanity lemmas below. It checks with **0 errors**, and every `Ref5` lemma depends only on the standard axioms, with no `sorryAx`.
  1. `toy₁_det`: `SignsDeterministically` is satisfiable.
  2. `toy_b_nonvacuous`: the hypotheses of `recoveryProb_le_strongUnforgeableAdvantage` (`hreSign`, `good`, `h₂`) are jointly satisfiable with `recoveryProb = 1`, so the (b) adversary has SUF-CMA advantage 1.
  3. `toy_strip_winnable`: the stripping game can be won with probability 1 when the component accepts everything.
  4. `strip_needs_hdisj`: **`hdisj` is load-bearing.** If hybrid and target encodings coincide, the strip-and-present adversary wins with probability 1, while `stripReduction` has EUF-CMA advantage 0 and `stripCollisionFinder` has CR advantage 0 (injective `H = id`). So the conclusion of `stripAdvantage_le` is false without `hdisj`.
  5. `suf_needs_hdet`: **`SignsDeterministically` is load-bearing in (a).** Take two randomised components (signing returns `$ᵗ Bool`), an injective encoding and `H = id`. Then `mixAndMatchAdversary` has SUF-CMA advantage > 0, while `strongReduction₁`, `strongReduction₂` and `collisionFinder` all have advantage 0. So the (a) inequality fails without `hdet`.
- Byte layout against the prototype. `domainPrefix` is the 24 ASCII bytes of `LatticeCore-Composite-v1`. It is followed by `0x00`, `len8(s) ‖ s`, a big-endian `len16(γ) ‖ γ`, and `δ`. This is byte-identical to `pq-core/compositesig/compositesig.go:261–270` (`message`; `wire.Builder.U16` is big-endian). `ctxH1` is `LatticeCore/LC-H1`, which matches `pqContext`. `lcH1` is `LC-H1` and `lcC0` is `LC-C0`.

## 1. The nine checks of the brief

| # | Check | Verdict | Evidence |
|---|---|---|---|
| 1 | Construction is LC-H1 | Yes | `composite` (l. 170): keygen runs both key generators independently. `M' = prepare enc H q = enc γ (H m)`, so H is applied to `m` only. `σ₁ ← sig₁.sign pk₁ sk₁ M'`, `σ₂ ← sig₂.sign pk₂ sk₂ (M', ctx)`, and `verify` returns `v₁ && v₂` on `M'` and `(M', ctx)`. `lcH1Scheme` fixes `enc = Fmt lcH1` and `ctx = ctxH1`. |
| 2a | EUF-CMA freshness on `(γ, m)` | Yes | VCVio's `unforgeableExperiment` at message type `Γ × M`: `!log.wasQueried (γ, m) && verified`. |
| 2b | SUF-CMA freshness on (message, signature) | Yes | VCVio's `strongUnforgeableExperiment`: `!signingLogContains log (γ, m) (σ₁, σ₂)`. |
| 2c | ML-DSA context-aware EUF-CMA | Yes | `sig₂ : SignatureAlg ProbComp (E × C) …`, so its games are over `(M', ctx)` pairs and allow any context. `B₂` always queries `ctx`, and it outputs `((M'*, ctx), σ₂*)`. |
| 2d | Strip game | Yes | `stripExperiment` (l. 1189). One key pair of the shared component is used by both oracles: `stripOracles` uses `hybSign pk sk …` for LC-H1 (the real `composite.sign`, per `stripAdvantageEd`) and `sig.sign pk sk (tgt q)` for LC-C0. The adversary gets `(pk₁, pk₂)`. It wins iff `sig.verify pk (tgt q') σ` and `!log.wasQueried (Sum.inr q')`, that is, `q'` is fresh for the LC-C0 oracle only. LC-H1 queries on `q'` are allowed. `stripOracles_inr_lcC0` confirms that the target oracle and verifier are `lcC0Scheme`'s. |
| 3 | CR term is a concrete finder | Yes | `crAdvantage H C` is VCVio's `𝒟[crExperiment H C] {true}`, where `crExperiment` outputs `decide (x ≠ x' ∧ H x = H x')`. It is not a supremum. `C = collisionFinder`: run KG₁ and KG₂, run `A` honestly, and return `collisionPair` (the first logged query with `γᵢ = γ*`, `mᵢ ≠ m*` and `H mᵢ = H m*`). `crAdvantage_collisionFinder_eq` shows this is exactly Pr[Coll] in the shared run. The CR advantage is unkeyed, read in Rogaway's sense, as in the paper. |
| 4 | B₁, B₂ black-box, perfect, own keys, Q queries | Yes | `main₁` and `main₂` use `A.main` only through `simulateQ handler`, and each samples the other component's keys itself (`sig₂.keygen` and `sig₁.keygen`). `runWithSigningOracle_main₁/₂` are **equalities** of computations with the composite run, so the simulation is perfect. `queryCount_main₁/₂`: on every run, B_i's signing log has the same length as A's. `B₂`'s experiment differs only in the order of key generation, which is handled by `evalDist_bind_bind_swap`. |
| 5 | Stand-in hypotheses | Mostly | `SignsDeterministically` is the right notion for (a): every two outputs of `sign` under a key pair in keygen's support are equal, and the proof uses exactly that. It is satisfiable (sanity 1) and necessary (sanity 5). (b): `hreSign` is the RFC 8032 fact (re-sign with another nonce under the recovered scalar) and does not contain the conclusion. The conclusion still needs the game bookkeeping and `h₂`. It is satisfiable (sanity 2). (c): `hd₁`, `hd₂` ("two independent signatures differ with probability ≥ 1 − εᵢ") are the natural meaning of "probabilistic". **But** `h₂`/`h₁ : PerfectlyComplete` cannot hold for a faithful finite model of ML-DSA (S1). |
| 6 | Vacuity and correctness | Not vacuous | The library has `perfectlyComplete_composite`, `_single`, `_lcH1Scheme` and `_lcC0Scheme`. It also has `unforgeableAdvantage_trivialForger` (the game can be won with probability 1), `…_replayAdversary` (freshness bites, EUF and SUF) and `stripAdvantage_stripReplayAdversary`. I added sanity checks 2–5. `henc` and `hfmt` are discharged by `Fmt_inj` in the byte-level instances. |
| 7 | `min{·,·}` | Yes | `unforgeableAdvantage_le`: `Adv(A) ≤ min (Adv₁(B₁)) (Adv₂(B₂)) + crAdvantage H (C)`. The same `C` appears in both branches, as in the paper. It is proved from the two one-sided bounds with `min_add_add_right`. |
| 8 | Overclaims in docstrings | Minor | The header states classical adversaries only, the quantum remark and running times not mechanised, and standard-model `ProbComp` components. The theorem docstrings say "(classical)". Two docstrings overreach slightly (S2, N1). |
| 9 | `#print axioms` | Clean | See §0. |

## 2. Clause table

| Paper clause | Lean | Relation |
|---|---|---|
| `Fmt` is injective | `Fmt_inj` (typed: `|s| < 256`, `|γ| ≤ 1024`, `|δ| = 64`), `fmtBytes_inj` | Stronger: needs neither `|γ| ≤ 1024` (only `< 2^16`) nor fixed-length `δ` (it is the last field). |
| Def. LC-H1 | `composite`, `lcH1Scheme` | Equivalent. Byte-exact with the prototype. |
| `thm:composite`, displayed bound | `unforgeableAdvantage_le` (any `enc` injective in `(γ, δ)`), `lcH1_unforgeableAdvantage_le` (`Fmt LC-H1`, any `ctx`) | Equivalent, for classical adversaries and `ProbComp` components. Holds for all `A`, not only those with Q queries. |
| `thm:composite`, "B_i makes Q signing queries" | `queryCount_main₁`, `queryCount_main₂` | Equivalent (per-run equality of log lengths). |
| `thm:composite`, running times | — | Not mechanised. The header and the corrections file say so. By inspection the stated times are right: one KG, Q signatures, O(Q) hash evaluations; C also does O(Q) comparisons. |
| Proof: "simulation is perfect, so Pr[Coll] = Adv^cr_H(C)" | `crAdvantage_collisionFinder_eq`, `runWithSigningOracle_main₁/₂` | Equivalent. |
| Remark: standard model, quantum adversaries with classical queries | — | Standard model: yes (no RO anywhere). Quantum: not mechanised. |
| `prop:suf` (a) | `strongUnforgeableAdvantage_le` with `hdet : SignsDeterministically sig₁` | Stronger: SUF-CMA of the components is not a hypothesis, since it only makes the bound useful. `hdet` is necessary (sanity 5). |
| `prop:suf` (b) | `recoveryProb_le_strongUnforgeableAdvantage` (SUF adv ≥ key-recovery prob.), `unforgeableAdvantage_recoveryAdversary` (its EUF adv = 0), `length_log_recoveryAdversary` (one query) | Quantitative version. It adds hypotheses for Ed25519 re-signing (`hreSign`) and ML-DSA correctness (`h₂`). "Recover sk₁" becomes `recover`/`good` (the scalar suffices). Already in the corrections file. See S1 on `h₂`. |
| `prop:suf` (c) | `mixAndMatch_le_strongUnforgeableAdvantage` (≥ (1−ε₁)(1−ε₂)), `…'` (≥ 1 − ε₁ − ε₂), `length_log_mixAndMatchAdversary` (two queries) | Quantitative version. It adds hypotheses `hd₁`, `hd₂` and perfect completeness of both components. Already in the corrections file. See S1. |
| `prop:strip`, Ed25519 | `stripAdvantageEd_le` (needs `sC0 ≠ sH1`, `fmt` injective), `lcC0_stripAdvantage_le` | Equivalent. B forwards LC-C0 queries as `Fmt(LC-C0, …)` and LC-H1 queries as `Fmt(LC-H1, …)` with self-made ML-DSA signatures; C searches LC-C0 queries only. |
| `prop:strip`, "the same holds for ML-DSA, using its context string" | `stripAdvantageML_le` (needs `sP ≠ sH1 ∨ ctxP ≠ ctx`), `mlDSA_stripAdvantage_le`, `lcP1_stripAdvantage_le` | Corrected statement. The paper clause needs the condition, which the corrections file has. The CR term is for the target suite's pre-hash `Ht`. |

## 3. Findings

| ID | Severity | Location | Finding | Fix |
|---|---|---|---|---|
| S1 | should-fix | `recoveryProb_le_strongUnforgeableAdvantage` (h₂), `mixAndMatch_le_strongUnforgeableAdvantage(')` (h₁, h₂); corrections items for (b), (c) | (b) and (c) assume `sig₂.PerfectlyComplete`, where `sig₂` stands for ML-DSA. A finite `ProbComp` cannot run FIPS 204's unbounded rejection loop. VCVio's own ML-DSA model caps it at `maxAttempts` and returns `none` on abort (`VCVio/LatticeCrypto/MLDSA/Signature.lean:95–110`), so it has a small but nonzero completeness error δ₂. As stated, the hypothesis is false for the faithful model of the component it stands for; the theorems then apply only to an idealised ML-DSA. The gap is negligible, but a referee would ask. | Restate with VCVio's `SignatureAlg.Complete … δ`. (b): `recoveryProb − δ₂ ≤ Adv^suf` (union bound: Pr[good ∧ v₂] ≥ Pr[good] − Pr[¬v₂]). (c): `(1−ε₁)(1−ε₂) − δ₁ − δ₂ ≤ Adv^suf`. Alternatively, keep the current statements and add "for perfectly correct components (ML-DSA idealised as perfectly correct)" to the docstrings and the paper's (b) and (c) wording. |
| S2 | should-fix | `lcP1` docstring ("the ML-DSA-only suite of the prototype"), `lcP1_stripAdvantage_le`, file header ("byte-level instances … `lcP1_stripAdvantage_le`") | The instance has a suite labelled LC-P1 share the **ML-DSA-65** key of LC-H1. In the prototype LC-P1 is ML-DSA-87 with a SHA-512 pre-hash, so it cannot share that key, as the author's own correction for `prop:strip` notes. The theorem is true, but a reader would take it to cover the deployed LC-P1. | Say "a hypothetical ML-DSA-65-only suite labelled LC-P1 (the prototype's LC-P1 uses ML-DSA-87 and cannot share LC-H1's key)", or drop `lcP1_stripAdvantage_le` and keep the general `mlDSA_stripAdvantage_le`. |
| S3 | should-fix | Library: (b) hypotheses; strip game; `hdisj`; `hdet` | The project rules (`agent-rules.md`, "Beware vacuity") ask that every assumption structure be shown satisfiable. The `recover`/`good`/`reSign`/`hreSign` model of (b) has no satisfiability witness in the library: `good = False` would make (b) trivially `0 ≤ …`. Nothing in the library shows that the strip game can be won, or that `hdisj` and `hdet` are needed. | Move `toy_b_nonvacuous`, `toy_strip_winnable`, `strip_needs_hdisj` and `suf_needs_hdet` from `drafts/scratch_ref5.lean` into the library (for example a `Composite` sanity section). They check cleanly on the current olean and use only the standard axioms. |
| S4 | should-fix (paper) | `paper/main.tex` l. 425, "Machine-checked results" (to be rewritten) | When this file is added to that paragraph, it needs a scope. Proposed wording: "Theorem `thm:composite` (the displayed bound and the query count Q), Proposition `prop:suf` (a) (with Ed25519 signing deterministic), quantitative versions of (b) and (c) under the stated correctness and re-signing hypotheses, Proposition `prop:strip` (with the ML-DSA-only suite differing from LC-H1 in its identifier or context string), and the injectivity of `Fmt` are machine-checked in Lean 4 on VCVio. Adversaries are classical and the components are standard-model schemes. The running times and the quantum-adversary remark are not mechanised." Do not say the ML-DSA term is instantiated by VCVio's machine-checked ML-DSA bound: that bound lives in a random-oracle runtime and is not a `SignatureAlg ProbComp` advantage, as in `lean-records-referee.md`. | Use the wording above, or an equivalent. |
| S5 | should-fix (paper) | `prop:suf` (a), l. 266 | "If Σ₁ signs deterministically **and both components are SUF-CMA**, then for every 𝒜 … Adv ≤ …". The inequality does not need SUF-CMA of the components (Lean proves it without). As written, the hypothesis reads as needed for the bound. | "If Σ₁ signs deterministically, then for every 𝒜 the adversaries … satisfy …. In particular Σ_C is SUF-CMA if both components are." |
| N1 | nit | `recoveryProb_le_strongUnforgeableAdvantage` docstring | "Shor's algorithm in the paper; any algorithm here": `recover` is a classical `ProbComp`, so a quantum key-recovery algorithm enters only through a classical surrogate with the same success predicate, with no running-time claim. | Add "(any classical probabilistic algorithm; no running time is modelled)". |
| N2 | nit | `paper/main.tex` l. 245 | "Every variable-length field carries a length prefix and δ has fixed length, so Fmt is injective." The fixed length of δ is not what makes it work: δ is the last field (`fmtBytes_inj` needs no length condition on δ). Also, `len₁₆` is big-endian in the prototype and in Lean, but the paper does not say so. | "…carries a length prefix and δ is the last field, so Fmt is injective; lengths are big-endian." |
| N3 | nit | `lean-records/README.md` (status line, Files table) | The README predates `Composite.lean`. It says "34 entries listed in `scripts/PrintAxioms.lean`" (there are now 134 `#print axioms` lines) and does not list `Composite.lean` or its scope (classical; ProbComp components; S1). | Add a Composite row and refresh the counts when the README is next updated. |
| I1 | info | Components are `SignatureAlg ProbComp` | The theorems bound advantages against the concrete components, with no random oracle. That matches the paper ("standard model; components' own proofs may use the (Q)ROM"). Composing with a ROM or QROM bound for ML-DSA or Ed25519 is a separate, unmechanised step. | None beyond S4. |
| I2 | info | `sig₂` games over `(M', ctx)` | This is the natural pure-ML-DSA-with-context EUF-CMA. Its relation to FIPS 204's internal-message security (`M'' = 0x00 ‖ len(ctx) ‖ ctx ‖ M'`, injective) is not formalised. That is fine as long as the key is never also used for HashML-DSA (domain byte `0x01`). | None. |

## 4. Points checked and found correct (adversarial notes)

- **`Coll` is exactly the paper's event.** `collides H q qs` holds iff `collisionPair` returns a distinct pair with equal hashes. That happens iff some logged `qᵢ` has `γᵢ = γ*`, `mᵢ ≠ m*` and `H mᵢ = H m*`: `collides_of_mem` gives one direction, and the fallback `(m*, m*)` is never a collision. Without `Coll`, `eq_of_prepare_eq` (injectivity) shows that a fresh `(γ*, m*)` has a fresh `M'*`.
- **SUF (a) core.** `strong_fresh_of_not_collides` assumes `⟨M'*, σ₁*⟩` is in B₁'s log and `⟨(M'*, ctx), σ₂*⟩` is in B₂'s log. Both entries then come from queries equal to `(γ*, m*)` (by ¬Coll and injectivity). Determinism (`hdet` under `mem_support_compositeRun`) equates their σ₁, so the composite pair was returned, which contradicts freshness. That is the paper's case split, done as a union bound.
- **Strip simulation.** `hdecomp` (hybrid signer = `before`; shared-key signature on `hyb q`; `after`) is proved by `simp [composite]` for both instances. The Ed25519 reduction forwards LC-H1 queries as `Fmt(LC-H1, γ, Hh m)` and signs with ML-DSA itself. The ML-DSA reduction signs with Ed25519 itself and forwards `(Fmt(LC-H1, …), ctx₂)`. The collision finder searches only target-suite queries (`targetQueries`), which is right because hybrid encodings are disjoint (`hdisj`, sanity 4).
- **Same `C` in both branches of the min.** The paper's `C` does not depend on which branch is used, and neither does the Lean one.
- **No hidden strengthening of the adversary model that helps the proof.** Adversaries get uniform coins and the signing oracle(s), with unbounded queries. `H` is a plain function the adversary can evaluate. Nothing is programmed.

## 5. Verdict

**Accept with minor revisions.** `Composite.lean` correctly and non-vacuously mechanises `thm:composite` (with the `min` and the query count), `prop:suf` (a) (and both of its hypotheses `hdet` and injectivity are needed), quantitative versions of `prop:suf` (b) and (c), `prop:strip` for both components (the ML-DSA clause in its corrected form), and the injectivity of `Fmt`, against classical adversaries and standard-model components. All of it uses only the three standard axioms. No blockers. Should-fix:

1. S1: completeness with error δ for ML-DSA in (b) and (c), or an explicit idealisation note.
2. S2: scope the `lcP1` instance as hypothetical.
3. S3: move the satisfiability and necessity lemmas into the library.
4. S4 and S5: paper wording for the machine-checked paragraph and `prop:suf` (a).

## Appendix: reproduction

```
leancheck lean-records LeanRecords/Composite.lean
leancheck lean-records drafts/scratch_ref5.lean
leancheck lean-records scripts/PrintAxioms.lean
```

`drafts/scratch_ref5.lean` contains these items:

- Toy components: `toy₁`, `toy₂`, `toyS`, `toyR₁`, `toyR₂`.
- Sanity lemmas: `toy₁_det`, `toy₂_complete`, `toy_recoveryProb`, `toy_b_nonvacuous`, `toy_strip_winnable`, `strip_same_suite_wins`, `strip_same_suite_B`, `cr_id_zero`, `strip_same_suite_cr`, `strip_needs_hdisj`, `evalDist_true_pos`, `mm_pos`, `mm_B₁`, `mm_B₂`, `mm_cr`, `suf_needs_hdet`.
- `#print axioms` on the 21 headline Composite theorems and on the `Ref5` lemmas.
