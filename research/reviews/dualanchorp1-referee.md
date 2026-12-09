# Referee report: `lean-records/LeanRecords/DualAnchorP1.lean` (paper 1, Proposition `prop:dual`)

Referee: ref2, an independent adversarial check, 9 December 2026. I did not write this file. I edited no library file and ran no git command that changes state. My only scratch file is `lean-records/drafts/scratch_ref2.lean`.

**What was claimed.** `DualAnchorP1.lean` claims to machine-check paper 1's Proposition `prop:dual` (`paper/main.tex:337–346`), following the paper's LC-D1 construction. That construction is a padded Merkle tree of depth d. Leaf i hashes (i, m_i), and the padding is distinct. The signed message is M_ρ = enc(LC-D1, bid, ρ), signed by both a primary scheme and an anchor scheme. The claimed bound is min{Adv_euf(primary, B_P), Adv_euf(anchor, B_A)} + Adv_cr(H_tree, C).

**Short verdict.** The Lean statement is sound and non-vacuous, and it faithfully formalises the **displayed inequality** of `prop:dual`. The game is the paper's game or a stronger one, the three reductions are genuine and explicit, and the CR term is the success probability of one concrete collision finder. I found **no blocker in the Lean**. Before anyone writes "prop:dual is machine-checked", three paper corrections and one scope qualifier are needed (should-fix F1–F4 below). Every one of them is a change of wording, not a new proof.

Severity scale: **blocker**: a claim that rests on this file would be false. **should-fix**: a referee would object, so fix before the claim is made. **nit**: polish.

---

## 0. What I reproduced

| Check | Command | Result |
|---|---|---|
| Source elaborates from scratch | `leancheck lean-records LeanRecords/DualAnchorP1.lean` | exit 0, no errors, no warnings |
| Forbidden constructs | `grep -nE "sorry\|admit\|native_decide\|^axiom\|implemented_by\|unsafe\|opaque\|set_option\|instance" LeanRecords/DualAnchorP1.lean` | none |
| Sanity checks and axioms | `leancheck lean-records drafts/scratch_ref2.lean` | exit 0. All examples below compile. |

Scratch sanity checks, all against `Params.canonical d (fun _ => 0) ()`, i.e. a **constant** (maximally insecure) tree hash:

- **S1. Both anchors are checked.** Take a no-query forger with a well-formed fresh record. Its advantage is 1 against `both acceptAll acceptAll`. It is 0 against `both acceptAll rejectAll` and 0 against `both rejectAll acceptAll`.
- **S2. Record-level freshness bites.** The forger queries `(bid 0, [5, 6])` at d = 1 and then presents record 5 at index 1 under bid 0. Against accept-all anchors, `advantage = 1` and `advantageRecord = 1`, but `advantageMessage = 0`. So a signed message re-presented at another index counts as a forgery, as the paper requires.
- **S3. Identifier-aware freshness is strictly more permissive.** The forger queries `(bid 0, [5])` and then presents record 5 at index 0 under bid 1. Here `advantage = 1` and `advantageRecord = 0`. The main game therefore counts strictly more outputs as wins than the paper's literal game, so the theorem for it is stronger.
- **S4. The collision finder is not trivially winning.** Against a no-query forger, `crAdvantage treeHash (collisionFinder …) = 0`, even for a constant hash. Its default output `(enc (pad 0), enc (pad 0))` is not a collision.
- **S5. The hypotheses of `perfectlyComplete_dual` are satisfiable.** `(acceptAll ()).PerfectlyComplete ProbCompRuntime.probComp` holds.
- **S6. `#print axioms`.** `prop_dual`, `prop_dual_injective`, `prop_dual_record`, `advantage_le`, `advantage_le_primary`, `advantage_le_anchor`, `perfectlyComplete_dual`, `perfectlyComplete_scheme`, `advantage_noQueryAdversary`, `collides_of_mem`, `advantageRecord_le_advantage` and `advantageMessage_le_advantageRecord` depend on `[propext, Classical.choice, Quot.sound]`. `recompute_padding_confusion` and `extractCollision_sameRole` depend on `[propext, Quot.sound]`, `reuse_identifier` on `[propext, Quot.sound]` and `canonical_hypotheses` on `[propext]`. All of these are standard axioms. Every theorem is also listed in `scripts/PrintAxioms.lean:42–70`.

---

## 1. The seven checks of the brief

**(1) Does the construction match the paper?** Mostly yes. Every deviation is either stricter or a clarification of something the paper leaves implicit.

- Leaf i is `leaf (i, m_i)`. Padding leaf i is `H_tree(enc(pad i))`. Interior nodes are `node l r`. All are encoded by `encTree` and hashed by an unkeyed `treeHash : X → D` (lines 117, 120–123).
- Both schemes sign the same `M_ρ = encRoot (label, bid, ρ)` (126, 239). `both` checks both signatures (`DualAnchor.both.verify` returns `v₁ && v₂`; S1 confirms this).
- The verifier recomputes the root from `leaf (r.index, m)`, takes the left/right choice at each level from the bits of the index, and checks `path.length = d ∧ index < 2^d` (215–221, 244–246).
- Deviations, each discussed in the findings below:
  - The paper's "unused leaves hold distinct padding values" is resolved as *hashed padding inputs on a domain disjoint from message leaves* (F1).
  - The verifier's parse check (F2).
  - The record carries `bid`, which the paper omits although M_ρ needs it (F2).
  - Identifiers are adversary-chosen (F5).
  - Indexing is 0-based where the paper's is 1-based (F9).

**(2) Is the game the paper's game?**

- What the adversary gets:
  - the public keys `(pk_P, pk_A)` and uniform coins;
  - an adaptive batch oracle on `(bid, B)` with `|B| ≤ 2^d`, which returns every per-record signature `(bid, i, path_i, (σ_P, σ_A))`.
- Win condition: an accepted `(m*, r*)` such that no batch signed under `r*.bid` holds `m*` at `r*.index` (282–309). The paper's literal condition, that no batch under any identifier holds it, is `advantageRecord` (313). The Lean proves that it is weaker (335–342), and `prop_dual_record` transfers the bound to it.
- Is the game winnable? Yes: S1, S2 and S3, and `advantage_noQueryAdversary`. Can it be won vacuously? No: S2, S3 and S4.
- The only thing the paper's adversary might get that the Lean adversary does not is the root signature of an *empty* batch (nit F8).

**(3) Is the CR notion meaningful for an unkeyed hash?** Yes.

- `crAdvantage P.treeHash C` is VCVio's `𝒟[crExperiment f C] {true}`: the success probability of the one `ProbComp (X × X)` program `C = collisionFinder sigP sigA P A` (`CollisionResistance.lean`, `crExperiment`/`crAdvantage`). It is not a supremum over adversaries.
- `C` is concrete (`crCandidate` and `crReduction`, 451–467). It runs `(both sigP sigA).keygen` itself, runs A against the honest batch oracle, takes the first logged batch with the same `bid` and the recomputed root, and outputs the encodings of `MerkleTree.extractCollision`.
- The same `C` appears in both halves of the minimum.
- This is exactly the explicit-collision-finder notion of paper 1, `main.tex:84`, after Rogaway.

**(4) Are B_P and B_A genuine black-box reductions?** Yes.

- `primaryReduction = DualAnchor.leftReduction sigP sigA (sigReduction P _ A)` (644–647). Its type, `sigP.UnforgeableAdversary`, gives it `pk_P` only. Its oracle interface is `unifSpec + (Y →ₒ SP)`.
- `leftMain` samples `sigA.keygen` itself. `leftHandler` answers each root-signing query with one query to its own oracle plus one local `sigA.sign` under its own key. `routing` makes exactly one oracle query per batch query, on `M_ρ` of that batch.
- The output is `(M_ρ*, σ_P*)`. A is used only through `simulateQ`.
- `anchorReduction` is the same with the roles swapped. `C` is a `ProbComp` with no oracle.
- None of them can reach a secret key of the scheme under attack: the types do not allow it.

**(5) Hypotheses.**

- The hypotheses on the encodings: `hR : Function.Injective P.encRoot` is the paper's "M_ρ an injective encoding". `hT : RoleInjective P.encTree` is weaker than the paper's domain separation (`roleInjective_of_injective`).
- There is no hypothesis on A or on the schemes, and nothing smuggles in the conclusion.
- `canonical_hypotheses` (779) shows that hR and hT are satisfiable for every depth, hash and label. The witness is trivial, using `encTree = encRoot = id` (nit F11).
- `perfectlyComplete_dual` assumes VCVio's `PerfectlyComplete` for both schemes, which S5 shows is satisfiable. Its conclusion is not vacuous: `ProbComp` supports are nonempty, and the conclusion pins the length, `bid` and index of every record.
- One hypothesis is stronger than necessary: `RoleInjective` quantifies over all indices in ℕ (F6).

**(6) Overclaims in docstrings and names.** See F3, F4, F10 and F14. The module's own "Scope" section is honest. What overclaims is the docstring of `prop_dual`, which carries no scope qualifier. The README is stale and still says the opposite (F4).

**(7) Axioms.** Only the standard axioms are used; see S6 above.

---

## 2. Findings

| ID | Severity | Location | Finding | Fix or safer wording |
|---|---|---|---|---|
| F1 | should-fix (paper) | `main.tex:337` ("unused leaves hold distinct padding values"); Lean 17, 37–44, 753 | The paper's construction does not say that padding leaves are **hash outputs of padding inputs on a domain disjoint from message leaves**. The Lean uses `H_tree(enc(pad i))`, and so does the prototype: `pad_i = H(0x02 ‖ … ‖ u64 i)` (`pq-core/batchsig/batchsig.go:21`). If the padding values are raw constants or random strings instead, opening a record at a padding position is a (second-)preimage event, not a collision, and the stated CR-only bound does not follow. The correction in `paper1-corrections.md` fixes the *proof* sentence but leaves the *construction* sentence ambiguous. | Construction: "unused leaf j holds H_tree(pad ‖ j), where message-leaf, padding and interior inputs are domain-separated". The correction already listed for the proof sentence then matches. "Distinct" is not needed (F6). |
| F2 | should-fix (paper and docstring) | `main.tex:337` ("A record is accepted with its index, its authentication path and the two root signatures iff the recomputed root verifies under both"); Lean `wellFormed` 215, `verify` 244, `RecordSig.bid` 192, docstring of `prop_dual_injective` 716 | The Lean verifier is stricter than the paper's text in two ways. (a) It also requires `path.length = d` and `index < 2^d`. (b) The record carries `bid`; the paper's text omits it, although M_ρ cannot be rebuilt without it. Under `RoleInjective` the length check is load-bearing: without leaf/node separation, a short path is the classic second-preimage attack. Under full injectivity it is not needed by a pen-and-paper cross-role argument, which is not checked. With indexed leaves, the range check `index < 2^d` is not needed for security by the same kind of argument: a high index gives a different leaf input, hence still a collision. It is harmless, and it was load-bearing only in the earlier unindexed variant. So `prop_dual_injective`'s "with the paper's hypotheses verbatim" is true of the hypotheses, but the verifier is not the one the paper's text describes. | Apply the listed correction "the verifier rejects paths of length ≠ d (and indices ≥ 2^d); a record carries its batch identifier". Until it is applied, the docstring should say "for the verifier with the parse check (`wellFormed`)". Optionally drop "indices ≥ 2^d" from the paper as not needed. |
| F3 | should-fix (scope wording) | module doc 8–85; docstrings of `prop_dual` 698, `advantage_le_primary` 672, `advantage_le_anchor` 685; any future "Machine-checked results" sentence (`main.tex:425`) | `prop_dual` formalises only the **displayed inequality** of `prop:dual`, and only for: (i) **classical** adversaries; (ii) **stateless** `ProbComp` root schemes, so the SLH-DSA anchor branch is covered but not **LMS**, which the paper names as an anchor (`main.tex:337`, `:348`) and which is the CNSA pairing of Table `tab:dual`; (iii) an **abstract** primary scheme, with the second sentence of `prop:dual` ("by Theorem `thm:composite` the first term is at most …") not composed in. The module's Scope section says (i)–(iii), but the docstring of `prop_dual` names "Paper 1, Proposition `prop:dual`" with no qualifier. | Safe wording: "The bound of Proposition `prop:dual` (its displayed inequality) is machine-checked in Lean 4 on VCVio, for classical adversaries and stateless root schemes (so for an SLH-DSA anchor, not LMS), with explicit reductions B_P, B_A and an explicit collision finder C. The composition with Theorem `thm:composite` is not machine-checked." Add the qualifier to the docstring of `prop_dual`. |
| F4 | should-fix (docs) | `lean-records/README.md` (status line, "Files", "Not paper 1's `prop:dual` construction", "Differences from paper 1"); `HANDOFF.md:121` | The README still says that the Lean work "does not mechanise `prop:dual` and must not be cited as doing so", has no row for `DualAnchorP1.lean`, counts "34 entries" (`PrintAxioms.lean` now has 62 `#print axioms` lines), and says "There is no `drafts/` folder" (there is one). The README and the new file therefore contradict each other. `HANDOFF.md:121` still lists `prop:dual` as "To do". | Add a `DualAnchorP1` section: files, theorem table, modelling choices (unkeyed Rogaway CR, `RoleInjective`, adversary-chosen identifiers, identifier-aware record freshness), with F3's scope. Keep the "Differences" table, but for `MerkleBatch`/`DualAnchor` only. Update the counts. |
| F5 | nit | module doc 45–49 | The claim that "a signer that assigns identifiers itself … is the special case of an adversary that picks those identifiers" is argued, not mechanised. It holds when the signer's identifier policy is computable by the adversary (a counter, or public randomness). It fails if identifiers come from secret signer state. | Add "(for any identifier policy the adversary can compute; not mechanised)". |
| F6 | nit | `RoleInjective` 151 | It is stronger than the proof uses. The extractor only ever compares (a) two `node` inputs, or (b) `leafInput B i` with `leaf (i, m)` at the **same** index `i < 2^d`. So `pad i` versus `pad j` is never compared, and the paper's "distinct" padding is not needed; and injectivity is only needed for indices below 2^d. As stated, `RoleInjective` is unsatisfiable for a fixed-width index encoding such as the prototype's `u64 i` (indices ≥ 2^64 wrap). | Either weaken the hypothesis to same-index leaf-level pairs and node pairs with index < 2^d, or state that the index encoding must be injective on ℕ (variable-length). Drop "distinct" from the paper. |
| F7 | nit | `Params.label` 108 | The label is inert in the model. The game has only the LC-D1 verifier and no other oracle under the same keys, so the label's purposes (cross-suite separation; anti-stripping, where the prototype's `rootMsg` includes suite and `anchorAlg`) are not covered. | Do not cite `prop_dual` for anchor-stripping or cross-suite claims (those belong with `prop:strip`). |
| F8 | nit (carried over from the earlier review, nit 17) | `signBatch` 237, `records` 211 | For an empty batch the root signature is produced and logged but never returned. The game is therefore slightly weaker than one with published batch headers. The proof would not change if it were returned. The prototype rejects empty batches. | Return the root signature, or require non-empty batches, or note it. |
| F9 | nit | `indexed` 120 | Lean leaves are 0-based (`(i, m_i)` for i < n). The paper's are 1-based (`m_1, …, m_n`, "leaf i hashes (i, m_i)"). | One-line remark, or make the paper 0-based like the prototype. |
| F10 | nit | docstring of `advantage_noQueryAdversary` 795–798 | "the bound of `prop_dual` is not vacuously small" is imprecise. What is shown is that the left-hand side is not identically 0. Non-vacuity is shown for one accept-all scheme, not for `both`. S1 covers `both`, and shows that both anchors are checked. | Reword to "the advantage is not identically zero", and optionally add S1 (`both acceptAll rejectAll` gives 0). |
| F11 | nit | `canonical_hypotheses` 779 | The witness uses `X = TreeInput` and `encTree = id`, not byte strings. This is harmless, since the hash is arbitrary, but it does not exhibit a byte-level domain-separated encoding. | Optional: a witness with `X = List UInt8` and a self-delimiting index. |
| F12 | nit (carried over from the earlier review, finding 8) | Scope 82–84 | Query counts and running times of B_P, B_A and C are stated "by inspection" only. This matters for an LMS budget (if it is ever expressible) and for query-bounded SLH-DSA bounds. | As before: prove the query-count transfer, or keep the "by inspection" sentence in the paper. |
| F13 | nit (deployment) | `pq-core/batchsig/batchsig.go:1–28, 290–300` | The prototype uses a variable depth `d = ⌈log₂ n⌉`, signs `n` in `rootMsg`, and checks `index < n`. The paper and the Lean use a fixed `d`. The Lean theorem does not directly cover the prototype's variable-depth design. Binding `n` in M_ρ should make it go through, but that is not mechanised. | Do not say that the prototype's LC-D1 is machine-checked. Say the fixed-depth construction of the paper is. |
| F14 | nit | docstring of `advantage_le_primary` 672–673 | It writes `Adv_euf(LC-H1, 𝓑_P)`, but `sigP` is any stateless scheme. | Write `Adv_euf(sigP, 𝓑_P)` ("LC-H1 in the paper"). |

No blockers.

---

## 3. Clause-by-clause

| Paper clause (`main.tex`) | Lean | Verdict |
|---|---|---|
| Batch m_1…m_n, n ≤ 2^d (337) | `Query = Bid × Batch M (2^d)` (201) | Equivalent. 0-based (F9); n = 0 allowed (F8). |
| Padded tree of fixed depth d (337) | `Params.depth`, `MerkleTree.root … depth (indexed B)` (102, 123) | Equivalent. |
| Domain-separated leaf and interior hashes (337) | `encTree : TreeInput (ℕ × M) D → X`; hypothesis `RoleInjective` (151), or full injectivity in `prop_dual_injective` | Weaker hypothesis than the paper's, so the result is stronger. Leaf/interior separation is shown unused (`extractCollision_sameRole`), given the length check (F2). |
| Leaf i hashes (i, m_i) (337) | `leaf (i, m_i)` via `indexed` (120); verifier uses `leaf (r.index, m)` (221) | Equivalent. |
| Unused leaves hold distinct padding values (337) | Leaf j = `treeHash (encTree (pad j))` | Interpretation: hashed padding inputs on a separate domain. The bound needs this reading (F1). "Distinct" is unused (F6). |
| M_ρ = injective encoding of (LC-D1, bid, ρ) (337) | `encRoot : L × Bid × D → Y`, `hR : Injective encRoot` (110, 126) | Equivalent. The label is inert in the game (F7). |
| Root signed by LC-H1 on M_ρ and by Σ_A on M_ρ (337) | `DualAnchor.both sigP sigA`, signing the same `M_ρ` (239) | Equivalent for stateless schemes. LMS cannot be expressed. The primary is abstract (F3). |
| Accepted with index, path and two signatures iff the recomputed root verifies under both (337) | `verify` = `wellFormed && both.verify (M_ρ(bid, recompute))` (244); record also carries `bid` | Stricter verifier (parse check). `bid` is made explicit (F2). |
| A obtains dual-anchored signatures on batches of its choice (340) | Adaptive `BatchSpec` oracle, adversary-chosen `bid`, every per-record signature returned (204, 249–258, 267–269) | At least as strong. Identifiers are adversary-chosen and may be reused (F5). Empty-batch signature withheld (F8). |
| Outputs (i*, m*) in no signed batch, with path, ρ* and two signatures, all accepted (340) | `experiment` with `recordSignedIn` (identifier-aware); `advantageRecord` with `recordSignedInAnyBid` (literal) | Main game stronger (S3). Literal game covered by `prop_dual_record`. ρ* is recomputed rather than output: equivalent. |
| B_P, B_A, C built from A (340) | `primaryReduction`, `anchorReduction`, `collisionFinder` (644–659) | Explicit and black-box. Each generates the other keys itself (check 4). |
| Pr[A wins] ≤ min{Adv_euf(LC-H1, B_P), Adv_euf(Σ_A, B_A)} + Adv_cr(H_tree, C) (341) | `prop_dual` (703); halves `advantage_le_primary`/`_anchor` | Equivalent, for classical adversaries, stateless schemes and an abstract primary (F3). |
| "by Theorem `thm:composite` the first term is at most …" (342) | none | Not formalised (F3). |
| Proof: injectivity gives the same ρ*; first agreement level gives a collision; "domain separation ensures that leaf and interior inputs never coincide" (344) | `collides_of_mem` (579), `extractCollision_isCollision_of_ne`, `extractCollision_sameRole` | The proof goes through. The leaf/interior sentence is not what is used; the paper correction is already listed. |
| Adv_cr is the explicit-finder notion (84) | VCVio `crAdvantage treeHash C` | Equivalent (check 3). |
| (not in paper) correctness of LC-D1 | `perfectlyComplete_dual` (665) | New and non-vacuous (S5). |

---

## 4. Verdict

**What is proved.** For every classical adversary A against LC-D1 as specified in `DualAnchorP1`, with an injective `encRoot` and a role-injective (in particular, any domain-separated) `encTree`:

`Adv(A) ≤ min{Adv_euf(sigP, B_P(A)), Adv_euf(sigA, B_A(A))} + Adv_cr(H_tree, C(A))`.

- A wins in an identifier-aware, record-level game that is strictly stronger than the paper's literal game.
- B_P, B_A and C are explicit, black-box and lossless.
- The construction is the paper's, up to the stated interpretations.
- The proof uses only the standard axioms.

**Can it be cited as "prop:dual is machine-checked"?** Yes, once:

1. the paper's construction says that padding leaves are hashes of padding inputs on their own domain (F1);
2. the verifier's parse check and the record's batch identifier are stated in the paper (F2);
3. the claim is scoped to the displayed inequality, classical adversaries and stateless anchors (SLH-DSA, not LMS), with `thm:composite` not composed in (F3);
4. the README is brought up to date (F4).

The nits are optional.
