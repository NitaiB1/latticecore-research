# Referee report: `lean-records` (Merkle batch signatures and dual anchoring)

Referee: independent check, 9 December 2026. I did not write this development. No project files were edited and no git commands were run. Scratch files: `/tmp/referee/Sanity1.lean` … `Sanity5.lean`, run with `lake env lean` from `lean-records/`. Their content is in the appendix.

**Headline claim under review.** "We give the first machine-checked proof that a padded Merkle batch signature is EUF-CMA secure, with an explicit reduction to EUF-CMA of the root signature scheme plus collision resistance of the hash, and that a dual-anchored batch (root signed by two schemes) is unforgeable if either root scheme is."

**Short verdict.** The Lean development is sound and non-vacuous, and it proves what its README says. The headline, as worded, is **not** justified. Two phrases are wrong or materially misleading: the dual-anchor clause omits collision resistance, and the model has only classical adversaries, while this project motivates dual anchoring by quantum adversaries. Four more phrases need scoping: "EUF-CMA", "root signature scheme", "collision resistance of the hash" and "first". A safer wording is at the end.

Severity scale:

- **blocker**: the headline, or a paper sentence built on it, would be false or materially misleading unless changed.
- **should-fix**: a referee at a crypto or formal-methods venue would object; fix before submission.
- **nit**: polish.

---

## 0. What I reproduced

- `lake build --wfail`: "Build completed successfully (6591 jobs)", exit 0. I also elaborated each of the six source files from scratch with `lake env lean LeanRecords/<File>.lean`, not from the build cache. There were no errors or warnings.
- `python3 scripts/check_axioms.py`: "OK, 27 theorems use only ['Classical.choice', 'Quot.sound', 'propext']". The 27 entries are 22 LeanRecords theorems, 1 instance and 4 VCVio theorems.
- The sources contain no `set_option`, `unsafe`, `implemented_by`, `extern`, `opaque`, `skipKernelTC` or `axiom`. The one `instance` is `instLawfulMonadLiftWriterTList` (LoggedRun.lean:30). It is Prop-valued, so it cannot change the meaning of any definition.
- VCVio checkout: `3bfc878317f0c86d485914776f66ea20d9904870`, matching the pin.
- Scratch sanity theorems, all of which compile (appendix):
  1. **Non-vacuity.** With a root scheme whose `verify` always accepts, a forger that makes no query and outputs a fresh message has batch advantage exactly 1 against `MerkleBatch.scheme`.
  2. **Freshness bites.** Against the same broken root scheme, querying `[7]` and replaying the record for 7 has advantage exactly 0. Reusing that record for the fresh message 8 has advantage exactly 1.
  3. **Batch completeness, support form.** If every root signature from a keygen key pair verifies, then every honest per-message signature of `MerkleBatch.scheme` verifies. The proof takes about 15 lines from `verify_records`.
  4. **Both anchors are checked.** For `DualAnchor.scheme`, a fresh forger gets advantage 0 when one anchor always accepts and the other always rejects (either order), and advantage 1 when both always accept.
  5. **The range check is load-bearing.** `recompute h m 2 [a] = recompute h m 0 [a]` and `recompute h m 5 [a, b] = recompute h m 1 [a, b]`. Without `i < 2 ^ d` in `wellFormed`, the index field would be malleable, because `SkeletonLeafIndex.ofNat` ignores the high bits.

## 1. Checks requested in the brief: summary of what holds

| Check | Verdict | Evidence |
|---|---|---|
| Adaptive batch-signing oracle, up to 2^d messages | Yes | `Adversary.main : PK → OracleComp (unifSpec + (Batch M N →ₒ List S)) (M × S)`. The adversary can query adaptively, without limit. Each query is any list of length ≤ N, and for the Merkle scheme N = 2^d. |
| Batches larger than 2^d | Impossible by type | `Batch M N := {B : List M // B.length ≤ N}`. The scheme has a fixed capacity. |
| Empty batches | Allowed | The root of an all-padding tree is signed, but no per-message signature is returned, so the adversary never sees that root signature (nit 17). |
| Duplicates within a batch | Allowed | `records` gives each position its own path, and `signedIn` tests membership. |
| Win condition | "valid (m, σ) for m in no submitted batch" | `experiment`: `!signedIn log msg && v`. This matches BEUF-CMA of BSR (ePrint 2023/492, Fig. 3: "(μ★, ·) ∉ Q ∧ Verify = 1"). |
| Game trivially unwinnable or advantage always 0? | No | Sanity checks 1, 2 and 4. |
| `verify_records` shows honest signatures verify | Partly | It is a deterministic equality: verification of record j reduces to `sig.verify pk root σ`. The probabilistic or support-level corollary is not in the library (finding 9). I proved it (appendix, Sanity3). |
| `sigReduction` is a genuine adversary | Yes | It uses only `H.keygen`, `H.hash`, its own signing oracle and coins. It never touches `sk`. Per batch query it does the honest signer's tree work and makes one root query. |
| `crReduction` is a genuine adversary | Yes | It receives the hash key `s` from the CR challenger (`keyedCRExperiment` samples `k`), embeds it in the public key `(pk, s)`, and samples its **own** `(pk, sk) ← sig.keygen`. It runs the honest batch signer itself. It does not use the EUF game's signing oracle and does not need the challenger's secret. This is the standard and correct way. |
| Hash key chosen by the challenger and public | Yes | Batch `keygen` samples `s ← H.keygen`. The key is part of the public key and is used by `verify` (`H.hash pk.2`). |
| Index binding | Yes | `wellFormed` requires `path.length = d ∧ i < 2 ^ d`. `extractCollision_isCollision_of_ne` gives position binding: an opening at `i` of any message other than the honest one there yields a collision, and padding counts as "other". The game, however, is message-level (finding 4). |
| Dual anchoring verifies both | Yes | `both.verify` returns `v₁ && v₂` (DualAnchor.lean:94–97). Sanity check 4 confirms it. |
| "Secure if either" bounds | Correct form | Two separate named-reduction bounds, each with the CR term. Together they are equivalent to `Adv ≤ min(Adv₁(L(A)), Adv₂(R(A))) + Adv_CR(C(A))`. |
| `both` from VCVio or local? | Local | `LeanRecords.DualAnchor.both`. VCVio has no combiner (grep for combiner/both, and A1 §3.2). Keys are sampled independently (`keygen` runs `sig₁.keygen` then `sig₂.keygen`). |

---

## 2. Findings

### Blockers (headline wording)

**1. The dual-anchor clause omits collision resistance.**

- Severity: blocker (cheap wording fix).
- Location: headline, second clause; `DualAnchor.advantage_le_left` and `advantage_le_right` (DualAnchor.lean:348–371).
- Evidence:
  - Both theorems have `+ keyedCRAdvantage H (MerkleBatch.crReduction (both sig₁ sig₂) H d adversary)` on the right-hand side.
  - The tree hash is a single point of failure that dual anchoring does not hedge. With a collision in `H` the batch is forgeable whatever the two root schemes are.
  - "Unforgeable if either root scheme is", read on its own (as a hedging claim will be quoted), is therefore false.
- Fix: write "unforgeable if either root scheme is EUF-CMA **and the tree hash is collision resistant**". Paper 1 (`paper/main.tex`, prop:dual) already states the bound with the CR term; keep the two consistent.

**2. Only classical adversaries, but the project motivates dual anchoring by quantum adversaries.**

- Severity: blocker for any post-quantum-motivated use; should-fix otherwise.
- Location: every theorem. Adversaries are `OracleComp unifSpec` programs, which are classical. VCVio's quantum games (`HashSig/SLHDSA/SHAKE128s/Quantum/`, open PRs #1392 and #1400) are not used.
- Evidence:
  - `paper/main.tex:54` says that hybridising ML-DSA with Ed25519 "gives no diversity against a quantum adversary, so we anchor each batch root additionally with a hash-based signature". Line 327 says the same.
  - In that context, "unforgeable if either root scheme is" will be read as "post-quantum unforgeable if the hash-based anchor is post-quantum secure". The Lean theorem says nothing about quantum adversaries.
  - BSR's Theorem 5.1 explicitly covers "(classical or quantum) adversary A".
- Fix: add "against classical adversaries" to the headline, or to every place the dual-anchor result supports a post-quantum argument. Optionally add on paper that both reductions are straight-line and black-box (no rewinding, no oracle programming), so they are expected to carry over to quantum adversaries with classical signing oracles, and that this is not mechanised.

### Should-fix

**3. "EUF-CMA" for the batch scheme is a mislabel.**

- Location: headline, first clause; BatchSignature.lean.
- Evidence: the game is not VCVio's `SignatureAlg.unforgeableExperiment`. It is a new batch game, BEUF-CMA of BSR. Its oracle signs lists, and freshness is message membership in any batch. The batch scheme is not a `SignatureAlg`, so "EUF-CMA" has no formal referent here.
- Fix: "BEUF-CMA (existential unforgeability under adaptive batch-signing attacks, as in Batch Signatures Revisited)". See also finding 11 (adequacy).

**4. The game is message-level, not record-level. The Lean result does not mechanise paper 1's prop:dual.**

- Location: `BatchSignatureAlg.experiment` and `signedIn` (BatchSignature.lean:67–88), compared with `paper/main.tex:337–346`.
- Evidence: paper 1's construction and game differ from the Lean ones in four ways.
  - (a) Leaf `i` hashes `(i, m_i)`. In Lean it hashes `leaf m`, with no index.
  - (b) The roots are signed on `M_ρ`, an injective encoding of the suite label, a batch identifier and `ρ`. In Lean, `σ ← sig.sign … (root …)` signs the root alone.
  - (c) The win condition is a fresh **record** `(i*, m*)` that "appears in no signed batch", so a signed message re-presented at another index counts as a forgery. Lean's win condition is a fresh **message**. The README is honest about this ("A position-level game … is not stated").
  - (d) One anchor is LMS (stateful), which `SignatureAlg` cannot express (finding 5).
  - Any sentence saying the Lean work mechanises prop:dual, or "the dual-anchored records" of LC-D1, would be an overclaim.
- Fix, any of:
  - (i) State the differences explicitly.
  - (ii) Add a record-level game. `extractCollision_isCollision_of_ne` already gives the bad-event lemma: if `(i*, m*)` is fresh at the record level, then for every signed batch `B`, `leafInput B i* ≠ leaf m*`. So `collides_of_mem` goes through with `hne` in place of `hm`.
  - (iii) Align the construction with LC-D1: index in the leaf, and sign `enc(label, id, root)`. Both changes only add data to hash and signature inputs, so the proof structure is unchanged.

**5. Root-scheme scope: stateless, standard-model (`ProbComp`) schemes only. A1's suggested claim of instantiability is false for this artefact.**

- Location: `sig : SignatureAlg ProbComp D PK SK S` throughout; README, "Root scheme in `ProbComp`".
- Evidence:
  - VCVio's SLH-DSA bounds are SUF-CMA in a SHAKE random-oracle runtime. Its ML-DSA bounds are EUF-CMA in a ROM over `H`. Neither is a `SignatureAlg ProbComp …`, so neither composes with `advantage_le`. The README says so.
  - `SignatureAlg.sign pk sk msg` has no state, so LMS/XMSS (paper 1's CNSA-style anchor, and the paper's own warning about one-time-key reuse at main.tex:348) are outside the model.
  - A1 §5 suggests the sentence "… instantiable with VCVio's machine-checked SLH-DSA and ML-DSA bounds". That sentence must not be used.
- Fix: the headline should say "a stateless root signature scheme". In the body, say that end-to-end instantiation with ROM-proved ML-DSA/SLH-DSA, and any stateful HBS anchor, is future work. For stateful anchors, the on-paper argument also needs the number of batches below the anchor's signature budget, which is not formalised (finding 8).

**6. "Collision resistance of the hash" means keyed CR of a family whose key is in the public key, in the standard model.**

- Location: `H : KeyedHashFamily Kh (TreeInput M D) D`; `keyedCRAdvantage`.
- Evidence:
  - Deployments (paper 1: SHA3-256 nodes, h = 32) use an unkeyed hash and no hash key in the public key.
  - The theorem still says something meaningful for them. With `Kh = Unit` it is a Rogaway "human-ignorance" statement, because `crReduction` is named and explicit. Paper 1 already adopts that reading (main.tex:84).
  - CR is generically a birthday-bound property: about 2^{n/2} classical work, and about 2^{n/3} queries for quantum BHT.
- Fix: say "keyed collision resistance (or, for a fixed hash, an explicit collision-finder in Rogaway's sense)". Do not let "no q_s loss" (finding 7) be read as "more secure per output bit".

**7. Comparison with Batch Signatures Revisited must be worded precisely.**

- Location: README, "How this differs from BSR's bound"; the future paper's related-work section.
- Evidence (I re-read the BSR PDF, ePrint 2023/492):
  - Theorem 5.1 states: Adv^BEUF-CMA_{BaS,A} ≤ Adv^EUF-CMA_{S,B} + q_s · Adv^SM-TCR_{H,C}(N, λ), where B makes q_s signing queries. It covers classical or quantum adversaries.
  - The construction uses random per-tree `id`, randomised leaves `H(id, 0‖i, r_i‖μ_i)` and tweakable node hashes, and the inner scheme signs `id | root | N`. Padding is left open ("repeating leaves or use incomplete trees").
- Fix, suggested text:

  > BSR prove BEUF-CMA for their construction from EUF-CMA of the inner scheme plus q_s times the SM-TCR advantage of a tweakable hash, against classical or quantum adversaries. We mechanise a different construction: deterministic, tag-separated leaves, untweaked nodes, padding leaves on their own domain, a fixed depth, an inner signature on the root alone, and a hash key in the public key. For it we prove BEUF-CMA from EUF-CMA of the root scheme plus the keyed collision-resistance advantage of an explicit collision finder, against classical adversaries. Our bound has no q_s factor because a collision finder need not guess a target. The price is the stronger assumption: collision resistance rather than multi-target target collision resistance, generically about 2^{n/2} rather than about 2^n divided by the number of targets. Neither theorem implies the other, and we do not claim to improve BSR's bound. Our construction does not aim at BSR's privacy notion (wBATCH-PRIV).

**8. Resource accounting is not mechanised.**

- Location: `advantage_le`, `advantage_le_left` and `advantage_le_right`. VCVio adversary types carry no resource bound.
- Evidence:
  - The theorems name the reductions, as VCVio requires (gotcha 11), but they do not state that `sigReduction` makes as many root-signing queries as `A` makes batch queries, nor what extra work it does. BSR states the query count explicitly.
  - Composition with any query-bounded root-scheme bound needs this: VCVio's SLH-DSA is stated under `RomQueryBound qh qs`, and an LMS anchor has a 2^h signature budget.
  - By inspection, `sigReduction` makes exactly one signing query per batch query, and its overhead is the honest signer's tree work, O(2^d) hash evaluations per query, plus `H.keygen`. `crReduction` runs keygen, the honest signer, one tree root per logged batch, and one extraction.
- Fix:
  - Prove the query-count transfer. VCVio has `IsTotalQueryBound.simulateQ_of_step` and `IsQueryBound.simulateQ_run_of_step` (QueryTracking/QueryBound/Basic.lean:242, :983).
  - State running times on paper as "the reduction's overhead equals the honest batch signer's cost". Alternatively, use VCVio's `Asymptotics/ReductionCost.lean` and `ComputationalComplexity.lean`.

**9. There is no batch-correctness theorem, and `BatchSignatureAlg` has no correctness notion.**

- Location: `verify_records` (MerkleBatch.lean:95–106). Its docstring says "With a perfectly complete root scheme, honest per-message signatures always verify", but this is not proved.
- Evidence:
  - `verify_records` is an equality of `ProbComp Bool` values for an arbitrary `σ`. It does not mention `signBatch`'s output distribution or `keygen`'s support.
  - The `BatchSignatureAlg` syntax admits degenerate schemes, for example `signBatch` always returning `[]`. Those win the security game vacuously, so correctness has to be stated somewhere for the scheme to be shown useful.
  - The corollary is short: Sanity3 in the appendix (`merkle_complete_support`), about 15 lines.
- Fix: add `BatchSignatureAlg.Complete` or `PerfectlyComplete`, and prove it for `MerkleBatch.scheme`, and for `DualAnchor.scheme` from completeness of both components, from the root scheme's completeness. Also prove `(signBatch …).length = B.length` on support (`length_records` almost gives it).

**10. Hedge "first", and cite the closest mechanised work.**

- Location: headline.
- Evidence:
  - A1's sweep (8 Dec 2026) found no mechanised batch signature.
  - My spot checks found none either. I checked the first page of open VCVio PRs (25 of 53; none on batch signatures or combiners) and ran a web search.
  - One work A1 does not list: Firsov, Buldas, Truu and Laanoja, "Verified Security of BLT Signature Scheme", CPP 2020, ePrint 2020/028. It gives EasyCrypt proofs of EUF-CMA for variants of a server-assisted signature built on hash-tree timestamping. I could not read the PDF (robots-blocked), so whether it models hash-tree aggregation of many requests under one root is unverified. It must be checked and cited.
  - Also distinguish from:
    - the EasyCrypt XMSS and SPHINCS+ proofs (Merkle trees over one-time keys);
    - Zain, ePrint 2026/1086 (mechanised FS–FS hybrid, either-component);
    - VCVio's `HashAndSign.unforgeableAdvantage_le`, which is the d = 0 skeleton this proof follows step for step: common run, `evalDist_bind_and_le_add_of_not_bad`, `evalDist_bind_bind_swap`. The README credits it.
  - The other 28 open VCVio PRs were not checked.
- Fix: "to our knowledge, the first", with the citations above. Frame the new content honestly: the batch game, the non-lens simulation lemma for the batch handler, the padding treatment, a generic AND-combiner for `SignatureAlg`, and the composition.

**11. The new game is not validated against an existing, vetted definition.**

- Location: BatchSignature.lean.
- Evidence: BEUF-CMA is defined from scratch here. A formal-methods referee will ask for an adequacy check, and A4 flags "definitional adequacy" too. My sanity checks 1–2 are informal evidence only.
- Fix: add one or both of:
  - (a) a lemma that lifting a `SignatureAlg` to a batch scheme by signing each message separately gives batch advantage ≤ the EUF-CMA advantage of a named forwarding reduction (and the converse for batch size 1);
  - (b) at `d = 0`, `MerkleBatch.scheme sig H 0` is `HashAndSign.scheme sig (H ∘ leaf)` up to the record wrapper, with advantages related by a named reduction.

**12. Privacy is not provided, and the formalised scheme is not BSR's.**

- Location: `TreeInput.leaf m`, deterministic leaves.
- Evidence: every per-message signature carries sibling hashes, including the raw leaf hash `H(s, leaf m')` of a neighbour. For low-entropy records (paper 1's payment records), a neighbour's content can be confirmed or brute-forced from another customer's record. BSR randomises leaves for exactly this reason (wBATCH-PRIV, their Thm 5.2).
- Fix: state in the paper that the mechanised scheme gives unforgeability only. If it is presented as the deployed LC-D1 design, either randomise leaves (unforgeability proof unchanged) or warn about the leakage.

### Nits

**13. Encoding assumption.**

- Location: `TreeInput` docstring (MerkleTree.lean:50–53); README, "Domain separation and encoding".
- Evidence and fixes:
  - "Prefix-free" is not needed. Each hash input is a whole string, so injectivity of `0x00‖m`, `0x01‖l‖r` (fixed-length digests) and `0x02‖i` suffices.
  - "Fixed-length index" cannot encode every `i : ℕ`, yet CR is assumed on all of `TreeInput`. The extractor only ever outputs `pad i` with `i < 2^d`, so the composed byte-level statement holds, but that is an argument about `crReduction`'s outputs. Either type `pad` over `Fin (2^d)`, or say the byte encoding of the index is injective on ℕ (for example, variable-length and self-delimiting).
  - Cross-role disjointness, which the inductive type gives for free, is a stronger modelling step than VCVio's `MerkleTreeHashing.QueryEncoding`, where role ranges may overlap. Say so, since the step from byte-level CR to `TreeInput`-CR is not formalised (README "Not done" lists it).

**14. Fixed depth is a scheme parameter, not bound in the key or the signed data.**

- Location: `scheme sig H d`.
- Evidence: paper 1's cost model pads each batch to depth ⌈log₂ n⌉, and timer-closed batching varies n. If one key signs roots of different depths, the Lean theorem does not apply. On paper, cross-depth forgeries still need a collision, because leaf and node tags differ, but this is unproved.
- Fix: fix `d` per key in the deployment, or sign `d` (or `N`) with the root, as BSR does.

**15. Malleability.**

- Location: `wellFormed`; the record format.
- Evidence: sanity check 5 shows that the `i < 2^d` check is essential. With it, the record is still only as non-malleable as the root signature. The scheme is EUF, not SUF, and the README says so.
- Fix: one sentence in the paper, consistent with paper 1's advice (main.tex:285) to key deduplication on signed content, never on signature bytes.

**16. A global instance leaks to importers.**

- Location: LoggedRun.lean:30, `instLawfulMonadLiftWriterTList`.
- Evidence: it is harmless (Prop-valued), but it becomes global for every downstream importer.
- Fix: make it `scoped`, or upstream it to VCVio.

**17. Empty batches: the root signature is produced but withheld.**

- Location: `scheme.signBatch` with `B = []`.
- Evidence: the game is slightly weaker than a model in which root signatures are published, for example in a batch header. The proof already logs the root query, so returning `σ_root` would not change it.
- Fix: return `σ_root` alongside the records, or forbid empty batches.

**18. README accuracy.**

- Evidence: the README is accurate and appropriately modest, with three small exceptions:
  - "27 theorems" includes one instance and four VCVio theorems;
  - "prefix-free" (nit 13);
  - the completeness docstring claim (finding 9).
  - Its "Not done" list is correct and should be carried into the paper's limitations section verbatim, together with "classical adversaries only" (finding 2), which the README omits.

---

## 3. Verdict

**What is proved, correctly and non-vacuously:**

- For every adversary `A` against the fixed-depth, padded, tag-separated Merkle batch scheme over a stateless `ProbComp` root scheme `sig` and keyed hash family `H`:
  `Adv^BEUF(A) ≤ Adv^EUF-CMA_sig(sigReduction A) + Adv^keyed-CR_H(crReduction A)`.
  The reductions are explicit, genuine and lossless.
- For the AND-combiner with independent keys: two such bounds, one through each root scheme, each still carrying the CR term.
- The game matches BSR's BEUF-CMA. It is adaptive, enforces freshness and can be won when the scheme is broken. The reductions use no secret they should not have.

**Is the headline, worded as given, justified?** No.

- (i) "unforgeable if either root scheme is" omits the CR condition (finding 1).
- (ii) The project motivates the result with quantum adversaries, but the proof covers classical ones only (finding 2).
- (iii) "EUF-CMA" names the wrong game (finding 3).
- (iv) "root signature scheme" and "collision resistance of the hash" are broader than what is proved: stateless standard-model schemes only, and keyed CR or the human-ignorance reading (findings 5–6).
- (v) "first" needs hedging and citations (finding 10).

None of these needs a new proof to fix the wording. Findings 4, 8, 9 and 11 are small proof additions that would make the result much harder to criticise.

**Safer headline wording:**

> To our knowledge, we give the first machine-checked proof (Lean 4, on VCVio) that a fixed-depth, padded, domain-separated Merkle batch signature is unforgeable under adaptive batch-signing attacks (BEUF-CMA, at the message level) against classical adversaries. The advantage of any forger is at most the EUF-CMA advantage of an explicit forger against the stateless root signature scheme plus the keyed collision-resistance advantage of an explicit collision finder against the tree hash, with no loss. We also prove that when the root is signed under two independently keyed schemes and both signatures are required, the same bound holds with the EUF-CMA term of either scheme, so the batch is unforgeable if either root scheme is EUF-CMA and the tree hash is collision resistant.

Add next to it, in the paper:

- the root schemes are standard-model and stateless, so ML-DSA and SLH-DSA (proved in the ROM) and LMS/XMSS (stateful) are not instantiated in Lean;
- for a fixed hash such as SHA3-256 the CR term is read in Rogaway's sense;
- the reductions' query counts and running times are argued on paper (or proved, after finding 8);
- the comparison with BSR, worded as in finding 7.

---

## Appendix: scratch checks (all compile against the pinned build)

Run from `lean-records/` with `lake env lean /tmp/referee/SanityN.lean`. The only output is unused-simp-argument lint warnings.

```lean
import LeanRecords
open OracleSpec OracleComp ENNReal CollisionResistance LeanRecords

-- Sanity1: non-vacuity. A broken root scheme (verify ≡ true) loses with probability 1.
def brokenSig : SignatureAlg ProbComp ℕ Unit Unit Unit where
  keygen := pure ((), ()); sign _ _ _ := pure (); verify _ _ _ := pure true
def toyHash : KeyedHashFamily Unit (TreeInput ℕ ℕ) ℕ where
  keygen := pure (); hash _ _ := 0
def freshAdv (d : ℕ) : (MerkleBatch.scheme brokenSig toyHash d).Adversary where
  main _ := pure (7, ((), 0, List.replicate d 0))
example (d : ℕ) : BatchSignatureAlg.advantage (freshAdv d) = 1 := by
  simp [BatchSignatureAlg.advantage, BatchSignatureAlg.experiment, freshAdv, MerkleBatch.scheme,
    brokenSig, toyHash, BatchSignatureAlg.runWithBatchOracle, MerkleBatch.wellFormed,
    BatchSignatureAlg.signedIn]

-- Sanity2: freshness. Query [7], replay 7 ⇒ advantage 0; output 8 with 7's record ⇒ advantage 1.
def replayAdv (d : ℕ) : (MerkleBatch.scheme brokenSig toyHash d).Adversary where
  main _ := do
    let rs ← (liftM ((unifSpec + MerkleBatch.BatchSpec ℕ Unit ℕ d).query
      (.inr ⟨[7], by simpa using Nat.one_le_two_pow⟩)) :
        OracleComp (unifSpec + MerkleBatch.BatchSpec ℕ Unit ℕ d) _)
    return (7, rs.headD ((), 0, []))
example (d : ℕ) : BatchSignatureAlg.advantage (replayAdv d) = 0 := by
  simp [BatchSignatureAlg.advantage, BatchSignatureAlg.experiment, replayAdv, MerkleBatch.scheme,
    brokenSig, toyHash, BatchSignatureAlg.runWithBatchOracle, MerkleBatch.wellFormed,
    BatchSignatureAlg.signedIn, BatchSignatureAlg.batchSigningOracle, QueryImpl.add_apply_inr]
-- (reuseAdv: same query, returns (8, rs.headD ((), 0, List.replicate d 0)); advantage = 1,
--  same simp set plus MerkleBatch.records.)

-- Sanity3: batch completeness from pointwise completeness of the root scheme (suggested addition).
theorem merkle_complete_support {M D Kh PK SK S : Type} (sig : SignatureAlg ProbComp D PK SK S)
    (H : KeyedHashFamily Kh (TreeInput M D) D) (d : ℕ)
    (hsig : ∀ pk sk, (pk, sk) ∈ support sig.keygen → ∀ x σ, σ ∈ support (sig.sign pk sk x) →
      ∀ v ∈ support (sig.verify pk x σ), v = true)
    (pk : PK × Kh) (sk : SK) (hk : (pk, sk) ∈ support (MerkleBatch.scheme sig H d).keygen)
    (B : Batch M (2 ^ d)) (sigs : List (MerkleBatch.RecordSig S D))
    (hs : sigs ∈ support ((MerkleBatch.scheme sig H d).signBatch pk sk B))
    (j : ℕ) (hj : j < B.1.length) :
    ∃ hj' : j < sigs.length,
      ∀ v ∈ support ((MerkleBatch.scheme sig H d).verify pk B.1[j] sigs[j]), v = true := by
  obtain ⟨pk₀, s⟩ := pk
  simp only [MerkleBatch.scheme, mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hk hs
  obtain ⟨⟨pk₁, sk₁⟩, hk₁, s', -, ⟨rfl, rfl⟩, rfl⟩ := hk
  obtain ⟨σ, hσ, rfl⟩ := hs
  refine ⟨by simpa using hj, fun v hv => ?_⟩
  have := MerkleBatch.verify_records sig H d pk₀ s B σ j hj
  simp only [this] at hv
  exact hsig _ _ hk₁ _ _ hσ v hv

-- Sanity4: DualAnchor.scheme with (acceptAll, rejectAll) or (rejectAll, acceptAll) ⇒ advantage 0
-- for a fresh forger; (acceptAll, acceptAll) ⇒ advantage 1. Same simp set plus DualAnchor.both.

-- Sanity5: the `i < 2 ^ d` check is load-bearing (high index bits are ignored by `climb`).
example (h : TreeInput ℕ ℕ → ℕ) (m a : ℕ) :
    MerkleTree.recompute h m 2 [a] = MerkleTree.recompute h m 0 [a] := by rfl
example (h : TreeInput ℕ ℕ → ℕ) (m a b : ℕ) :
    MerkleTree.recompute h m 5 [a, b] = MerkleTree.recompute h m 1 [a, b] := by
  simp [MerkleTree.recompute, PerfectMerkleTree.climb, BinaryTree.SkeletonLeafIndex.ofNat,
    PerfectMerkleTree.nodeHashAt, MerkleTree.nodeHash]
```
