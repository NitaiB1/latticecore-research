# LeanRecords: machine-checked security of signed records (paper 1 hybrid and dual-anchor results; paper 2)

> **Status (9 December 2026).** The library, 24 modules (the import closure of `LeanRecords.lean`), builds on Lean v4.36.0 against VCVio `3bfc878317f0c86d485914776f66ea20d9904870`, with no `sorry`, `admit`, `native_decide` or `axiom` in `LeanRecords/`. `scripts/PrintAxioms.lean` has **496** `#print axioms` lines, 492 for declarations of this project and 4 for VCVio theorems the proofs rely on (counts per file below), and `python3 scripts/check_axioms.py` passes only if every listed declaration depends on nothing but `propext`, `Classical.choice` and `Quot.sound`. CI (`../.github/workflows/lean.yml`) runs this build (`lake build --wfail`) and the axiom check on every push and pull request that touches this project; the release v1.0 passed it with 496 theorems (492 + 4). Only modules imported by `LeanRecords.lean` are built and checked.
>
> Referee reports, each written by a separate AI agent and not by a human reviewer, cover the paper 1 files and paper 2's result 1 (each referee elaborated the files without errors: `../research/reviews/lean-records-referee.md`, `composite-referee.md`, `dualanchorp1-referee.md`) and `Rfc10073/` and `Renewal/` (`rfc10073-referee.md`, `renewal-referee.md`). Later follow-ups to those reports (among them `Rfc10073/RfcOrder.lean` and `Renewal/HashNonVacuity.lean`) have no per-module report; the whole-paper report `paper2-full-referee.md` compared them with paper 2. The last additions (`Rfc10073/AppendixD.lean`, `Renewal/LiteralPST.lean`, the second sentence of `prop:dual` in `DualAnchorP1.lean` and the query count in `MerkleBatch.lean`) are reviewed in `gaps-referee.md`.

This project holds the Lean work for two papers. Paper 1 (`../paper/main.tex`) uses `Composite.lean`, `CompositeSanity.lean` and `DualAnchorP1.lean`; everything else is paper 2 material (`../paper2/main.tex`), except that `DualAnchorP1.lean` reuses the Merkle-tree and AND-combiner infrastructure of paper 2's result 1.

## Status by file

Names are relative to `LeanRecords.Composite`, `LeanRecords.DualAnchorP1` and so on, as the file name indicates. "Not formalised" lists what of the corresponding paper text has no Lean statement.

### Paper 1

| File | `#print axioms` lines | Paper label | Main theorems | Not formalised |
|---|---|---|---|---|
| `Composite.lean` | 93 | `def:lch1` and injectivity of `Fmt`; `thm:composite`; `prop:suf` (a)–(c); `prop:strip` | `Fmt_inj`, `composite`, `lcH1Scheme`; `unforgeableAdvantage_le`, `lcH1_unforgeableAdvantage_le`, `queryCount_main₁`, `queryCount_main₂`; (a) `strongUnforgeableAdvantage_le` (with `SignsDeterministically`); (b) `recoveryProb_sub_le_strongUnforgeableAdvantage` (recoveryProb − δ₂ ≤ Adv; also `recoveryProb_le_strongUnforgeableAdvantage_add`), `unforgeableAdvantage_recoveryAdversary`, `length_log_recoveryAdversary`; (c) `mixAndMatch_sub_le_strongUnforgeableAdvantage` ((1 − ε₁)(1 − ε₂) − δ₁ − δ₂ ≤ Adv; also `mixAndMatch_le_strongUnforgeableAdvantage_add`, `mixAndMatch_le_strongUnforgeableAdvantage_add'`), `length_log_mixAndMatchAdversary`, with δᵢ the components' completeness errors (VCVio's `SignatureAlg.Complete`; `recoveryProb_le_strongUnforgeableAdvantage` and `mixAndMatch_le_strongUnforgeableAdvantage` are the perfectly complete case δ = 0); `stripAdvantageEd_le`, `stripAdvantageML_le`, `lcC0_stripAdvantage_le`, `mlDSA_stripAdvantage_le` | running times in `thm:composite`; the remark on quantum adversaries after it; the relation between the (message, context) game of `sig₂` and FIPS 204's internal message. `lcP1_stripAdvantage_le` is about a hypothetical ML-DSA-65-only suite labelled LC-P1, not the prototype's LC-P1 (ML-DSA-87), which cannot share LC-H1's key |
| `CompositeSanity.lean` | 20 | Sanity checks for `Composite.lean` (`prop:suf` (a), (b), `prop:strip`), on toy components | `toy₁_det` (`SignsDeterministically` is satisfiable); `toy_b_nonvacuous` (the (b) hypotheses are jointly satisfiable, recovery probability 1); `toy_b_delta_nonvacuous` (the δ version of (b) for a `sig₂` that is not perfectly complete, δ₂ = 1/2: `toyHalf_completeForAllKeys`, `toyHalf_not_perfectlyComplete`); `toy_strip_winnable`; `strip_needs_hdisj` and `suf_needs_hdet` (the hypotheses `hdisj` of `stripAdvantage_le` and `SignsDeterministically` of `strongUnforgeableAdvantage_le` cannot be dropped) | no paper statement of its own |
| `DualAnchorP1.lean` | 35 | `prop:dual`, both sentences, on the paper's LC-D1 construction; LC-D1 correctness | `prop_dual`, `prop_dual_injective`, `prop_dual_record` (the paper's literal record-level game), `advantage_le_primary`, `advantage_le_anchor`, `perfectlyComplete_dual`, `extractCollision_sameRole`, `recompute_padding_confusion` (a forgery when padding and message leaves are not separated), `advantage_noQueryAdversary`; the second sentence: `prop_dual_second` (with the LC-H1 composite of `Composite.lean` as primary scheme: "by Theorem `thm:composite` applied to `𝓑_P`, the minimum is at most" min{Adv(Σ₁, 𝓑₁(𝓑_P)), Adv(Σ₂, 𝓑₂(𝓑_P)), Adv(Σ_A, 𝓑_A)} + Adv_cr(H, 𝒞(𝓑_P)), with Σ₁ Ed25519, Σ₂ ML-DSA-65 and H SHA3-512), `prop_dual_second_lcH1` (for the paper's encoding `Fmt LC-H1`, injectivity from `Fmt_inj`); both sentences chained: `prop_dual_composite`, `prop_dual_record_composite`, `prop_dual_lcH1`; `canonicalCtx_hypotheses` (the encoding hypotheses are satisfiable with composite root messages) | stateful anchors (LMS, XMSS); quantum adversaries; query counts and running times of `𝓑_P`, `𝓑_A`, `𝒞` (by inspection only); the prototype's variable-depth LC-D1 |

Scope of these files: classical adversaries; stateless standard-model (`ProbComp`) component and root schemes; collision resistance of unkeyed hashes as the success probability of an explicit collision finder (Rogaway). Facts about Ed25519 and ML-DSA enter as hypotheses: `SignsDeterministically` (Ed25519 signing) in (a); in (b) an abstract key-recovery algorithm `recover`/`good`, the re-signing fact `hreSign` and the completeness error δ₂ of ML-DSA; in (c) the bounds `εᵢ` on two independent signatures coinciding and the completeness errors δ₁, δ₂ of both components (VCVio's `SignatureAlg.Complete`, so perfect correctness is not assumed; it is the case δ = 0). In `DualAnchorP1.lean`, batch identifiers are chosen by the adversary and may be reused, and the main game counts a record fresh if no batch signed under its own identifier holds it at its index (stronger than the paper's literal game, which `prop_dual_record` and `prop_dual_record_composite` cover). The adversaries of the second sentence, which the paper names 𝓑₁(𝓑_P), 𝓑₂(𝓑_P) and 𝒞(𝓑_P), are `thm:composite`'s reductions applied to `𝓑_P` (`primaryReduction₁`, `primaryReduction₂`, `primaryCollisionFinder`).

### Paper 2

| Files | `#print axioms` lines | Result | Main theorems |
|---|---|---|---|
| `BatchSignature.lean`, `MerkleTree.lean`, `LoggedRun.lean`, `MerkleBatch.lean`, `DualAnchor.lean` | 3 + 3 + 2 + 12 + 12 = 32 | Result 1: Merkle batch signatures (BEUF-CMA, keyed CR) and AND-combined dual anchoring, and the query count of the signature reduction of `thm:beuf` (one signing query per batch query); described in detail below | `MerkleBatch.advantage_le`, `MerkleBatch.perfectlyComplete_scheme`, `MerkleBatch.queryCount_sigReduction_le`, `DualAnchor.advantage_le_left`, `DualAnchor.advantage_le_right`, `MerkleTree.extractCollision_isCollision_of_ne` |
| `Rfc10073/` (`Encoding`, `Unforgeability`, `NonSeparability`) | 20 + 15 + 70 = 105 | Result 2: the RFC 10073 composite `MLDSA65-Ed25519-SHA512` with abstract components and classical adversaries: its byte-exact message representative (the two representatives printed in the RFC's Appendix D are checked byte for byte in `AppendixD.lean`, below), EUF-CMA if either component is, completeness with errors (`complete_scheme`, δe + δm), weak non-separability for both components, the Ed25519 stripping attack against plain RFC 8032 verifiers, and ML-DSA strong non-separability relative to a context policy (equivalently wNS): a bound when the Label is refused, a one-query attack (≥ 1 − δ) when it is accepted, and the scheme-level iff over verifiers that differ from ML-DSA only in their accepted contexts, for ML-DSA ε-EUF-CMA over (message, context) pairs against a class containing the reductions and δ-complete with ε + δ < 1; the Label-accepting guarded verifier `guardedAllCtx` shows the context-policy qualifier is needed | `Rfc10073.unforgeableAdvantage_le`, `complete_scheme`, `wnsAdvantage_ed25519_le`, `wnsAdvantage_mldsa_le`, `one_sub_le_snsAdvantage_stripEd`, `snsAdvantage_mldsa_le_of_refuses`, `one_sub_le_snsAdvantage_stripML`, `snsSecure_mldsa_policy_iff`, `snsAdvantage_mldsa_policy_dichotomy`, `snsSecure_mldsa_policy_iff_nonvacuous`, `snsSecure_guardedAllCtx`; see the module headers |
| `Rfc10073/RfcOrder.lean` | 22 | Result 2 in the RFC's component order (keys and signatures ML-DSA first), via a pair swap: equal EUF-CMA and wNS/sNS advantages under the swap, and the bounds and δ-attacks for the RFC-ordered pairs | `unforgeableAdvantage_swapAdv`, `wnsAdvantage_swapNSAdv`, `wnsAdvantage_unswapNSAdv`, `evalDist_rfcOrder_keygen`, `evalDist_rfcOrder_sign`, `evalDist_rfcOrder_verify`, `rfcOrder_unforgeableAdvantage_le`, `rfcOrder_wnsAdvantage_ed25519_le`, `rfcOrder_wnsAdvantage_mldsa_le`, `rfcOrder_snsAdvantage_ed25519_guarded_le`, `rfcOrder_snsAdvantage_mldsa_le_of_refuses`, `rfcOrder_one_sub_le_snsAdvantage_stripEd`, `rfcOrder_one_sub_le_snsAdvantage_stripML` |
| `Rfc10073/AppendixD.lean` | 9 | Result 2, RFC 10073 Appendix D: the library's label-parametric construction `mPrimeWith` (`mPrime`, the `MLDSA65-Ed25519-SHA512` representative, is its instance at that composite's Label: `mPrime_eq_mPrimeWith`), applied to the printed Label `COMPSIG-MLDSA65-ECDSA-P256-SHA512`, the printed context and the printed `PH(M)`, equals both printed message representatives byte for byte (130 bytes with the empty context, 138 bytes with an 8-byte context), and the library's Prefix is the printed Prefix. Appendix D has no `MLDSA65-Ed25519-SHA512` example. SHA-512 is not computed in Lean: `PH(M)` enters as the printed 64-byte value. Proofs by `decide` or `rfl` | `appendixD_bytes`, `mPrimeWith_appendixD_emptyCtx`, `mPrimeWith_appendixD_ctx`, `rfcPrefix_eq_prefixD`, `mPrime_eq_mPrimeWith` |
| `Renewal/` (`Model`, `Cut`, `Extract`, `Reduction`, `Main`, `NonVacuity`, `HashModel`, `HashMain`) | 5 + 4 + 5 + 39 + 7 + 16 + 9 + 48 = 133 | Result 3: TS-LTIS / PST-style renewal chains (not RFC 4998), classical adversaries. R3a: signature renewal with per-scheme break times, verifier = Geihs's literal link check (`start ≤ t_{j+1} < pol`); soundness, completeness, reachability of the win event, the late-policy backdating attack and the necessity of `pol ≤ brk`. R3b: hash renewal under keyed CR with preimage-carrying stamp requests (D8; digest-only requests not covered), verifier = PST's check plus `t_j < hpol alg` (without it the bound fails for these reductions: `LiteralPST.lean`, below); soundness and the query budget of `B_i` | `Renewal.advantage_le`, `reduction_isQueryBoundP`, `honest_verifies`, `advantage_forger_eq_one`, `advantage_backdate_eq_one`, `reduction_backdate_eq_idle`, `exists_late_policy_counterexample`, `Renewal.Hashed.hadvantage_le`, `Hashed.hreduction_isQueryBoundP`; see the module headers |
| `Renewal/HashNonVacuity.lean` | 21 | Result 3, R3b companions: completeness of honest hashed chains, the late-signature-policy attack (needs a hash still trusted at `brk i`), the late-hash-policy attack (needs a second preimage for every key), both with probability 1, and the necessity of `hpol ≤ hbrk` | `Hashed.hhonest_chainOK`, `Hashed.hhonest_verifies`, `Hashed.hadvantage_backdate_eq_one`, `Hashed.hadvantage_collide_eq_one`, `Hashed.exists_late_hash_policy_counterexample` |
| `Renewal/LiteralPST.lean` | 22 | Result 3, R3b: the literal PST verifier, i.e. the hashed verifier without the check `t_j < hpol alg`. Its game is at least as easy to win as the game with the check; the attack `hrenewForge` (renew a forged token for a future time `t₀`, then have the forged message stamped at `t₀` via a second preimage) wins it with probability 1 under the stated timing and completeness conditions and loses the game with the check when `hpol h ≤ t₀`. In a toy instance (one service with a perfectly complete scheme that anyone can forge, two hashes, one of them constant, policies `pol = brk` and `hpol = hbrk`) the literal game's advantage is 1 while every reduction of `Hashed.hadvantage_le` has advantage 0, so the bound of `thm:hash-renew` fails for the literal verifier | `Hashed.exists_literal_verifier_counterexample`, `Hashed.not_hadvantageLit_le`, `Hashed.hadvantageLit_renewForge_eq_one`, `Hashed.hadvantage_renewForge_eq_zero`, `Hashed.hadvantage_le_hadvantageLit` |

The remaining 4 lines print VCVio theorems the proofs rely on (`HashAndSign.unforgeableAdvantage_le`, `OracleComp.evalDist_bind_and_le_add_of_not_bad`, `PerfectMerkleTree.findCollision_sound`, `PerfectMerkleTree.findCollision_oriented`). Total: 93 + 20 + 35 (paper 1) + 32 + 105 + 22 + 9 + 133 + 21 + 22 (paper 2) + 4 (VCVio) = 496.

The rest of this README describes paper 2's result 1 (the first five files) in detail; paper 1's three files are described in their module headers and in the referee reports.

## Headline claim and its scope

Wording to use (the referee's safer headline):

> To our knowledge, we give the first machine-checked proof (Lean 4, on VCVio) that a fixed-depth, padded, domain-separated Merkle batch signature is unforgeable under adaptive batch-signing attacks (BEUF-CMA, at the message level) against classical adversaries. The advantage of any forger is at most the EUF-CMA advantage of an explicit forger against the stateless root signature scheme plus the keyed collision-resistance advantage of an explicit collision finder against the tree hash, with no loss. We also prove that when the root is signed under two independently keyed schemes and both signatures are required, the same bound holds with the EUF-CMA term of either scheme, so the batch is unforgeable if either root scheme is EUF-CMA and the tree hash is collision resistant.

Scope, which must travel with any use of the claim:

- **The game is BEUF-CMA, not EUF-CMA.** The batch scheme is not a VCVio `SignatureAlg`, so "EUF-CMA" has no formal referent for it. The game is batch existential unforgeability under adaptive batch-signing attacks, BEUF-CMA as in BSR (Fig. 3: the forged message is in no queried batch and verifies). Freshness is at the message level (see "Index binding").
- **Classical adversaries only.** Adversaries are `OracleComp unifSpec` programs with a classical batch-signing oracle. Nothing here covers quantum adversaries, quantum access to any oracle, or the QROM. VCVio's quantum games are not used. This matters because paper 1 motivates dual anchoring by quantum adversaries: the Lean theorem does **not** say that the dual-anchored batch is post-quantum unforgeable if the hash-based anchor is. All reductions run the forger once, straight-line, and program no oracle, so they are expected to carry over to quantum adversaries with classical signing oracles; that is not mechanised.
- **Root schemes are stateless standard-model schemes.** Each root scheme is a `SignatureAlg ProbComp D PK SK S`: no random oracle, no signer state. VCVio's machine-checked ML-DSA bounds (EUF-CMA in a random-oracle model) and SLH-DSA bounds (SUF-CMA in a SHAKE random-oracle runtime) are not of this type and do not compose with these theorems. Stateful hash-based schemes (LMS, XMSS) cannot be expressed, since `SignatureAlg.sign` has no state. The sentence "instantiable with VCVio's machine-checked SLH-DSA and ML-DSA bounds" must not be used.
- **"Secure if either" carries a collision-resistance condition.** The dual-anchored batch is unforgeable if either root scheme is EUF-CMA **and** the tree hash is (keyed) collision resistant. Both dual-anchoring bounds contain the same keyed-CR term. A collision in the tree hash forges the batch whatever the two root schemes are; dual anchoring does not hedge the tree hash.
- **Collision resistance is keyed CR, in the standard model.** The hash key is sampled at key generation and published in the public key. For a fixed, unkeyed hash such as SHA3-256, read the CR term in Rogaway's "human-ignorance" sense: the collision finder `crReduction A` is explicit. CR is generically a birthday-bound property (about 2^{n/2} classical work); "no `q_s` loss" does not mean more security per output bit.
- **No proved running times; one proved query count.** The reductions are named and explicit. `MerkleBatch.queryCount_sigReduction_le` states that `sigReduction` makes at most as many signing queries as the forger makes batch queries; no theorem states the query counts of the other reductions or any running time (see "Resource accounting").
- **Not paper 1's `prop:dual` construction.** The `MerkleBatch`/`DualAnchor` construction differs from LC-D1 as specified in paper 1 (`../paper/main.tex`, `prop:dual`); see "Differences from paper 1". Paper 1's `prop:dual` is mechanised separately, on the paper's own construction, in `DualAnchorP1.lean`; this headline claim is about the simpler construction only.
- **"First" is hedged.** See "Closest mechanised work".

Every security theorem below is stated, in VCVio's style, against a *named* reduction: `adv(A) ≤ Adv_EUF(sigReduction A) + Adv_CR(crReduction A)`, never "for all adversaries ≤ ε" (VCVio `AGENTS.md`, gotcha 11).

## Files

| File | Content |
|---|---|
| `LeanRecords/Deps.lean` | The two VCVio imports: `VCVio.Schemes.HashAndSign` and `VCVio.CryptoFoundations.MerkleTree.Addressed.NatIndexed`. |
| `LeanRecords/BatchSignature.lean` | Batch signature syntax, perfect completeness and the BEUF-CMA game. |
| `LeanRecords/MerkleTree.lean` | Padded, domain-separated Merkle tree; constructive collision extraction. |
| `LeanRecords/LoggedRun.lean` | Two generic lemmas about logged oracle runs (reusable outside this project). |
| `LeanRecords/MerkleBatch.lean` | The Merkle batch scheme, its completeness, its two reductions, the simulation, the main theorem and the query count of the signature reduction. |
| `LeanRecords/DualAnchor.lean` | The AND combiner, its completeness, its reductions to each component, and the two dual-anchoring bounds. |
| `LeanRecords/DualAnchorP1.lean` | Paper 1, `prop:dual`, on the paper's LC-D1 construction (see "Status by file"). |
| `LeanRecords/Composite.lean` | Paper 1, `thm:composite`, `prop:suf`, `prop:strip` and the injectivity of `Fmt` (see "Status by file"). |
| `LeanRecords/CompositeSanity.lean` | Non-vacuity and necessity checks for `Composite.lean` on toy components (see "Status by file"). |
| `LeanRecords/Rfc10073/`, `LeanRecords/Renewal/` | Paper 2, results 2 and 3 (see "Status by file"). |

## What is formalised

Notation: `sig : SignatureAlg ProbComp D PK SK S` is the root signature scheme, signing digests `D`. `H : KeyedHashFamily Kh (TreeInput M D) D` is the tree hash. `d` is the tree depth (capacity `2 ^ d` messages per batch). `A` is a batch forger.

### Merkle tree (`LeanRecords.MerkleTree`)

| Lean name | Statement |
|---|---|
| `TreeInput` (inductive) | Tagged hash inputs: `leaf m` (bytes `0x00 ‖ m`), `node l r` (`0x01 ‖ l ‖ r`), `pad i` (`0x02 ‖ i`). |
| `leafInput`, `leafDigest` (defs) | Leaf `i` of the tree over `B` is `h (leaf B[i])` if `i < B.length`, else `h (pad i)`. |
| `root`, `authPath`, `recompute` (defs) | Root of the depth-`d` tree; authentication path of leaf `i` (leaf level first); root recomputed from `(m, i, path)`, the bits of `i` choosing left/right at each level. Built on VCVio's `PerfectMerkleTree.merkleRoot`, `authPath`, `climb`. |
| `recompute_authPath` | Path completeness: for `i < B.length ≤ 2 ^ d`, the honest path of `B[i]` recomputes the root. |
| `extractCollision` (def) | Computes a candidate collision from an opening: the interior-node collision returned by VCVio's `PerfectMerkleTree.findCollision`, otherwise `(leafInput B i, leaf m)`. |
| `extractCollision_isCollision_of_ne` | **Position binding.** If `path.length = d`, `i < 2 ^ d`, `recompute h m i path = root h d B` and `leafInput B i ≠ leaf m` (position `i` is padding or holds a message other than `m`), then `extractCollision` returns `x ≠ x'` with `h x = h x'`. |
| `extractCollision_isCollision` | The case `m ∉ B`, which the unforgeability proof uses. |

### Batch signatures, completeness and the game (`LeanRecords.BatchSignatureAlg`)

| Lean name | Statement |
|---|---|
| `Batch M N` (abbrev) | `{B : List M // B.length ≤ N}`. |
| `BatchSignatureAlg M PK SK S N` (structure) | `keygen : ProbComp (PK × SK)`, `signBatch pk sk : Batch M N → ProbComp (List S)` (one signature per message, in batch order), `verify pk : M → S → ProbComp Bool` (one message at a time). |
| `PerfectlyComplete` (def) | For every `(pk, sk)` in the support of `keygen`, every batch `B` and every `sigs` in the support of `signBatch pk sk B`: `sigs.length = B.length`, and for every `j < B.length` every possible result of `verify pk B[j] sigs[j]` is `true`. Degenerate schemes (for example `signBatch` returning `[]`) are not perfectly complete. |
| `PerfectlyComplete.length_eq` | Under perfect completeness, an honest batch signature has one entry per message. |
| `PerfectlyComplete.evalDist_verify_eq_one` | Under perfect completeness, `𝒟[verify pk B[j] sigs[j]] {true} = 1` for every honest `sigs` and `j < B.length`. |
| `LeanRecords.perfectlyComplete_iff_forall_mem_support` | For a `ProbComp` root scheme, VCVio's `SignatureAlg.PerfectlyComplete sig ProbCompRuntime.probComp` (keygen-sign-verify accepts with probability one, for every message) iff every verification of an honest signature, under every key pair in the support of `keygen`, returns `true`. |
| `runWithBatchOracle` (def) | Runs a program with uniform coins passed through and a logged batch-signing oracle. |
| `signedIn log m` (def) | `m` occurs in some batch of the log. |
| `Adversary`, `experiment`, `advantage` (defs) | BEUF-CMA: keys are sampled; the adversary gets `pk`, uniform coins and the batch-signing oracle; it outputs `(m, σ)` and wins if `verify pk m σ` accepts and `m` is in no submitted batch. `advantage A = 𝒟[experiment A] {true}`. |

### Merkle batch signature (`LeanRecords.MerkleBatch`)

| Lean name | Statement |
|---|---|
| `RecordSig S D` (abbrev) | Per-message signature `(σ_root, i, path)`. |
| `scheme sig H d` (def) | Keygen: `(pk, sk) ← sig.keygen; s ← H.keygen`, public key `(pk, s)`. Sign batch `B`: `σ ← sig.sign pk sk (root (H.hash s) d B)`; message `B[i]` gets `(σ, i, authPath … i)`. Verify `(m, (σ, i, path))`: `sig.verify pk (recompute (H.hash s) m i path) σ` and `wellFormed` (`path.length = d ∧ i < 2 ^ d`). |
| `verify_records` | For **any** root signature `σ`: verifying `B[j]` against the `j`-th record built from `σ` is exactly `sig.verify pk (root …) σ`. An equality of computations; it does not by itself say that anything verifies. |
| `length_of_mem_support_signBatch` | Every possible output of `signBatch pk sk B` has length `B.length`, for any keys. |
| **`perfectlyComplete_scheme`** | **Batch completeness.** If `sig.PerfectlyComplete ProbCompRuntime.probComp` (VCVio's notion), then `(scheme sig H d).PerfectlyComplete`. |
| `sigReduction sig H d A` (def) | EUF-CMA forger against `sig`. Samples `s`. Answers each batch query by computing the root, querying its own signing oracle once on the root, and computing the paths. Outputs `(recompute (H.hash s) m i path, σ)`. |
| `crReduction sig H d A` (def) | Keyed-CR adversary against `H`. Given `s`, samples `(pk, sk) ← sig.keygen` and runs `A` against the honest batch oracle. Finds the first signed batch whose root equals the recomputed root of the forgery and returns `extractCollision` on it. |
| `map_runWithSigningOracle_reductionMain` | Simulation: running `sigReduction` against `sig`'s signing oracle equals sampling `s` and running `A` against the batch oracle of `scheme`. Outputs agree, and the signed digests are exactly the roots of the signed batches, in order. |
| `collides_of_mem` | The bad event: if `m` is in no signed batch, the opening is well formed, and the recomputed root is the root of a signed batch, then `crReduction`'s pair is a collision. |
| **`advantage_le`** | **Main theorem (BEUF-CMA).** `BatchSignatureAlg.advantage A ≤ SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp (sigReduction sig H d A) + keyedCRAdvantage H (crReduction sig H d A)`. |
| `queryCount_reductionMain` | Query count of `sigReduction` (paper 2, `thm:beuf`). For every root key pair `(pk, sk)` and every batch forger, the number of signing queries that `sigReduction`'s program makes has the distribution of the number of batch queries that the forger makes against `scheme sig H d` under `((pk, s), sk)`, with `s ← H.keygen`; on each run the two are equal (via `map_runWithSigningOracle_reductionMain`). |
| `queryCount_sigReduction_le` | The same as a bound: if, for every hash key `s` in the support of `H.keygen`, every run of the forger makes at most `q` batch queries, then every run of `sigReduction` makes at most `q` signing queries. |

### Dual anchoring (`LeanRecords.DualAnchor`)

| Lean name | Statement |
|---|---|
| `both sig₁ sig₂` (def) | AND combiner on the same digests: keys and signatures are pairs, keys are sampled independently, and verification accepts iff both components verify. |
| `perfectlyComplete_both` | If `sig₁` and `sig₂` are perfectly complete (VCVio's notion, in `ProbComp`), so is `both sig₁ sig₂`. |
| `leftReduction`, `rightReduction` (defs) | A forger against `sig₁` (resp. `sig₂`) built from one against `both`: it samples the other scheme's keys, answers each signing query with one oracle query plus one local signature, and outputs its own component. |
| `unforgeableAdvantage_both_le_left` / `_right` | `Adv_EUF(both sig₁ sig₂, X) ≤ Adv_EUF(sig₁, leftReduction X)`, and likewise for `sig₂` with `rightReduction`. No loss. |
| `scheme sig₁ sig₂ H d` (abbrev) | Dual-anchored batch: `MerkleBatch.scheme (both sig₁ sig₂) H d`. Every per-message signature carries both root signatures. |
| **`perfectlyComplete_scheme`** | If `sig₁` and `sig₂` are perfectly complete, the dual-anchored batch scheme is perfectly complete (`BatchSignatureAlg.PerfectlyComplete`). The length fact is `MerkleBatch.length_of_mem_support_signBatch`, since `scheme` is an abbreviation. |
| **`advantage_le_left`** | `advantage A ≤ Adv_EUF(sig₁, leftReduction (sigReduction A)) + Adv_CR(H, crReduction A)`. |
| **`advantage_le_right`** | `advantage A ≤ Adv_EUF(sig₂, rightReduction (sigReduction A)) + Adv_CR(H, crReduction A)`. |

Here `sigReduction` and `crReduction` are `MerkleBatch.sigReduction (both sig₁ sig₂) H d` and `MerkleBatch.crReduction (both sig₁ sig₂) H d`. The collision reduction is the same for both bounds, so the CR term appears in both. Together the two bounds are equivalent to `Adv(A) ≤ min(Adv_EUF(sig₁, L(A)), Adv_EUF(sig₂, R(A))) + Adv_CR(H, C(A))`.

### Generic lemmas (`LeanRecords.LoggedRun`)

| Lean name | Statement |
|---|---|
| `instLawfulMonadLiftWriterTList` (instance) | Lifting `m` into `WriterT (List L) m` is a lawful monad lift. VCVio has only the monoid-log instance, and `QueryLog` is a list. This is a global instance once `LeanRecords` is imported. |
| `map_run_simulateQ_passthrough_eq` | Two logging handlers that agree on every query after projecting their logs to a common type give logged runs (with uniform coins passed through) that agree after the same projection. |

## Modelling choices

**Security notion: BEUF-CMA.** The game is a new batch game, not VCVio's `SignatureAlg.unforgeableExperiment`: its oracle signs lists, and a forgery is fresh when its message is in no queried batch. This matches BEUF-CMA of BSR. It is defined from scratch here and has not been validated against a vetted definition by a formal adequacy lemma (see "Not done"). The referee's scratch checks (non-vacuity, freshness, both anchors checked) are informal evidence that the game is neither trivially winnable nor unwinnable.

**Completeness.** `BatchSignatureAlg.PerfectlyComplete` is stated pointwise over the supports of key generation and batch signing: one signature per message, in batch order, each verifying with certainty. It is derived for `MerkleBatch.scheme` and `DualAnchor.scheme` from VCVio's `SignatureAlg.PerfectlyComplete` of the root scheme(s), at `ProbCompRuntime.probComp`. Completeness with error (VCVio's `SignatureAlg.Complete … δ`) is not treated.

**Adversary model: classical.** Adversaries, reductions and oracles are classical `OracleComp` programs. There are no quantum adversaries and no QROM.

**Hash model: keyed collision resistance in the standard model.** This is the same as VCVio's `HashAndSign`. The tree hash is a `KeyedHashFamily Kh (TreeInput M D) D`. The key `s` is sampled by key generation and is part of the public key, so the forger chooses its batches knowing `s`. The assumption is `keyedCRAdvantage` from `VCVio/CryptoFoundations/HardnessAssumptions/CollisionResistance.lean`: given `s`, output `x ≠ x'` with `H.hash s x = H.hash s x'`. There is no random oracle, and the adversary needs no hash oracle because it can compute `H.hash s` itself. Deployments with a fixed, unkeyed hash (paper 1: SHA3-256 nodes) correspond to `Kh = Unit`, where the theorem is a statement in Rogaway's "human-ignorance" sense: from any forger, `crReduction` is an explicit collision finder.

**How this differs from BSR's bound.** BSR prove BEUF-CMA for their construction from EUF-CMA of the inner scheme plus q_s times the SM-TCR advantage of a tweakable hash, against classical or quantum adversaries. We mechanise a different construction: deterministic, tag-separated leaves, untweaked nodes, padding leaves on their own domain, a fixed depth, an inner signature on the root alone, and a hash key in the public key. For it we prove BEUF-CMA from EUF-CMA of the root scheme plus the keyed collision-resistance advantage of an explicit collision finder, against classical adversaries. Our bound has no q_s factor because a collision finder need not guess a target. The price is the stronger assumption: collision resistance rather than multi-target target collision resistance, generically about 2^{n/2} rather than about 2^n divided by the number of targets. Neither theorem implies the other, and we do not claim to improve BSR's bound. Our construction does not aim at BSR's privacy notion (wBATCH-PRIV).

**Domain separation and encoding.** `TreeInput` is an inductive type, so the three tags are distinct by construction and `node l r` determines `(l, r)`. This models an injective byte encoding: `0x00 ‖ m`, `0x01 ‖ l ‖ r` with fixed-length digests, and `0x02 ‖ i` with an encoding of the index that is injective on ℕ (for example variable-length and self-delimiting; a fixed-length index cannot encode every `i : ℕ`, although the extractor only ever outputs `pad i` with `i < 2 ^ d`). Each hash input is a whole string, so injectivity suffices and prefix-freeness is not needed. Cross-role disjointness, which the inductive type gives for free, is a stronger modelling step than VCVio's `MerkleTreeHashing.QueryEncoding`, where role ranges may overlap. A collision on `TreeInput` is a collision of the byte-level hash under such an encoding. That encoding step is not formalised; VCVio's `MerkleTree/Hashing/Encoding.lean` treats encoding collisions as a separate case.

**Padding.** The depth `d` is fixed and public, so the tree shape is fixed; this replaces BSR's signing of `N`. The depth is a scheme parameter: it is neither bound in the key nor signed with the root, so a deployment must fix `d` per key (or sign it with the root). Every batch fills `2 ^ d` leaves. Leaves `i ≥ B.length` are `H(pad i)`, a hash output on its own domain. A forgery that opens a message at a padding position therefore gives the collision `(pad i, leaf m)`, never a preimage. Empty batches are allowed: they sign the root of an all-padding tree and return no per-message signatures, so that root signature is withheld from the adversary. Duplicate messages in a batch are allowed.

**Index binding.** A per-message signature carries the index `i`. Verification reads the left/right choice at each level from the bits of `i` (VCVio's `PerfectMerkleTree.climb`), and requires `path.length = d` and `i < 2 ^ d`; without the range check the index field would be malleable. `extractCollision_isCollision_of_ne` is the resulting position-binding property: an opening at index `i` of any message other than the one honestly at position `i` yields a collision. The *game* is message-level, however. A forgery on a message that appears in some batch, at whatever index, does not count. So re-presenting a signed record at another index is outside `advantage_le`. A position-level game would follow from the same lemma but is not stated.

**What the adversary queries.** Uniform coins (`unifSpec`) and the batch-signing oracle. It makes adaptive queries, as many as it likes; each query is any list of at most `2 ^ d` messages; it sees every per-message signature of every batch. It wins with a valid `(m, σ)` where `m` occurs in no submitted batch.

**Resource accounting.** As in VCVio, adversary types carry no resource bound; the theorems bound the advantage of named reductions instead. One query count is proved: `sigReduction` makes exactly one root-signing query per batch query (`queryCount_reductionMain`; as a bound, `queryCount_sigReduction_le`). No theorem states the running time of any reduction or the query counts of `crReduction`, `leftReduction` and `rightReduction`, and composing with a query-bounded root-scheme bound (for example VCVio's SLH-DSA, stated under a query bound, or an LMS anchor with a 2^h signature budget) is not mechanised. By inspection only: the overhead of `sigReduction` is the honest batch signer's tree work (O(2^d) hash evaluations per query) plus one `H.keygen`; `crReduction` runs `sig.keygen`, the honest batch signer on every query, one tree root per logged batch and one extraction; `leftReduction` and `rightReduction` run one key generation of the other scheme and, per signing query, one oracle query plus one local signature.

**Root scheme in `ProbComp`.** `sig` is a `SignatureAlg ProbComp …`, a stateless standard-model scheme, as in `HashAndSign`. VCVio's SLH-DSA and ML-DSA bounds live in random-oracle runtimes (`OracleComp (unifSpec + hashSpec)` with `ProbCompRuntime.rom`), so they do not plug in directly. Stateful schemes (LMS, XMSS) are outside the model; for them the on-paper argument also needs the number of signed batches to stay below the anchor's signature budget. Generalising the construction to an ambient oracle spec, and to stateful signers, is future work.

**Verification order.** `scheme.verify` always runs `sig.verify` and then ANDs the result with the well-formedness check. This is semantically the short-circuit check, written so that the experiment has the shape VCVio's `evalDist_bind_and_le_add_of_not_bad` expects.

**Dual anchoring.** Verification requires *both* root signatures. A verifier that accepts either one alone falls back to the weaker scheme. The combiner is separable (each component is a valid stand-alone signature on the root), and it gives EUF-CMA, not SUF-CMA (see Janneck, ePrint 2025/1844); the batch scheme is likewise EUF-style, so records are only as non-malleable as the root signatures and deduplication must key on signed content, not signature bytes. The two bounds are stated separately, one per anchor, each with its own named reduction and each with the keyed-CR term. "Secure if either" means exactly: unforgeable (BEUF-CMA, classical adversaries) if either root scheme is EUF-CMA **and** the tree hash is keyed collision resistant.

**Privacy.** None. Leaves are deterministic, and every per-message signature carries sibling hashes, including the raw leaf hash of a neighbouring message. For low-entropy records a neighbour's content can be confirmed or brute-forced from another record's signature. The mechanised scheme gives unforgeability only. Randomising the leaves, as BSR do, would not change the unforgeability proof.

## Differences from paper 1

**`DualAnchorP1.lean` follows paper 1's LC-D1 construction** (leaf `i` hashes `(i, m_i)`; padding leaves hash padding inputs from a domain disjoint from message leaves; both root schemes sign `M_ρ = enc(LC-D1, batch identifier, ρ)`; a record carries its batch identifier, index, path and both root signatures; the verifier rejects paths of length ≠ d and indices ≥ 2^d; record-level freshness). Its remaining differences from the paper are:

| | Paper 1, `prop:dual` | `DualAnchorP1.lean` |
|---|---|---|
| Batch identifiers | Chosen by the adversary, may be reused (as corrected on 9 December) | Same |
| Freshness | The record appears in no signed batch | Main game: in no batch signed under the record's own identifier (stronger); the paper's literal game is `prop_dual_record` |
| Domain separation | Leaf, padding and interior inputs separated | Only same-role injectivity is assumed (`RoleInjective`), which is weaker; full injectivity is `prop_dual_injective` |
| Tree hash | Unkeyed, explicit collision finder (Rogaway) | Same (VCVio's unkeyed `crAdvantage`) |
| Batch size | 1 ≤ n ≤ 2^d | 0 ≤ n ≤ 2^d; an empty batch's root signature is not returned, which gives the adversary nothing the paper's game would |
| Indexing | 1-based (`m_1, …, m_n`) | 0-based |
| Anchor scheme | SLH-DSA or LMS | Any stateless `SignatureAlg ProbComp`; LMS cannot be expressed |
| First root scheme | LC-H1, with the bound of `thm:composite` chained in | Abstract in `prop_dual`; the LC-H1 composite of `Composite.lean`, chained with `thm:composite`, in `prop_dual_second`, `prop_dual_composite` and `prop_dual_lcH1` |
| Adversaries | Classical in the machine-checked version | Classical |

**The simpler construction of `MerkleBatch`/`DualAnchor`** (paper 2, result 1) differs from paper 1's LC-D1 as follows, and is not cited for `prop:dual`:

| | Paper 1, `prop:dual` | `MerkleBatch` / `DualAnchor` |
|---|---|---|
| Leaf input | Leaf `i` hashes `(i, m_i)` | `leaf m`, with no index |
| What the root schemes sign | `M_ρ`, an injective encoding of the suite label LC-D1, a batch identifier and the root `ρ` | The root alone; no label, no batch identifier |
| Freshness in the game | Record level: a fresh `(i*, m*)` that appears in no signed batch, so a signed message re-presented at another index is a forgery | Message level: a fresh `m*`, in no signed batch at any index |
| Tree hash | Unkeyed (Rogaway) | Keyed collision resistance, key in the public key |
| Anchor scheme | SLH-DSA or LMS (stateful) | Any stateless `SignatureAlg ProbComp`; LMS cannot be expressed |
| First root scheme | The LC-H1 composite | Any stateless `SignatureAlg ProbComp` |
| Adversaries | Classical in the machine-checked version | Classical |

## Closest mechanised work

To our knowledge no mechanised batch signature proof exists; a prior-art sweep (8 December 2026), web searches, and an inspection on 9 December 2026 of all 60 open VCVio pull requests and the 97 most recently closed ones found none. Distinguish this work from: Firsov, Buldas, Truu and Laanoja, "Verified Security of BLT Signature Scheme" (CPP 2020, ePrint 2020/028), EasyCrypt proofs for a server-assisted signature built on hash-tree timestamping, with an idealised timestamping repository that stores one value per round; hash-tree aggregation of many requests under one root is not mechanised there (left as future work; checked against the authors' pre-print in `../research/reviews/paper2-full-referee.md`); the EasyCrypt proofs of XMSS and SPHINCS+ (Merkle trees over one-time keys); Zain, ePrint 2026/1086 (a mechanised hybrid of two Fiat-Shamir signatures, secure if either component is); and VCVio's `HashAndSign.unforgeableAdvantage_le`, the `d = 0` skeleton this proof follows step for step. The new content here is the batch game, the simulation lemma for the batch handler, the padding treatment, a generic AND combiner for `SignatureAlg`, completeness, and the composition.

## What is reused from VCVio

- The proof skeleton of `HashAndSign.unforgeableAdvantage_le`: a common run (`forgeryRun`), the event split `OracleComp.evalDist_bind_and_le_add_of_not_bad`, and key-generation reordering with `OracleComp.evalDist_bind_bind_swap`.
- Merkle trees and collision extraction: `PerfectMerkleTree.merkleRoot`, `authPath`, `climb`, `climb_authPath`, `findCollision`, `findCollision_sound` and `findCollision_oriented` (`VCVio/CryptoFoundations/MerkleTree/Addressed/NatIndexed.lean`).
- Handler plumbing: `QueryImpl.simulateQ_compose`, `QueryImpl.passthrough_add_compose_addLift`, `QueryImpl.run_simulateQ_map_log` and `QueryImpl.run_simulateQ_passthrough_add_liftM`.
- Games and assumptions: `SignatureAlg.unforgeableAdvantage`, `SignatureAlg.PerfectlyComplete` and `CollisionResistance.keyedCRAdvantage`.
- Probability-one events: `evalDist_apply_setOf_eq_one_iff_forall_mem_support`.

## Version pins

| Item | Pin |
|---|---|
| `lean-toolchain` | `leanprover/lean4:v4.36.0` (the same as VCVio's `lean-toolchain` at the pinned commit) |
| VCVio | `3bfc878317f0c86d485914776f66ea20d9904870` (required by exact SHA in `lakefile.toml`) |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (tag `v4.36.0`), inherited from VCVio; not required directly |
| PolyFun | `46d8702fe873ca305fd6a8a0fe6d2488064e06a2` (via VCVio) |
| QuantumFoundations | `5ecbeec205ce3e9e4a5b7cb900c181884856ba19` (via VCVio) |
| cslib | `22b39634cb3dc80d829683ad1f65c5680b722309` (`v4.36.0`, via VCVio) |
| batteries / aesop / Qq / proofwidgets / plausible / importGraph / LeanSearchClient / Cli | as recorded in `lake-manifest.json` |

## How to build

```bash
export PATH=$HOME/.elan/bin:$PATH
cd lean-records
lake update            # only if lake-manifest.json is missing; it also fetches the Mathlib cache
lake exe cache get     # Mathlib .olean files (VCVio has no prebuilt cache)
lake build --wfail     # builds the VCVio import closure from source, then LeanRecords
python3 scripts/check_axioms.py
```

Measured in the cloud workspace (2 CPUs, 7 GB RAM; another agent's Lean build was running on the same machine when the first build started):

| Step | Time |
|---|---|
| `lake update`, including the Mathlib cache download | 2 min 24 s |
| First `lake build` of the VCVio closure: 192 modules from source (69 VCVio, 58 PolyFun, 36 ToMathlib, 29 Cslib/ToCslib) plus `LeanRecords.Deps`; Mathlib from cache | 270 s |
| Rebuild of the `LeanRecords` modules alone, when the library had its first six modules | about 17 s |

No step was killed for lack of memory. Peak memory was not measured.

## Axiom check

`scripts/check_axioms.py` is `lean-batching/scripts/check_axioms.py` with only the source folder names changed to `LeanRecords`. It rejects `sorry`, `admit`, `native_decide` and `axiom` declarations in `LeanRecords/`, then runs `lake env lean scripts/PrintAxioms.lean`. It requires every printed declaration to depend only on `propext`, `Classical.choice` and `Quot.sound`, and ends with `check_axioms: OK, N theorems use only [...]`, where N counts the `#print axioms` lines: 496 at the time of writing (see "Status by file" for the split). Of the 492 listed declarations of this project, 491 are theorems or lemmas and one is the instance `instLawfulMonadLiftWriterTList`. Every theorem and lemma of `Composite.lean`, `CompositeSanity.lean`, `DualAnchorP1.lean`, `Rfc10073/` and `Renewal/` is listed. Nine helper lemmas of the paper 2 result 1 files are not: `BatchSignatureAlg.signedIn_eq_false_iff`, `MerkleTree.authPath_length`, `MerkleTree.leafInput_ne_leaf_of_not_mem`, `MerkleBatch.length_records`, and `DualAnchor.wasQueried_map_proj₁`, `wasQueried_map_proj₂`, `experiment_both_eq`, `experiment_left_eq`, `evalDist_experiment_right_eq`. They are not marked `private`; the source scan and `lake build --wfail` cover them like every other declaration. The 4 VCVio theorems use only the standard axioms too: no VCVio theorem in the dependency chain adds an axiom.

The full output is not reproduced here, because it changes with every new theorem; CI prints it on every run. The referee runs of 9 December found only the standard axioms (for example 134 lines, all standard, in `composite-referee.md` §0, when the script ended with `Composite.lean`).

## Not done

These limitations should be carried into the paper's limitations section.

- SUF-CMA for the batch scheme. The dual anchor would not give SUF-CMA in any case.
- A position-level (record-level) game, in which re-presenting a signed record at another index counts as a forgery. The deterministic lemma `extractCollision_isCollision_of_ne` is in place.
- BSR's SM-TCR bound with the `q_s` loss, and a random-oracle variant.
- The byte-level encoding step, from CR of a byte hash to CR on `TreeInput`.
- Instantiation with VCVio's random-oracle-model SLH-DSA and ML-DSA bounds. This needs the construction generalised from `ProbComp` to an ambient oracle spec.
- Privacy (BSR's wBATCH-PRIV).
- Quantum adversaries: no theorem covers quantum adversaries or the QROM. The results are for classical adversaries only, so they do not by themselves support a post-quantum argument for dual anchoring.
- Stateful root schemes (LMS, XMSS) and the anchor's signature budget (number of batches below 2^h).
- Running-time bounds for `sigReduction`, `crReduction`, `leftReduction` and `rightReduction`, and query-count bounds for the last three (for example via VCVio's `IsTotalQueryBound.simulateQ_of_step` and `IsQueryBound.simulateQ_run_of_step`). The query count of `sigReduction` is `queryCount_sigReduction_le`; the other resource statements above are by inspection.
- For the `MerkleBatch`/`DualAnchor` construction: alignment with paper 1's LC-D1. (Paper 1's `prop:dual` itself, both sentences, is in `DualAnchorP1.lean`.)
- An adequacy check of the BEUF-CMA game against a vetted definition: for example, that signing each message separately with a `SignatureAlg` gives batch advantage at most the EUF-CMA advantage of a forwarding reduction, or that `MerkleBatch.scheme sig H 0` is `HashAndSign` up to the record wrapper.
- Binding the depth `d` to the key or the signed data; the theorem covers one fixed depth per key.
- Completeness with error (only perfect completeness is defined for batch schemes). (Paper 1's `prop:suf` (b) and (c) in `Composite.lean` do have versions with VCVio's `SignatureAlg.Complete … δ`.)
