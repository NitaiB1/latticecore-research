# Referee report: `lean-records/LeanRecords/Renewal/*.lean` (paper 2, result 3: R3a and R3b)

Referee: ref6, independent and adversarial, 9 December 2026. I did not write these files. No library file, paper file, script, README or spec was edited. I ran no git commands that change state. The only files I created are this report and the scratch files `lean-records/drafts/scratch_ref6.lean` and `lean-records/drafts/scratch_ref6_hash.lean`.

**Under review.** `Renewal/{Cut, Model, Extract, Reduction, Main, NonVacuity, HashModel, HashMain}.lean` (3,012 lines). They claim paper 2's result 3:

- **R3a** `Renewal.advantage_le`: renewal-chain soundness with per-scheme break times, after Geihs's thesis (2018), Theorem 4.2.
- **R3b** `Renewal.Hashed.hadvantage_le`: the same with hash renewal under keyed collision resistance.

I checked them against `research/specs/result3-renewal-spec.md`, mainly §1 (the source model) and §4 (the Lean design). I also checked Geihs's wording of Construction 4.1, Definition 4.3 and Theorem 4.2 in the InspireHEP mirror of the thesis that the spec cites.

**Short verdict.** Both headline theorems are correct, use only the standard axioms, and say what the spec says.

- **R3a** matches the spec clause by clause. It is non-vacuous in every sense I could test:
  - the game can be won;
  - the clock moves;
  - the break oracle bites;
  - the policy hypothesis is satisfiable and load-bearing;
  - each `B_i` is cut at `b_i`, never touches scheme `i`'s break oracle, and its term is VCVio's own EUF-CMA advantage.
- **R3b** is a correct bound in a model with a documented interface deviation (D8). It ships without the companion theorems that make R3a convincing.

There are **no blockers**. Five should-fix items remain:

- R3b's companions are missing (S1).
- The verifier is stricter than a literal reading of Geihs, and the model docstring does not list this (S2).
- Two docstring overreaches in `NonVacuity.lean` (S3).
- The D8 wording the paper must carry (S4).
- Claim hygiene for the paper and README (S5).

Severity scale (same as the other reports in this folder):

- **blocker**: a claim built on the files would be false or materially misleading.
- **should-fix**: a referee at a crypto or formal-methods venue would object.
- **nit**: polish.
- **info**: a scope note with nothing to fix.

---

## 0. What I reproduced

- `leancheck lean-records LeanRecords/Renewal/<F>.lean` for each of the eight files, from source, one at a time. All exit 0 with **no errors and no warnings**: Cut 4 s, Model 6 s, Extract 7 s, Reduction 17 s, Main 13 s, NonVacuity 10 s, HashModel 29 s, HashMain 46 s. All oleans (02:54) are newer than their sources (01:56 to 02:44).
- Forbidden tokens: `grep -E 'sorry|admit|native_decide|axiom|implemented_by|unsafe|opaque'` and `set_option` find nothing in `Renewal/`.
- `scripts/PrintAxioms.lean` lists the Renewal names, including `advantage_le`, `honest_chainOK`, `honest_verifies`, `advantage_backdate_eq_one`, `reduction_eq_of_cut_eq`, `reduction_isQueryBoundP`, `Hashed.hreduction_eq_of_cut_eq`, `Hashed.hcrReduction_eq_of_cut_eq` and `Hashed.hadvantage_le`.
- **`#print axioms`**, from `drafts/scratch_ref6.lean`, which checks with 0 errors:
  - `[propext, Classical.choice, Quot.sound]`: `advantage_le`, `Hashed.hadvantage_le`, `honest_chainOK`, `honest_verifies`, `advantage_backdate_eq_one`, `reduction_isQueryBoundP`, `reduction_view_eq`, `exists_forgeryVisible_of_wins`, `prEvent_full_le_cut`, `Hashed.exists_bad_of_wins`, `prEvent_run_le_cutWhen`;
  - `[propext, Quot.sound]`: `Hashed.hreduction_eq_of_cut_eq`, `Hashed.hcrReduction_eq_of_cut_eq`;
  - `reduction_eq_of_cut_eq`: the standard three.

  No `sorryAx` anywhere.
- **Toy instances.** Every lemma below depends only on the standard axioms.

  `drafts/scratch_ref6.lean` uses one service, window `[0, 5)`, with the forgeable "signature = `true`" scheme:
  1. `honest_verifies` instantiated for a **one-renewal** schedule `[(0,1), (0,4)]` (a stamp, then one renewal), verifying at `tver = 4` with probability 1. So the hypotheses of C1 are jointly satisfiable.
  2. `toy_forge_one`: under the **conservative** policy `pol = brk`, an adversary that makes no queries and outputs a one-link chain wins with probability **1**. So the game is winnable when the scheme is insecure, and the left side of `advantage_le` is not trivially 0.
  3. Hence, by `advantage_le`, `1 ≤ Adv^EUF(B_0)`: the reduction really captures the forgery.
  4. `backdate_conservative_zero` (generic): the backdating adversary has advantage 0 once `pol i ≤ brk i`.
  5. `reduction_backdate_eq_idle` (generic): `B_i` for the backdating adversary, which breaks scheme `i`, *is* `B_i` for an adversary that only moves the clock to `b_i`. This is N1 in action: `B_i` never runs the break.
  6. `toy_late_reduction_zero` and `hpol_needed`: in the toy, the late-policy backdater has advantage 1 while every `B_i` has advantage 0. **So `pol ≤ brk` is load-bearing**: the conclusion of `advantage_le` is false without it.
  7. The verifier rejects a chain whose second link is dated before its first, although every link verifies and every "next time" lies in its service's window (see S2).

  `drafts/scratch_ref6_hash.lean` uses one service, window `[0, 10)`; one constant hash with `c = 5`; and data `Bool`:
  8. `late_wins`: the adversary stamps `false` at time 0, moves the clock to the hash break time 5, then claims `true` existed at 0 by reusing the token. Under a conservative signature policy and the late hash policy `hpol = 6`, it wins with probability **1**. `late_conservative`: with `hpol = 5` it wins with probability 0.
  9. `late_euf_zero`: `Adv^EUF(B_0) = 0`, because the only token is honest. `late_cr_zero`: `Adv^CR(C_0) = 0`, because `C_0` is cut at 5, before the claim is shown, and so sees no collision.
  10. `hhpol_needed`: **`hpol ≤ hbrk` is load-bearing**: the conclusion of `hadvantage_le` is false without it. This also confirms that `C_h` is genuinely cut at `c_h`.
  11. Also from `scratch_ref6.lean`: the hashed verifier `HChainOK` is satisfiable (`decide`), and `hadvantage_le` instantiates with `m = 1`.

## 1. Findings

| # | Sev. | Where | Finding | Fix |
|---|---|---|---|---|
| S1 | should-fix | `HashMain.lean` (scope note), `NonVacuity.lean` | **R3b has no companion theorems**: no completeness (honest hashed chains verify), no late-*signature*-policy attack, no late-*hash*-policy attack and no query budget (N2) for `hreduction`. The scope note in `HashMain` admits this. The project rules require the model to be shown satisfiable. My toy checks 8–11 show that the hashed verifier is satisfiable and that `hhpol` is load-bearing, but only in one instance. | Port C1, C2 and N2 to the hashed game. Add a generic hash-sharpness lemma, by analogy with the toy: if `hbrk h < hpol h`, there is a service `i` with `start i < hbrk h < pol i ≤ brk i`, its scheme is perfectly complete, and each hash key gives `(d', [])` a second preimage under `H_h`. Then the adversary that stamps `(d', [])` before `c_h` and outputs the second preimage at `tver = c_h` wins with probability 1. Until then the paper must not claim policy sharpness or completeness for hash renewal. |
| S2 | should-fix | `Model.lean` `LinkOK` (also `HashModel.lean` `HLinkOK`); Model docstring "Deviations" | **The verifier is stricter than a literal reading of Geihs.** Construction 4.1 checks only that τ_j is valid "at time t_{j+1}" under the trust anchor. The thesis gives no inequality on the token's own time; ordering appears only in Def. 4.2, for honest chains. `LinkOK` additionally requires `start ≤ t_j` (instead of `start ≤ t_{j+1}`) and `t_j ≤ t_{j+1}`. So the formal win event is **not** a superset of Geihs's on this point (toy check 7). The Model docstring lists two deviations that "only enlarge the win event", but not this one, which goes the other way. It is harmless, since any sane verifier enforces both checks, and it matches spec §4.3's sketch exactly. The bound should still hold with only `start ≤ nextTime < pol`. For the unlogged link j* chosen in L1, if it is not last, its next time is the time of a logged entry, which is at most the final clock and hence at most `tver`. This is argued, not mechanised. | Either relax `LinkOK`/`HLinkOK` to `start ≤ nextTime ∧ nextTime < pol`, which strengthens the theorem (L1 then needs the invariant "log times ≤ now"), or list the extra checks among the documented deviations and say in the paper that the verifier enforces non-decreasing link times and token time ≥ service start. |
| S3 | should-fix | `NonVacuity.lean` module docstring | Two overreaches. (i) "the win condition is not empty for reasons of syntax alone": C1 shows that `ChainOK` is satisfiable, but an honest chain never satisfies `Wins`, because freshness fails. That the win event can be reached is my toy check 2, not in the library. (ii) "the hypothesis `pol ≤ brk` … cannot be dropped": C2 shows only that the left side is 1. Dropping a hypothesis also needs the right side below 1. The library has no lemma about `B_i(backdate)`; my checks 5–6 supply one. | Soften both sentences, or add to the library (a) a "forgeable scheme ⇒ advantage 1 under conservative policy" lemma and (b) `reduction E i (backdate E i d)` = the reduction of an idle adversary (generic, a few lines; see `Ref6.reduction_backdate_eq_idle`). |
| S4 | should-fix | Paper (R3b), wording for D8 | D8 is documented in `HashModel.lean` and `HashMain.lean`. It matters, though: in the model **the stamp query carries the preimage**, so a requester commits to what it hashes at stamping time. Standard-model keyed CR can then serve. With digest-only requests (RFC 3161; PST's `Timestamp(i, H, h)`), an adversary can stamp a digest and find a preimage later. That attack is not a collision, and the theorem says nothing about it. | Paper text: see §4 below. |
| S5 | should-fix | Paper / `research/paper2-plan.md` / `lean-records/README.md` | Claim hygiene. (i) The plan labels result 3 "Renewal-chain soundness (RFC 4998 style)". R3c (the RFC 4998 instance) is not mechanised, and R3b follows PST Construction 1 (re-hash `(d, P)` under a fresh hash), not RFC 4998 hash-tree renewal over digests. (ii) The spec's "safe claim" says "soundness holds *exactly* when the verifier's break-time policy is conservative". This holds per service only under C2's side conditions (`start i ≤ brk i`, scheme `i` perfectly complete), and only for the signature policy (S1). (iii) `lean-records/README.md` does not mention Renewal at all. | Say "TS-LTIS / PST-style renewal chains (signature renewal; hash renewal with preimage-carrying requests)", not "RFC 4998". Phrase sharpness as C2 states it. Add a README section. |
| N1 | nit | `NonVacuity.lean` C1 | `honest_chainOK` assumes **every** scheme is perfectly complete, though only the scheduled ones need it. VCVio's `PerfectlyComplete` may also fail for faithful finite models of some real schemes (cf. `composite-referee.md` S1). C1 is only a sanity theorem. | Optional: assume completeness only for the schemes in the schedule. |
| N2 | nit | `Main.lean` | L0 (`chainOK_start_le`) is folded into L1. The file layout differs from spec §4.3 (`Game/Complete/Attack` became `Model/NonVacuity`). | None needed. |
| I1 | info | `HashModel.lean` | Hashes have a break time but no start time, so a chain may use a hash "before it exists". This only enlarges the win event. The CR sum runs over all `m` hashes, not only those usable by `tver`. `[NeZero m]` excludes `m = 0`, which R3a covers. | None. |
| I2 | info | `Model.lean` | Stamp requests are structured payloads `D × List Token`, and the scheme's message type is `Msg = ℕ × Payload`. An instantiation over bytes needs an injective payload encoding (D6, D14). A byte-level TSA that also signs strings outside the image is not modelled. Its extra signatures would be forwarded by `B_i` to a byte-level EUF-CMA oracle (not mechanised). | One sentence in the paper next to D6/D14. |
| I3 | info | all | Classical adversaries only. No cost model: "B_i's work is A's pre-b_i work plus simulation" is a meta-level reading, which `Reduction.lean`'s header says. No time-bounded security theorem; no PQ claim. Lean docstrings do not overclaim on these points. | Keep D1/D2 wording in the paper. |

## 2. The brief's questions

**(1) Does the game match the spec and Geihs's model?** Yes, apart from S2.

- **Time:** ℕ, starting at 0. `clock t` sets `now := max now t` (thesis §3.2, "only if t > time"). Jumps are allowed, and stamps may share a time.
- **Windows:** `stamp (i, x)` answers iff `start i ≤ now < brk i`, signs `(now, x)` and logs `(i, now, x)`. This is the thesis's `Timestamp(i, x)` with `[t1, t2] = [s_i, b_i − 1]`.
- **Break:** `break i` returns `sk_i` iff `brk i ≤ now`. This is `CompromiseTSA` ("validity period over").
- **Chains:** link j must sign `(t_j, (d, P.take j))`, i.e. τ_j covers `d ‖ τ_1 … τ_{j−1}`. The first link's time is `t`. Each next time (or `tver`) is `< pol svc_j`. The policy generalises the trust anchor, with `pol = brk` being Geihs.
- **Win:** `now ≤ tver ∧ ChainOK ∧` no log entry `(·, t, (d, []))`. This is Def. 4.3's "Verify = 1 and no service was queried with d at time t".

The win event is larger than Geihs's in two documented respects (answered-only log; `now ≤ tver` rather than `= tver`). In one undocumented respect it is smaller (S2: the verifier enforces `start ≤ t_j ≤ t_{j+1}`).

**(2) Is the bound meaningful?** Yes.

- `B_i = reduction E i A` runs `cutWhen (stopAt (brk i)) (A.main …)`: A runs only up to its first `clock t` with `t ≥ b_i`. That query is never answered, and nothing after it is executed.
- N1 (`reduction_eq_of_cut_eq`) makes "depends only on the pre-b_i prefix" a theorem. Toy check 5 shows it on an adversary that breaks scheme i.
- `redImpl` never returns `sk_i`. Before the cut the real game does not either (`gameImpl_eq_game'Impl`).
- N2 (`reduction_isQueryBoundP`): `B_i`'s signing queries are at most the cut adversary's `stamp (i, ·)` *requests*.
- Each term is VCVio's `SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp` (keygen, signing oracle with a log, `verify ∧ ¬wasQueried`). `B_i` outputs only messages absent from the game's service-i log, which contains its signing log (`flatImpl_run_sigLogged`), so it cannot "win" by a bookkeeping glitch.
- **Trivial-truth checks:**
  - The game can be won under a conservative policy (toy 2).
  - The clock advances and the break oracle bites (`advantage_backdate_eq_one`; toy 6).
  - Keys drawn at time 0 do not defuse breaks: the key is released at `b_i` and used.
  - `pol ≤ brk` is satisfiable (`pol = brk`) and necessary (toy 6).
  - `honest_verifies` is a genuine completeness statement (thesis Def. 4.2 / Thm 4.1). It is phrased with `ChainOK`, not `Wins`, as it must be.
  - `advantage_backdate_eq_one` is exactly spec C2, with t_ver = b_i and claimed time s_i.

**(3) R3b.**

- D8 is documented in `HashModel.lean` and `HashMain.lean`. For the paper text see §4.
- The keyed-CR reductions are cut at the hash's break time: `hcrReduction` runs `cutWhen (hstopAt (hbrk h))`, with N1 `hcrReduction_eq_of_cut_eq`. Toy 9–10 shows the cut matters: a claim shown after `c_h` is invisible to `C_h`.
- The extraction (`exists_bad_of_wins`) is spec §4.6's three-case argument. The forgery case asks that the message was never signed. The collision case pairs a payload stamped under `h` before `c_h` with a visible prefix.
- Completeness, late-policy and query-budget companions are **missing** (S1).

**(4) Overclaims.** None in the Lean docstrings beyond S3. RFC 4998 is not mechanised and must not be claimed (S5). Classical only and no running times are stated (I3).

**(5) `#print axioms`.** Clean; see §0.

## 3. Clause by clause against the spec

| Spec item | Lean | Relation |
|---|---|---|
| §1.2 / §4.1 time, `clock` | `envGen` clock branch | Equivalent |
| §1.4 `Timestamp(i,x)` on [s_i, b_i), signs (t_cur, x) | `envGen` stamp branch; `GState.log` | Equivalent (answered stamps logged) |
| §1.4 `CompromiseTSA(i)` | `envGen` break branch | Equivalent (`brk i ≤ now`) |
| §4.1 keys at time 0, uniform types, `DetSig` | `keygenAll`, `pubs`, `DetSig` | As spec (D3, D4, D14) |
| §1.5 / §4.3 `chainOK` | `ChainOK`, `LinkOK`, `nextTime`, `linkMsg` | Equal to the spec sketch; stricter than literal Geihs (S2) |
| §1.7 / §4.3 experiment and win | `Wins`, `experiment`, `advantage` | Equal to the spec; larger than Geihs except S2 |
| §1.8 / §4.4 Thm 4.2, sum over `start i ≤ tver` | `advantage_le` | Exact match of the spec's statement (`[Inhabited D] [Inhabited S]` added, documented) |
| §4.2 N1 prefix-only | `reduction_eq_of_cut_eq` | Equivalent |
| §4.2 N2 query budget | `reduction_isQueryBoundP` | Equivalent (counts requests, so it is slightly stronger) |
| §4.2 N3 / §4.8 C2 | `advantage_backdate_eq_one` | Equivalent (hypotheses `brk i < pol i`, `start i ≤ brk i`, scheme i perfectly complete) |
| §4.8 C1 | `honest_chainOK`, `honest_verifies` | Equivalent (all schemes perfectly complete, N1) |
| §4.5 L1 extraction (G2, last unlogged link) | `exists_forgeryVisible_of_wins` | Equivalent |
| §4.5 L2 union bound | `prEvent_exists_finset_le` in `advantage_le` | Equivalent |
| §4.5 L3 / L4 cut lemma and post-cut invariant | `prEvent_run_le_cutWhen`, `AfterCut`, `prEvent_full_le_cut` | Equivalent |
| §4.5 L5 simulation | `flatImpl_run_proj`, `reduction_view_eq`, `flatImpl_run_sigLogged` | Equivalent (`0 < brk i`; the `brk i = 0` case is handled separately) |
| §4.5 L6 key resampling | `sampleAll_update_evalDistEq` | Equivalent |
| §4.5 L7 | `prEvent_cut_le_unforgeableAdvantage` | Equivalent (an inequality, as the spec says) |
| §4.6 R3b game (alg, digest, `(time, alg, digest)` signed, `stamp (i,h,x)`, `hpol`) | `HToken`, `HMsg`, `henvGen`, `HLinkOK`, `HWins` | Equivalent (D8 documented; S2 applies too) |
| §4.6 three-case extraction | `Hashed.exists_bad_of_wins` | Equivalent |
| §4.6 theorem | `Hashed.hadvantage_le` | Exact match (`[NeZero m] [Inhabited D] [Inhabited Dg] [Inhabited S]` added) |
| §4.6 `crReduction`, cut at `c_h` | `hcrReduction`, `hprEvent_full_le_cut_cr`, `hcrReduction_eq_of_cut_eq` | Equivalent |
| §4.8 C1 / C2 / N2 for R3b | — | **Missing** (S1) |
| §4.7 R3c (RFC 4998) | — | Not attempted; must not be claimed (S5) |
| §4.8 C3 (optional ideal-world corollary) | — | Not attempted (optional) |
| §4.9 conventions | named reductions, `ℝ≥0∞`, `PrintAxioms.lean` | Met |
| §5 D1–D14 | Model / Reduction / HashModel / HashMain docstrings | All documented except the S2 refinement |

## 4. Wording the paper must carry for R3b (D8, D9, D11)

> In the hash-renewal game a stamp request carries the payload $x$ itself, and the service computes the digest $H_h(x)$; the requester thus commits at stamping time to what it hashes. RFC 3161 time-stamping authorities, and the `Timestamp(i, H, h)` oracle of Geihs, Demirel and Buchmann (PST 2016), receive only a digest. Our theorem does not cover an adversary that has a digest stamped and finds a matching preimage later. Bounding that adversary needs a random-oracle argument (PST 2016) or preimage awareness (Buldas, Geihs and Buchmann, ProvSec 2017), which we do not mechanise. The hash term is the keyed collision-resistance advantage of an explicit finder $C_h$ that runs only the part of the adversary before the hash's break time $c_h$. For unkeyed SHA-2/SHA-3 it is read in Rogaway's human-ignorance sense. "Existence" means datedness relative to the services' logs of submitted payloads, not the adversary's knowledge of $d$.

Do not claim RFC 3161 or RFC 4998 coverage. The model fits a notary-style service that hashes on the requester's behalf, as in the modified ERS of C2SI 2015.

## 5. Verdict

**R3a: accept.** It is a faithful, non-vacuous, concrete-security mechanisation of Geihs's Theorem 4.2. Fix S2 (document, or relax the verifier), S3 and S5.

**R3b: accept the bound, subject to S4's wording.** Do not claim completeness or hash-policy sharpness for R3b until S1's companions are in the library. The toy in `drafts/scratch_ref6_hash.lean` shows that the generic hash-sharpness lemma is true and is a template for it.

No blockers.
