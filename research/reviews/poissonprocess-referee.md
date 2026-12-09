# Referee report (ref8): `PoissonProcess.lean` (prop:timer for Exp(λ) arrivals)

Referee: ref8, independent and adversarial, 9 December 2026. I did not write the file and edited no library file.

Scope: `lean-batching/LeanBatching/PoissonProcess.lean` (1,551 lines), checked against `paper/main.tex` lines 191-232 (lem:delay, prop:timer and its proof), lines 427-433 (Machine-checked paragraph) and line 469 (tab:lean row). Context: `Delay.lean` (hypotheses of lem:delay, `exists_iid_exp`), `Timer.lean` (`windowCost`, `pathPadded`, `pathComplete`, `integral_windowCost`, `tendsto_div_of_tendsto_avg`), `research/lean-probability-plan.md` (section "Progress, 9 Dec 2026 (agent `poisson`)"), `research/reviews/delay-timer-referee.md` (ref4, finding D1).

## What I ran

- `leancheck lean-batching drafts/scratch_ref8.lean`: exit 0, no errors, no warnings. The scratch file imports `LeanBatching.PoissonProcess` (the olean, 03:52, is newer than the source, 03:49; `LeanBatching.lean` imports the module). It contains:
  - §1 `#check` of every main and supporting theorem and `#print` of `arrivalTime`, `windowArrivals`, `windowCount`, `windowDelay`, `recordDelay` and `windowCost`. The elaborated statements are reproduced in the clause table below.
  - §2 definitions on a deterministic path (all gaps 1, τ = 1, so T_j = j + 1). `windowArrivals … 2 = {1}`: T_1 = 2 lies in [2,3), so the left end is included and the right end excluded. `windowCount … 0 = 0`. `recordDelay … 1 = 1`: a record that arrives exactly on a tick waits a full τ.
  - §3 end-to-end non-vacuity: `nonvacuous_padded` and `nonvacuous_delay_records` compose `exists_iid_exp` with `timer_cost_padded_exp` and `timer_delay_longrun_records_exp`. They give a probability space, an i.i.d. Exp(λ) sequence and the a.s. conclusion, for every λ > 0 and τ > 0.
  - §4 sanity corollaries from `hasLaw_windowCount_exp`: `∫ windowCount X τ k = λτ` and `P(windowCount X τ k = 0) = e^{-λτ}`.
  - §5 null-event claim: a.s., every `windowArrivals X τ k ω` is finite (it equals a `Finset.Ico`), so `Set.ncard` and `finsum` never take their junk values off a null set.
  - §6 `#print axioms` (see section 4).
- `grep` for `sorry|admit|native_decide|axiom|implemented_by|unsafe|opaque|set_option` in the module: nothing.
- `python3 -I /tmp/ref8py/sim.py`: an independent Monte Carlo built from i.i.d. Exp(λ) gaps (T_j = cumulative sum), with half-open windows k = ⌊T_j/τ⌋. S = 3373, h = 32, (λ, τ) ∈ {(1, 0.8), (0.5, 1.8), (3, 2), (16.1, 4), (0.2, 0.5)}, 10^5 to 4·10^5 windows each. Results:
  - Σcost/ΣZ (padded and complete) agrees with the closed form to within 0.21 %, which is Monte Carlo error. Example: λ = 0.5, τ = 1.8, padded: sim 2252.65, formula 2250.75.
  - Σwait/ΣZ and the record average equal τ/2 to within 0.2 %. E Z, E D_k and P(Z = 0) match λτ, λτ²/2 and e^{-λτ}.
  - Lag-1 correlations of Z_k, of D_k, and of Z_k with D_{k+1} are all |ρ| < 0.004.
  - A χ² fit of Z to Poisson(λτ) gives p ∈ [0.26, 0.55].
  - The formula reproduces the paper's macros `TvCaTimer` = 2345.8 and `TvCbTimer` = 2250.7. (`ExCtt` = 261.4 against 261.54 at the rounded λ = 16.1. The difference comes from rounding λ, not from the formula.)
- `scripts/PrintAxioms.lean` lists every theorem of the module, including all main theorems (lines 356-448).

## 1. Findings

| ID | Severity | Location | Finding | Suggested fix |
|---|---|---|---|---|
| P1 | should-fix (docstrings, not in the reviewed file) | `Timer.lean` header ("…is not available in Mathlib at this revision and is out of scope here", "derivation from exponential inter-arrivals: see `PoissonProcess.lean`, in progress") and the same "in progress" sentence in the `PoissonWindows` docstring | These are now false. The derivation exists and is complete, but along a different route: `TimerWindows` plus `exists_timerWindows_exp`. `PoissonWindows` is no longer the model of record for prop:timer. ref4's D1 point still stands for `PoissonWindows`: as a hypothesis on a fixed Ω it is stronger than a Poisson process. | Say that prop:timer for the lem:delay model is proved in `PoissonProcess.lean` (`timer_cost_padded_exp`, …), and that `PoissonWindows` is an alternative, stronger window representation (equal in law, with exchangeable offsets and auxiliary randomness) that is kept for reference. |
| P2 | nit | `PoissonProcess.lean` header | Non-vacuity is not mentioned. The hypotheses are exactly those of `Delay.lean`, so `exists_iid_exp` applies verbatim. scratch §3 composes it end to end. `exists_timerWindows_exp` is a construction used inside the proofs, not a hypothesis, so it needs no witness. | Add one line: "The hypotheses are those of lem:delay; they are satisfiable for every λ > 0 (`exists_iid_exp`)." Optionally add a corollary like `nonvacuous_padded`. |
| P3 | nit | docstring of `timer_cost_longrun_exp` | It says "with `E[g Z] < ∞`", but the hypothesis is `Integrable g (Po(λτ))`, which means E\|g(Z)\| < ∞. | Write `E\|g(Z)\| < ∞`. |
| P4 | nit (paper) | main.tex l. 469 (tab:lean) | The Module column says `Timer` for prop:timer, but all three listed theorems live in `PoissonProcess`. The parenthetical repairs this, but the table reads oddly. | Put `PoissonProcess` in the Module column and "cost and path-length definitions in `Timer`" in the parenthetical. |
| P5 | nit (plan doc) | `research/lean-probability-plan.md`, last section | It says "not yet imported" and "the module has no olean". Both are stale: `LeanBatching.lean` imports the module, and the olean is built. | Update the status line. |
| P6 | info | `TimerWindows` structure | The structure appears only as the type of a constructed object (`exists_timerWindows_exp`, `expTimerWindows`) and as the receiver of interface lemmas. No `_exp` theorem takes it, or any other model structure, as a hypothesis. Its `indep` field is pairwise, which is all that Etemadi's SLLN (`strong_law_ae_real`) needs. `iIndepFun_windowData_exp` separately proves mutual independence. | None. |
| P7 | info | `windowCount`, `windowDelay` | Junk values (`ncard`/`finsum` of an infinite set) occur only on a null set. This is checked in scratch §5 and is implicit in `ae_windowData_eq`. On the window, each summand (k+1)τ − T_j is > 0, so `finsum` is 0 exactly when the set is infinite, and the docstring's description is accurate. With X ≥ 0 a.s., every arrival lies in exactly one window: `hsumB` gives Σ_{k<m} Z_k = #{j : T_j < mτ}. | None. |
| P8 | info | `iIndepFun_windowData_exp`, `identDistrib_windowData_exp` | These results are about the pair (count, total delay) of each window, not about the offsets. That is exactly what the proof uses. The conditional-uniform-offsets property is not formalised, and both the header and the paper (l. 429) say so honestly. | None. |
| P9 | info (stronger than the paper) | supporting theorems; `timer_cost_longrun_exp` | The supporting theorems need only τ ≥ 0, and the cost theorems hold for every S, h ∈ ℝ. `timer_cost_longrun_exp` holds for any Poisson-integrable path cost g. | None. |
| P10 | info | `arrivalTime` | T_j = X_0 + ⋯ + X_j, with X_0 the first arrival time from 0 and the windows starting at 0. This is the paper's T_j = X_1 + ⋯ + X_j, 0-indexed, and it matches `Delay.lean`. | None. |
| P11 | info | cost clause | The long-run cost per record is the window ratio Σ_{k<m} cost_k / Σ_{k<m} Z_k (renewal-reward). There is no record-indexed cost version. The delay clause has both forms (`timer_delay_longrun_exp` and `timer_delay_longrun_records_exp`). The window ratio is the standard reading of the paper's clause. | None. |

**No blockers.** I found no hidden hypothesis, no assumed a.s. fact, no re-assumed window model, no junk-value artefact and no vacuity.

## 2. Hypotheses and definitions versus the paper

| Item | Paper | Lean | Check |
|---|---|---|---|
| Arrival model | lem:delay: Poisson of rate λ, i.e. i.i.d. Exp(λ) inter-arrivals | `hmeas : ∀ i, Measurable (X i)`, `hind : iIndepFun X P`, `hX : ∀ i, HasLaw (X i) (expMeasure lam) P` | Identical to `delay_longrun`'s hypotheses. `IsProbabilityMeasure P` is derived from `hX 0`, not assumed. No `Fact`, structure or a.s. property appears in any `_exp` statement (§1 `#check`). |
| Parameters | λ > 0, τ > 0 (implicit) | `hlam : 0 < lam`, `hτ : 0 < τ` (main), `0 ≤ τ` (supporting) | Equivalent, or weaker hypotheses. |
| Window k | [kτ, (k+1)τ), closed at (k+1)τ | `windowArrivals X τ k ω = {j \| k·τ ≤ T_j ∧ T_j < (k+1)·τ}` | Half-open; checked on a deterministic path (§2). All j ∈ ℕ are considered. |
| Z_k | number of arrivals in window k | `windowCount = ncard` | Junk only on a null set (P7, §5). |
| Wait | τ − U = (k+1)τ − T_j | `windowDelay = ∑ᶠ j ∈ window, ((k+1)τ − T_j)`; `recordDelay j = (⌊T_j/τ⌋₊ + 1)τ − T_j` | `recordDelay_of_mem` links them. Boundary arrivals wait τ (§2). |
| Window cost | S if Z ≥ 1, 0 if Z = 0, plus h·(total path length) | `windowCost S h g z = (if z = 0 then 0 else S) + h * g z` | Empty batch not signed. |
| Padded path length | Z⌈log₂Z⌉ | `(z : ℝ) * Nat.clog 2 z` (= `pathPadded`) | `Nat.clog 2` = ⌈log₂⌉ (ref4 checked z = 0..9). |
| Complete path length | (⌈log₂Z⌉+1)Z − 2^{⌈log₂Z⌉} for Z ≥ 1, 0 for Z = 0 | `pathComplete` | Exact. |

## 3. Clause-by-clause map

E = equivalent, S = stronger than the paper.

| Paper clause | Lean theorem (elaborated conclusion) | Verdict |
|---|---|---|
| prop:timer, padded: a.s. long-run cost per record = (S(1−e^{−λτ}) + h E[Z⌈log₂Z⌉])/(λτ), Z ~ Po(λτ) | `timer_cost_padded_exp`: `∀ᵐ ω ∂P, Tendsto (m ↦ Σ_{k<m} windowCost S h pathPadded (Z_k) / Σ_{k<m} Z_k) atTop (𝓝 ((S(1 − exp(−λτ)) + h ∫ z·clog₂ z ∂Po(λτ))/(λτ)))` | E (S: any S, h) |
| prop:timer, complete unpadded | `timer_cost_complete_exp` (same, with `pathComplete`) | E |
| prop:timer, general path cost (proof) | `timer_cost_longrun_exp` (any `Integrable g Po(λτ)`) | S |
| prop:timer, d̄_τ = τ/2, a.s. | `timer_delay_longrun_exp`: Σ_{k<m} D_k / Σ_{k<m} Z_k → τ/2 a.s.; `timer_delay_longrun_records_exp`: (1/N) Σ_{j<N} recordDelay_j → τ/2 a.s. | E (both readings) |
| proof: windows independent | `iIndepFun_windowData_exp` (mutual, for the (Z_k, D_k) pairs) | E for what the proof uses (P8) |
| proof: windows identically distributed ("i.i.d. cycles") | `identDistrib_windowData_exp` | E |
| proof: each window holds Z ~ Poisson(λτ) | `hasLaw_windowCount_exp` (every k) | E |
| proof: E[total wait per window] = λτ·τ/2 | `integral_windowDelay_exp` (every k); `integrable_windowDelay_exp` | E |
| Erlang–Poisson (implicit in "window representation") | `PoissonProc.measure_passEvent`: P(passEvent n t) = e^{−λt}(λt)^n/n! on `expSeq λ` | E |
| Palm/order-statistics substitute | `PoissonProc.lintegral_waitN`: E[1{N_t=n} Σ_{j<n}(t−T_j)] = n(t/2)P(N_t = n) | E (checked by hand: the recursion closes) |
| proof: offsets i.i.d. uniform given Z | not formalised | not needed. The header and the paper say so. |
| non-vacuity | `exists_iid_exp` (Delay.lean); end-to-end in scratch §3 | E (P2) |

Genuineness (item 4 of the brief): every distributional fact is derived on the path space `expSeq λ = Exp(λ)^⊗ℕ` and transported to (Ω, P, X) through `hind.hasLaw_infinitePi`. The chain is `passEvent_indep` → `map_winData_winShift` → `identDistrib_winSeq`/`iIndepFun_winSeq` → `ae_windowData_eq` (a.s. equality with the literal `windowCount`/`windowDelay`, using the deterministic lemmas `winSeq_eq` and `setOf_window_eq`). Nowhere is a Poisson window model assumed.

## 4. Axioms

`#print axioms` (scratch §6) on `timer_cost_padded_exp`, `timer_cost_complete_exp`, `timer_cost_longrun_exp`, `timer_delay_longrun_exp`, `timer_delay_longrun_records_exp`, `iIndepFun_windowData_exp`, `identDistrib_windowData_exp`, `hasLaw_windowCount_exp`, `integral_windowDelay_exp`, `integrable_windowDelay_exp`, `exists_timerWindows_exp`, `PoissonProc.measure_passEvent`, `PoissonProc.lintegral_waitN`, `PoissonProc.passEvent_indep`, `PoissonProc.map_winData_winShift`, `PoissonProc.iIndepFun_winSeq` and the two scratch non-vacuity theorems gives `[propext, Classical.choice, Quot.sound]` in every case.

## 5. Verdict

**Accept.** `PoissonProcess.lean` proves prop:timer (padded and complete costs, and τ/2 in both the window-ratio and the record-average forms) as almost-sure limits of the right ratios. The hypotheses are exactly those of lem:delay plus λ, τ > 0, and the formulas are the paper's exactly. The window facts the paper's proof uses (independence, identical distribution, Poisson counts, expected total wait λτ·τ/2) are derived from the exponential gaps rather than assumed. This closes ref4's finding D1 for the paper's claims, and the paper's Machine-checked sentence (l. 429) is accurate.

Blockers: none. Should-fix: P1 (stale "in progress / out of scope" docstrings in `Timer.lean`). Nits: P2-P5.
