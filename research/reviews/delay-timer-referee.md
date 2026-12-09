# Referee report (ref4): `Delay.lean` (lem:delay) and `Timer.lean` (prop:timer)

Referee: ref4, independent and adversarial, 9 December 2026. I did not write either file and edited no library file.

Scope: `lean-batching/LeanBatching/Delay.lean` and `lean-batching/LeanBatching/Timer.lean`, checked against `paper/main.tex` lines 191-232 (lem:delay with its proof, the budget sentence, prop:timer with its proof), `research/lean-probability-plan.md`, and the items already logged in `research/paper1-corrections.md`. I re-read every definition the main statements use: `expMeasure` (Mathlib), `closeIdx`, `countDelay`, `batchDelay`, `unifIcc`, `windowLaw`, `PoissonWindows`, `windowCost`, `windowWait`, `pathPadded`, `pathComplete`.

What I ran:
- `leancheck lean-batching drafts/scratch_ref4.lean`: 0 errors. The only warnings are two `if_neg` deprecations in my own scratch code. The file imports both modules and holds every spot check below (sections 3 and 4).
- `grep` on both files finds no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `unsafe`, `opaque` or `set_option`. The oleans (02:19:52) are newer than the sources (Delay 02:04, Timer 01:58).
- `python3 -I /tmp/ref4py/sim.py`: an independent Monte Carlo that builds the Poisson process from i.i.d. Exp(λ) inter-arrivals, which is the primitive model and *not* `PoissonWindows`. It cuts the process into timer windows and compares the empirical Σcost/ΣZ and Σwait/ΣZ with the closed forms. Horizon 2·10^5 s, S = 3373, h = 32, (λ, τ) ∈ {(1, 0.8), (0.5, 1.8), (3, 2)}, padded and complete trees. It also checks count-closed batches for (λ, n) ∈ {(1, 5), (2, 64)}. All values agree to within Monte Carlo error (≤ 0.1 % on cost, ≤ 0.1 % on delay). Example: λ = 0.5, τ = 1.8, padded: sim 2250.68, formula 2250.75; delay sim 0.9005, τ/2 = 0.9.
- Every theorem in both files appears in `scripts/PrintAxioms.lean` (lines 292-355).

## 1. Findings

| ID | Severity | Location | Finding | Suggested fix |
|---|---|---|---|---|
| D1 | should-fix (already logged; sharpened) | `Timer.lean` header and `PoissonWindows` docstring; corrections log item "prop:timer model" | prop:timer is proved for the *assumed* window model `PoissonWindows`, while lem:delay uses i.i.d. Exp(λ) inter-arrivals. Nothing in Lean links the two. A second point is not in the log. As a hypothesis on a *given* probability space, `PoissonWindows` is **strictly stronger** than "P carries a Poisson process of rate λ". It also demands (i) offsets in a uniformly random (exchangeable) order rather than arrival order, and (ii) auxiliary coordinates `U k j` for j ≥ Z k, i.i.d. uniform and independent of Z k. A Poisson process on a space with no extra randomness (for example, the canonical path space) need not carry such `U`. The paper's claims are still covered, because the two ratios are symmetric in each window's offsets, so their a.s. limits depend only on the law of the point process, and an extension of the space always carries `PoissonWindows`. That transfer step (extension or coupling plus "a.s. limits are law-determined") is a third unformalised step, on top of the derivation from exponentials. | Keep the logged item. Also change the header's "states the standard characterisation" to "is a representation, equal in law to a Poisson process of rate λ observed on the windows (with exchangeably labelled offsets and auxiliary randomness)". If the in-progress derivation from Exp inter-arrivals builds `U` by random relabelling on an extended space, it should state the result as "there is an extension carrying `PoissonWindows` whose arrival set equals that of X", not as `PoissonWindows` on the original Ω. In the paper's Machine-checked paragraph, say "prop:timer is checked in the window representation of the Poisson process" until the link exists. |
| D2 | minor (docstring) | `exists_poissonWindows` | The docstring says "for λ ≥ 0, τ > 0", but the theorem has no hypothesis on λ. Because `windowLaw` uses `(λτ).toNNReal`, `PoissonWindows P λ τ` is satisfiable for λ < 0 and then silently means rate 0. I proved the λ = −1 case in scratch §6. This does not reach the main theorems, which all assume λ > 0. | Say "for every λ (a negative λ is truncated to rate 0 by `toNNReal`) and τ > 0", or add `0 ≤ lam` to `PoissonWindows` docs. Optional. |
| D3 | nit | `PoissonWindows` docstring ("given `Z k = z`, the arrival offsets … are i.i.d. uniform") | There is no conditional-law lemma. The conditional statement follows from the lemmas that are proved: `indepFun_Z_U` (offsets independent of Z), `iIndepFun_U` and `isUniform_U`. That is correct, but the docstring reads as if it were a stated lemma. | Optional: add "(equivalently: U k is independent of Z k and i.i.d. uniform; see `indepFun_Z_U`, `iIndepFun_U`, `isUniform_U`)". |
| D4 | nit (paper wording) | main.tex prop:timer "the long-run R2 cost per record and the mean delay"; proof "each record waits τ−U, with mean τ/2" | Lean proves the mean delay as the a.s. long-run average over records, Σ_k Σ_{j<Z_k}(τ−U_{kj}) / Σ_k Z_k, and the expectation identity E[Σ_{j<Z}(τ−U_j)] = λτ·τ/2 (`integral_windowWait`). These are the paper's two readings, and both give τ/2. The proof's "each record waits τ−U, with mean τ/2" is a per-record (Palm) expectation. No Lean theorem states it as such, and it is not needed. | Optional: "the long-run R2 cost per record and the long-run mean delay per record are …", in parallel with the optional lem:delay rewording already logged. |
| D5 | info | `delay_longrun`, `delay_longrun_batches`, `timer_*_longrun` | Division by zero is handled honestly. In Delay the denominators are N and m·n, and only N = 0 (0/0 = 0) is junk, which a limit ignores. In Timer, Σ_{k<m} Z_k = 0 can happen for small m, and Lean then returns 0 for the ratio. The proof divides the two SLLN limits, A_m/m → a and B_m/m → λτ ≠ 0 (`tendsto_div_of_tendsto_avg`), which forces B_m > 0 eventually a.s. The junk value is never what makes the statement true. | None. |
| D6 | info | `delay_*` hypothesis `hmeas : ∀ i, Measurable (X i)`; `PoissonWindows.measurable_Z/U` | These are measurability assumptions with no paper counterpart. They are harmless regularity conditions, and both existence theorems supply them. `HasLaw` already forces `P` to be a probability measure (scratch §4), so no theorem is vacuous through `P = 0`. | None. |
| D7 | info (stronger than the paper) | `delay_mean_per_batch`; `timer_cost_longrun` | The per-batch mean uses only the marginal laws (no independence). `timer_cost_longrun` holds for any S, h ∈ ℝ and any Poisson-integrable path cost g, with g(0) = 0 not needed. | None. |

**No blockers.** No Lean statement is false to the paper, vacuous, or true only because of a junk value. Every formula is the paper's, exactly.

## 2. Definitions versus the paper

| Paper notion | Lean | Check |
|---|---|---|
| Exp(λ) inter-arrivals, mean 1/λ | Mathlib `expMeasure λ = gammaMeasure 1 λ` (rate parametrisation, density λe^{−λx} on x ≥ 0) | `integral_id_expMeasure` proves mean 1/λ, so the parametrisation is by rate, not scale |
| "Poisson process of rate λ" (lem:delay) | `X : ℕ → Ω → ℝ` measurable, `iIndepFun X P`, `HasLaw (X i) (expMeasure λ) P`; arrival j at X 0 + … + X j | Standard renewal definition of the Poisson process. Faithful |
| Batch closed at its n-th arrival | blocks {bn, …, bn+n−1}; `closeIdx n j = j/n·n + (n−1)` | Spot-checked for n = 3, j = 0, 2, 3, 4 and for n = 1 (scratch §1) |
| Delay of transaction i: W_i = Σ_{l=i+1}^{n} X_l | `countDelay n X j = Σ_{l∈(j, closeIdx n j]} X l` | Same up to 0-indexing. `integral_delay_block`: E W = (n−1−i)/λ, which is the paper's (n−i)/λ for 1-indexed i |
| Long-run average over transactions | `(Σ_{j<N} W_j)/N → (n−1)/(2λ)` a.s. (`delay_longrun`); along N = mn (`delay_longrun_batches`) | Average over transactions, as the paper says, not over batches. Open-batch transactions are counted with the delay they will incur |
| Poisson windows of length τ | `PoissonWindows`: (Z k, U k) independent over k, each with law Po(λτ) ⊗ Unif[0,τ]^ℕ; arrivals at offsets U k 0..U k (Z k − 1) | Equal in law to the Poisson process on the windows. Stronger as a hypothesis on a fixed Ω (D1). The closed interval [0,τ] versus [kτ,(k+1)τ) differs on a null set |
| Window cost S·1{Z≥1} + h·g(Z) | `windowCost S h g z = (if z = 0 then 0 else S) + h * g z` | Empty batch not signed. For z ≥ 1, `windowCost S h pathPadded z = z · costR2 S h z` = z·c(z) (scratch §3) |
| Padded path length Z⌈log₂Z⌉ | `pathPadded z = z * Nat.clog 2 z` | `Nat.clog 2` on 0..9 is [0,0,1,2,2,3,3,3,3,4] = ⌈log₂⌉ (0 at z = 0, multiplied by 0) |
| Complete path length (⌈log₂Z⌉+1)Z − 2^{⌈log₂Z⌉} | `pathComplete z` (0 at z = 0) | Proved equal to `BTree.sumDepth (BTree.completeTree z)` for z ≥ 1 (scratch §3). The Z = 0 convention is already logged |
| Cost per record | ratio Σ_{k<m} cost_k / Σ_{k<m} Z_k | Ratio of sums (renewal-reward), not the mean of per-window ratios. Correct |
| Delay of a record | τ − U (offset U in its window) | Correct for "closed at the end of the window, processing ignored" |

## 3. Clause-by-clause map

E = equivalent, S = stronger than the paper, W = weaker. "Model" marks a statement proved under `PoissonWindows` (D1).

| Paper clause (main.tex) | Lean theorem | Verdict |
|---|---|---|
| lem:delay: mean delay per transaction (n−1)/(2λ), per batch, as an expectation | `delay_mean_per_batch`: (1/n) Σ_{i<n} E W_{bn+i} = (n−1)/(2λ), every b | E (S: marginals only) |
| lem:delay proof: E W_i = (n−i)/λ | `integral_delay_block` | E |
| lem:delay proof: "renewal-reward … long-run average over transactions" | `delay_longrun` (all N), `delay_longrun_batches` (N = mn) | E. a.s. limit, via SLLN on i.i.d. batch totals |
| lem:delay hypotheses λ > 0, n ≥ 1 | `hlam : 0 < lam`, `hn : 0 < n`, plus `hmeas`, `hind`, `hX` | E (D6) |
| lem:delay model satisfiable for every λ > 0 | `exists_iid_exp` | E. End-to-end witness in scratch §5 |
| prop:timer padded: c_τ = (S(1−e^{−λτ}) + h E[Z⌈log₂Z⌉])/(λτ), Z ~ Po(λτ) | `timer_cost_padded` (a.s. limit of Σcost/ΣZ) | E, Model |
| prop:timer complete unpadded: replace the integrand | `timer_cost_complete` | E (Z = 0 read as 0, as logged), Model |
| prop:timer general path cost | `PoissonWindows.timer_cost_longrun` | S (any integrable g, any S, h), Model |
| prop:timer d̄_τ = τ/2 | `PoissonWindows.timer_delay_longrun` (a.s. limit of Σwait/ΣZ) | E, Model (D4) |
| prop:timer proof: windows i.i.d., Z ~ Po(λτ), offsets i.i.d. uniform given Z | `hasLaw_Z`, `isUniform_U`, `iIndepFun_U`, `indepFun_Z_U`, field `indep` | E as consequences of the model (D3) |
| prop:timer proof: P(Z ≥ 1) = 1 − e^{−λτ}, E Z = λτ | `integral_ite_zero_poissonMeasure`, `integral_natCast_poissonMeasure` | E |
| prop:timer proof: E[total wait per window] = λτ·τ/2 | `integral_windowWait` | E |
| prop:timer model satisfiable for every λ > 0, τ > 0 | `exists_poissonWindows` (no hypothesis on λ) | E (D2). End-to-end witness for cost and delay in scratch §5 |
| prop:timer from "arrivals Poisson of rate λ" (exponential inter-arrivals) | none | **Not formalised** (D1, logged) |

## 4. Axioms

`#print axioms` (scratch §7) on `integral_id_expMeasure`, `delay_mean_per_batch`, `delay_longrun_batches`, `delay_longrun`, `exists_iid_exp`, `PoissonWindows.timer_cost_longrun`, `PoissonWindows.timer_delay_longrun`, `timer_cost_padded`, `timer_cost_complete`, `exists_poissonWindows`, `PoissonWindows.hasLaw_Z`, `isUniform_U`, `iIndepFun_U`, `indepFun_Z_U`, `integral_windowWait`, `integral_id_unifIcc` and `integral_natCast_poissonMeasure` gives `[propext, Classical.choice, Quot.sound]` in every case.

## 5. Verdict

**lem:delay: accept.** The formalisation is faithful to the paper's model. It proves the per-batch expectation and the long-run a.s. average over transactions, without extra assumptions, and is non-vacuous for every λ > 0.

**prop:timer: accept conditionally on the model.** Both formulas (padded and complete) and τ/2 are proved exactly, as a.s. limits of the correct per-record ratios, with no division-by-zero or integrability artefacts. They are proved in the assumed `PoissonWindows` representation, which is satisfiable for every λ, τ > 0. Until the in-progress derivation lands, the paper must not claim that prop:timer is checked from "Poisson arrivals" (D1). When the derivation lands, it must also carry the extension or symmetry step that D1 describes.

No blockers. Should-fix: D1 (docstring wording and the extra transfer step). Minor or nit: D2, D3, D4.
