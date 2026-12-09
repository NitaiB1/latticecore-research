/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import LeanRecords.Deps
import VCVio.EvalDist.ProbabilityBounds

/-!
# Cutting a program at its first stopping query

`cutWhen stop oa` runs the oracle program `oa` until its first query `t` with `stop t = true`,
and returns `none` there without asking that query. Every output reached before such a query is
kept, as `some x`. The cut is defined on the free monad itself, so it depends only on `oa` and
never on how its queries are answered. This is the syntactic cut of VCVio's `OracleComp.truncate`
(round-bounded truncation), generalised from a round count to an arbitrary stopping predicate.

The renewal reductions use it to run an adversary only until it first moves the clock to a
scheme's break time: everything the adversary does from then on, including breaking the scheme,
is never executed.

## Main definitions

* `LeanRecords.cutWhen stop oa`: run `oa` until its first query satisfying `stop`.

## Main statements

* `LeanRecords.run_simulateQ_cutWhen_congr`: two stateful handlers that agree on every
  non-stopping query from states satisfying an invariant that those queries preserve give the same
  run of every cut program.
* `LeanRecords.prEvent_run_le_cutWhen`: an event of a full stateful run is at most an event of the
  cut run, when (i) the two handlers agree on non-stopping queries from states satisfying an
  invariant that those queries preserve, (ii) the event of a finished run implies the cut event of
  the same output, and (iii) after any stopping query from an invariant state where the cut event
  fails, the rest of the run can never make the event true.
-/

open OracleSpec OracleComp ENNReal

namespace LeanRecords

variable {ι : Type} {spec : OracleSpec ι} {α : Type}

/-- **The cut.** Run `oa` until its first query satisfying `stop`; return `none` there, without
asking the query. -/
def cutWhen (stop : spec.Domain → Bool) : OracleComp spec α → OracleComp spec (Option α)
  | .pure x => pure (some x)
  | .queryBind t k => if stop t then pure none else .queryBind t fun u => cutWhen stop (k u)

@[simp] lemma cutWhen_pure (stop : spec.Domain → Bool) (x : α) :
    cutWhen stop (pure x : OracleComp spec α) = pure (some x) := rfl

lemma cutWhen_query_bind (stop : spec.Domain → Bool) (t : spec.Domain)
    (k : spec.Range t → OracleComp spec α) :
    cutWhen stop (liftM (spec.query t) >>= k) =
      if stop t then pure none else liftM (spec.query t) >>= fun u => cutWhen stop (k u) := rfl

/-- **Cut runs depend only on non-stopping queries.** If `impl` and `impl'` agree on every
non-stopping query from every state satisfying `Inv`, and those queries preserve `Inv`, then they
give the same run of `cutWhen stop oa` from any state satisfying `Inv`. -/
theorem run_simulateQ_cutWhen_congr {σ : Type}
    (impl impl' : QueryImpl spec (StateT σ ProbComp)) (stop : spec.Domain → Bool)
    (Inv : σ → Prop)
    (hagree : ∀ t s, stop t = false → Inv s → (impl t).run s = (impl' t).run s)
    (hinv : ∀ t s, stop t = false → Inv s → ∀ y ∈ support ((impl t).run s), Inv y.2)
    (oa : OracleComp spec α) (s : σ) (hs : Inv s) :
    (simulateQ impl (cutWhen stop oa)).run s = (simulateQ impl' (cutWhen stop oa)).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => rfl
  | query_bind t k ih =>
      rw [cutWhen_query_bind]
      cases hst : stop t with
      | true => rfl
      | false =>
          simp only [Bool.false_eq_true, ite_false, simulateQ_bind, simulateQ_spec_query,
            StateT.run_bind]
          rw [← hagree t s hst hs]
          exact bind_congr_of_forall_mem_support _ fun y hy => ih y.1 y.2 (hinv t s hst hs y hy)

/-- **Events of a run are bounded by events of its cut.** Let `impl` and `impl'` be stateful
handlers that agree on every non-stopping query from every state satisfying `Inv`, and let
non-stopping queries preserve `Inv`. Suppose an event `E` of a finished run implies the cut event
`E'` of the same output, and that after a stopping query from an `Inv` state where `E' none` fails,
no continuation can make `E` true. Then the probability of `E` for the full run of `oa` under
`impl` is at most the probability of `E'` for the run of `cutWhen stop oa` under `impl'`. -/
theorem prEvent_run_le_cutWhen {σ : Type}
    (impl impl' : QueryImpl spec (StateT σ ProbComp)) (stop : spec.Domain → Bool)
    (Inv : σ → Prop)
    (hagree : ∀ t s, stop t = false → Inv s → (impl t).run s = (impl' t).run s)
    (hinv : ∀ t s, stop t = false → Inv s → ∀ y ∈ support ((impl t).run s), Inv y.2)
    (E : α → σ → Prop) (E' : Option α → σ → Prop)
    (hpure : ∀ x s, Inv s → E x s → E' (some x) s)
    (hstop : ∀ t s, stop t = true → Inv s → ¬ E' none s →
      ∀ (k : spec.Range t → OracleComp spec α),
        ∀ z ∈ support ((simulateQ impl (liftM (spec.query t) >>= k)).run s), ¬ E z.1 z.2)
    (oa : OracleComp spec α) (s : σ) (hs : Inv s) :
    Pr{let z ← (simulateQ impl oa).run s}[E z.1 z.2] ≤
      Pr{let z ← (simulateQ impl' (cutWhen stop oa)).run s}[E' z.1 z.2] := by
  classical
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, cutWhen_pure]
      exact prEvent_pure_le_pure _ _ _ _ (hpure x s hs)
  | query_bind t k ih =>
      rw [cutWhen_query_bind]
      cases hst : stop t with
      | true =>
          simp only [ite_true, simulateQ_pure, StateT.run_pure]
          by_cases hE : E' none s
          · rw [prEvent_pure]
            simp only [hE, ite_true]
            exact prEvent_le_one _
          · rw [prEvent_eq_zero_of_forall_mem_support _ _ (fun z hz => hstop t s hst hs hE k z hz)]
            exact zero_le
      | false =>
          simp only [Bool.false_eq_true, ite_false, simulateQ_bind, simulateQ_spec_query,
            StateT.run_bind]
          rw [← hagree t s hst hs]
          exact prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun y hy =>
            ih y.1 y.2 (hinv t s hst hs y hy)

end LeanRecords
