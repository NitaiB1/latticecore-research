/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import LeanRecords.Deps

/-!
# Projections of logged runs

Two logged oracles that log different things can still agree on what they log once both logs are
projected to a common type. If they agree on every single query, they agree on every run
(`map_run_simulateQ_passthrough_eq`). The reductions in this library use this to compare the
signing log of a root-signature forger (signed digests) with the batch log of a batch forger
(signed batches, projected to their roots).

## Main statements

* `LeanRecords.instLawfulMonadLiftWriterTList`: lifting into a writer whose log is a list is a
  lawful monad lift. VCVio provides the instance for monoid logs only.
* `LeanRecords.map_run_simulateQ_passthrough_eq`: per-query agreement of projected logs gives
  agreement of projected logged runs, with uniform coins passed through.
-/

open OracleSpec OracleComp

namespace LeanRecords

/-- Lifting into a writer with a list log (the `Append` flavour of `WriterT`) is lawful. -/
instance instLawfulMonadLiftWriterTList {m : Type → Type} [Monad m] [LawfulMonad m] {L : Type} :
    LawfulMonadLift m (WriterT (List L) m) where
  monadLift_pure x := by
    show (monadLift (pure x : m _) : WriterT (List L) m _).run =
      (pure x : WriterT (List L) m _).run
    simp
  monadLift_bind x f := by
    show (monadLift (x >>= f) : WriterT (List L) m _).run =
      (monadLift x >>= fun a => monadLift (f a) : WriterT (List L) m _).run
    simp

/-- **Projected logged runs.** Two logging handlers `implA` and `implB` whose logs agree on every
query after projecting along `eA` and `eB` give logged runs, with uniform coins passed through,
whose projected logs agree. -/
theorem map_run_simulateQ_passthrough_eq {ι' : Type} {spec' : OracleSpec ι'} {A B C α : Type}
    (implA : QueryImpl spec' (WriterT (List A) ProbComp))
    (implB : QueryImpl spec' (WriterT (List B) ProbComp)) (eA : A → C) (eB : B → C)
    (h : ∀ t, Prod.map id (List.map eA) <$> (implA t).run =
      Prod.map id (List.map eB) <$> (implB t).run)
    (oa : OracleComp (unifSpec + spec') α) :
    Prod.map id (List.map eA) <$> (simulateQ (unifSpec.passthrough + implA) oa).run =
      Prod.map id (List.map eB) <$> (simulateQ (unifSpec.passthrough + implB) oa).run := by
  let implC : QueryImpl spec' (WriterT (List C) ProbComp) :=
    ⟨fun t => WriterT.mk (Prod.map id (List.map eA) <$> (implA t).run)⟩
  have hA := QueryImpl.run_simulateQ_map_log eA (unifSpec.passthrough + implA)
    (unifSpec.passthrough + implC) (fun t => ?_) oa
  have hB := QueryImpl.run_simulateQ_map_log eB (unifSpec.passthrough + implB)
    (unifSpec.passthrough + implC) (fun t => ?_) oa
  · rw [← hA, ← hB]
  · rcases t with n | t
    · simp
    · simp [implC, h t]
  · rcases t with n | t
    · simp
    · simp [implC]

end LeanRecords
