/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import LeanRecords.Renewal.Extract
import LeanRecords.Renewal.Cut

/-!
# The per-scheme reductions of the renewal game

For each service `i`, `reduction E i A` is an EUF-CMA forger `B_i` against service `i`'s scheme.
It embeds its challenge public key as service `i`'s key, samples every other key itself, and runs
the adversary **only until its first clock query to `brk i` or later** (`cutWhen (stopAt (brk i))`),
simulating the whole environment: service `i` signs through `B_i`'s signing oracle, every other
service with its own key, and `break i` is never answered with a key (in the real game it is not
either, before `brk i`). It outputs the first fresh service-`i` forgery visible before `brk i`.

This is the formal content of "the scheme is assumed secure only before its break time": `B_i`
never runs anything the adversary does from `brk i` on, including breaking service `i` and any
post-break computation. Its work is the adversary's pre-`brk i` work plus the simulation (key
generation for the other services, local signing and a linear scan). VCVio has no cost semantics,
so the step from this to Geihs's `ε_i(ρ(t2_i))` is by inspection, not a theorem.

## Main definitions

* `LeanRecords.Renewal.redImpl`: the reduction's handler; `game'Impl`: the game environment in
  which `break i` never returns a key; `flatImpl`: the reduction's handler with its signing
  queries answered by the logged signing oracle and the signing log kept in the state.
* `LeanRecords.Renewal.stopAt b`: the clock queries to `b` or later.
* `LeanRecords.Renewal.reduction E i A`: the forger `B_i`.

## Main statements

* `LeanRecords.Renewal.flatImpl_run_proj` (F1) and `LeanRecords.Renewal.reduction_view_eq`
  (**L5, the simulation lemma**): `B_i`'s view of the cut adversary equals the adversary's view of
  the honest game, with service `i`'s key the challenge key, up to its first clock query to
  `brk i` or later.
* `LeanRecords.Renewal.flatImpl_run_sigLogged` (F2): every message `B_i` asks its signing oracle
  to sign is a service-`i` entry of the simulated game log.
* `LeanRecords.Renewal.sampleAll_update_evalDistEq` (L6): key resampling.
* `LeanRecords.Renewal.reduction_eq_of_cut_eq` (**N1, prefix-only**): `B_i` depends on the
  adversary only through its cut at `brk i`.
* `LeanRecords.Renewal.reduction_isQueryBoundP` (**N2, query budget**): `B_i` makes at most as many
  signing queries as the cut adversary makes stamp queries to service `i`.
* `LeanRecords.Renewal.prEvent_cut_le_unforgeableAdvantage` (L7): the probability of a visible
  fresh service-`i` forgery in the cut game is at most `B_i`'s EUF-CMA advantage.
-/

open OracleSpec OracleComp ENNReal

namespace LeanRecords

namespace Renewal

variable {n : ℕ} {D PK SK S : Type}

/-! ### Handlers and the simulation of one query (F1) -/

/-- The signing-oracle interface of a service. -/
abbrev sigSpec (n : ℕ) (D S : Type) := Msg n D S →ₒ S

/-- The game environment as the reduction against service `i` simulates it, after its signing
queries are answered: every service signs with the key in `ks`, but `break i` never returns a
key. -/
def game'Impl (E : Env n D PK SK S) (i : Fin n) (ks : Fin n → PK × SK) :
    QueryImpl (advSpec n D SK S) (StateT (GState n D S) ProbComp) :=
  envGen E (fun k => (liftM (unifSpec.query k) : ProbComp (Fin (k + 1))))
    (fun j msg => (E.sch j).alg.sign (ks j).1 (ks j).2 msg)
    (fun j => if j = i then none else some (ks j).2)

/-- The reduction's handler: service `i` signs through the signing oracle, every other service
signs with its own key from `ks`, and `break i` never returns a key. -/
def redImpl (E : Env n D PK SK S) (i : Fin n) (ks : Fin n → PK × SK) :
    QueryImpl (advSpec n D SK S) (StateT (GState n D S) (OracleComp (unifSpec + sigSpec n D S))) :=
  envGen E (fun k => liftM (liftM (unifSpec.query k) : ProbComp (Fin (k + 1))))
    (fun j msg => if j = i then liftM ((unifSpec + sigSpec n D S).query (.inr msg))
      else liftM ((E.sch j).alg.sign (ks j).1 (ks j).2 msg))
    (fun j => if j = i then none else some (ks j).2)

/-- The reduction's handler with its signing queries answered by the logged signing oracle under
`(pk, sk)`, and the signing log moved into the state. -/
def flatImpl (E : Env n D PK SK S) (i : Fin n) (ks : Fin n → PK × SK) (pk : PK) (sk : SK) :
    QueryImpl (advSpec n D SK S) (StateT (GState n D S × QueryLog (sigSpec n D S)) ProbComp) :=
  (QueryImpl.mapStateTBase (unifSpec.passthrough + (E.sch i).alg.signingOracle pk sk)
    (redImpl E i ks)).flattenStateTWriterT

lemma flatImpl_run (E : Env n D PK SK S) (i : Fin n) (ks : Fin n → PK × SK) (pk : PK) (sk : SK)
    (t : (advSpec n D SK S).Domain) (s : GState n D S) (w : QueryLog (sigSpec n D S)) :
    (flatImpl E i ks pk sk t).run (s, w) =
      (fun z => (z.1.1, (z.1.2, w ++ z.2))) <$>
        (simulateQ (unifSpec.passthrough + (E.sch i).alg.signingOracle pk sk)
          ((redImpl E i ks t).run s)).run := rfl

section F1

variable (E : Env n D PK SK S) (i : Fin n) (ks : Fin n → PK × SK) (pk : PK) (sk : SK)
  (s : GState n D S) (w : QueryLog (sigSpec n D S))

lemma flatImpl_proj_coin (k : ℕ) :
    Prod.map id Prod.fst <$> (flatImpl E i ks pk sk (.inl k)).run (s, w) =
      (game'Impl E i (Function.update ks i (pk, sk)) (.inl k)).run s := by
  rw [flatImpl_run]
  simp only [redImpl, game'Impl, envGen_coin, simulateQ_map, WriterT.run_map',
    QueryImpl.run_simulateQ_passthrough_add_liftM, Functor.map_map]
  rfl

lemma flatImpl_proj_clock (t : ℕ) :
    Prod.map id Prod.fst <$> (flatImpl E i ks pk sk (.inr (.inl (.inl t)))).run (s, w) =
      (game'Impl E i (Function.update ks i (pk, sk)) (.inr (.inl (.inl t)))).run s := by
  rw [flatImpl_run]
  simp only [redImpl, game'Impl, envGen_clock, simulateQ_pure, WriterT.run_pure', map_pure]
  rfl

lemma flatImpl_proj_stamp (j : Fin n) (x : Payload n D S) :
    Prod.map id Prod.fst <$> (flatImpl E i ks pk sk (.inr (.inl (.inr (j, x))))).run (s, w) =
      (game'Impl E i (Function.update ks i (pk, sk)) (.inr (.inl (.inr (j, x))))).run s := by
  rw [flatImpl_run]
  by_cases hw : E.start j ≤ s.now ∧ s.now < E.brk j
  · by_cases hj : j = i
    · subst hj
      simp only [redImpl, game'Impl, envGen_stamp, hw, and_self, ite_true, simulateQ_map,
        WriterT.run_map', simulateQ_spec_query, Functor.map_map, SignatureAlg.signingOracle,
        Function.update_self]
      simp
    · simp only [redImpl, game'Impl, envGen_stamp, hw, hj, and_self, ite_true, ite_false,
        simulateQ_map, WriterT.run_map', QueryImpl.run_simulateQ_passthrough_add_liftM,
        Functor.map_map, Function.update_of_ne hj]
      rfl
  · simp only [redImpl, game'Impl, envGen_stamp, hw, ite_false, simulateQ_pure, WriterT.run_pure',
      map_pure]
    rfl

lemma flatImpl_proj_break (j : Fin n) :
    Prod.map id Prod.fst <$> (flatImpl E i ks pk sk (.inr (.inr j))).run (s, w) =
      (game'Impl E i (Function.update ks i (pk, sk)) (.inr (.inr j))).run s := by
  rw [flatImpl_run]
  by_cases hj : j = i
  · subst hj
    simp only [redImpl, game'Impl, envGen_break, ite_true, simulateQ_pure, WriterT.run_pure',
      map_pure]
    rfl
  · simp only [redImpl, game'Impl, envGen_break, hj, ite_false, simulateQ_pure, WriterT.run_pure',
      map_pure, Function.update_of_ne hj]
    rfl

end F1

/-- **F1, one query.** -/
lemma flatImpl_proj (E : Env n D PK SK S) (i : Fin n) (ks : Fin n → PK × SK) (pk : PK) (sk : SK)
    (t : (advSpec n D SK S).Domain) (s : GState n D S × QueryLog (sigSpec n D S)) :
    Prod.map id Prod.fst <$> (flatImpl E i ks pk sk t).run s =
      (game'Impl E i (Function.update ks i (pk, sk)) t).run s.1 := by
  obtain ⟨s, w⟩ := s
  rcases t with k | (t | ⟨j, x⟩) | j
  · exact flatImpl_proj_coin E i ks pk sk s w k
  · exact flatImpl_proj_clock E i ks pk sk s w t
  · exact flatImpl_proj_stamp E i ks pk sk s w j x
  · exact flatImpl_proj_break E i ks pk sk s w j

/-- **F1.** The flattened reduction run, with the signing log dropped, is the run of the
reduction-compatible game environment in which service `i`'s key pair is `(pk, sk)`. -/
theorem flatImpl_run_proj (E : Env n D PK SK S) (i : Fin n) (ks : Fin n → PK × SK) (pk : PK)
    (sk : SK) {α : Type} (oa : OracleComp (advSpec n D SK S) α) (s : GState n D S)
    (w : QueryLog (sigSpec n D S)) :
    Prod.map id Prod.fst <$> (simulateQ (flatImpl E i ks pk sk) oa).run (s, w) =
      (simulateQ (game'Impl E i (Function.update ks i (pk, sk))) oa).run s :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (fun t p => flatImpl_proj E i ks pk sk t p) oa (s, w)


/-! ### The signing log is part of the game log (F2) -/

/-- The invariant of the flattened run: every message in the signing log was logged by service `i`
in the game log. -/
def SigLogged (i : Fin n) (p : GState n D S × QueryLog (sigSpec n D S)) : Prop :=
  ∀ e ∈ p.2, (i, e.1) ∈ p.1.log

section F2

variable (E : Env n D PK SK S) (i : Fin n) (ks : Fin n → PK × SK) (pk : PK) (sk : SK)
  (s : GState n D S) (w : QueryLog (sigSpec n D S))

lemma flatImpl_stamp_self (x : Payload n D S) (hw : E.start i ≤ s.now ∧ s.now < E.brk i) :
    (flatImpl E i ks pk sk (.inr (.inl (.inr (i, x))))).run (s, w) =
      (fun σ => (some (s.now, σ), ({ s with log := s.log ++ [(i, s.now, x)] },
        w ++ [⟨(s.now, x), σ⟩]))) <$> (E.sch i).alg.sign pk sk (s.now, x) := by
  rw [flatImpl_run]
  simp only [redImpl, envGen_stamp, hw, and_self, ite_true, simulateQ_map,
    WriterT.run_map', simulateQ_spec_query, Functor.map_map, SignatureAlg.signingOracle]
  simp

lemma flatImpl_coin_eq (k : ℕ) :
    (flatImpl E i ks pk sk (.inl k)).run (s, w) =
      (fun u => (u, (s, w))) <$> (liftM (unifSpec.query k) : ProbComp (Fin (k + 1))) := by
  rw [flatImpl_run]
  simp only [redImpl, envGen_coin, simulateQ_map, WriterT.run_map',
    QueryImpl.run_simulateQ_passthrough_add_liftM, Functor.map_map]
  simp

lemma flatImpl_clock_eq (t : ℕ) :
    (flatImpl E i ks pk sk (.inr (.inl (.inl t)))).run (s, w) =
      pure ((), ({ s with now := max s.now t }, w)) := by
  rw [flatImpl_run]
  simp only [redImpl, envGen_clock, simulateQ_pure, WriterT.run_pure', map_pure]
  simp

lemma flatImpl_stamp_other (j : Fin n) (x : Payload n D S) (hj : j ≠ i)
    (hw : E.start j ≤ s.now ∧ s.now < E.brk j) :
    (flatImpl E i ks pk sk (.inr (.inl (.inr (j, x))))).run (s, w) =
      (fun σ => (some (s.now, σ), ({ s with log := s.log ++ [(j, s.now, x)] }, w))) <$>
        (E.sch j).alg.sign (ks j).1 (ks j).2 (s.now, x) := by
  rw [flatImpl_run]
  simp only [redImpl, envGen_stamp, hw, hj, and_self, ite_true, ite_false,
    simulateQ_map, WriterT.run_map', QueryImpl.run_simulateQ_passthrough_add_liftM,
    Functor.map_map]
  simp

lemma flatImpl_stamp_out (j : Fin n) (x : Payload n D S)
    (hw : ¬ (E.start j ≤ s.now ∧ s.now < E.brk j)) :
    (flatImpl E i ks pk sk (.inr (.inl (.inr (j, x))))).run (s, w) = pure (none, (s, w)) := by
  rw [flatImpl_run]
  simp only [redImpl, envGen_stamp, hw, ite_false, simulateQ_pure, WriterT.run_pure', map_pure]
  simp

lemma flatImpl_break_eq (j : Fin n) :
    (flatImpl E i ks pk sk (.inr (.inr j))).run (s, w) =
      pure (if E.brk j ≤ s.now then (if j = i then none else some (ks j).2) else none, (s, w)) := by
  rw [flatImpl_run]
  simp only [redImpl, envGen_break, simulateQ_pure, WriterT.run_pure', map_pure]
  simp

/-- **F2, one query.** Each query of the flattened reduction run keeps every signing-log message
in the game log. -/
lemma flatImpl_sigLogged (t : (advSpec n D SK S).Domain)
    (p : GState n D S × QueryLog (sigSpec n D S)) (hp : SigLogged i p)
    (y) (hy : y ∈ support ((flatImpl E i ks pk sk t).run p)) : SigLogged i y.2 := by
  obtain ⟨s, w⟩ := p
  rcases t with k | (t | ⟨j, x⟩) | j
  · rw [flatImpl_coin_eq] at hy
    simp only [support_map, Set.mem_image] at hy
    obtain ⟨u, -, rfl⟩ := hy
    exact hp
  · rw [flatImpl_clock_eq] at hy
    simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact hp
  · by_cases hw : E.start j ≤ s.now ∧ s.now < E.brk j
    · by_cases hj : j = i
      · subst hj
        rw [flatImpl_stamp_self E j ks pk sk s w x hw] at hy
        simp only [support_map, Set.mem_image] at hy
        obtain ⟨σ, -, rfl⟩ := hy
        intro e he
        simp only [List.mem_append, List.mem_singleton] at he ⊢
        rcases he with he | rfl
        · exact Or.inl (hp e he)
        · exact Or.inr rfl
      · rw [flatImpl_stamp_other E i ks pk sk s w j x hj hw] at hy
        simp only [support_map, Set.mem_image] at hy
        obtain ⟨σ, -, rfl⟩ := hy
        intro e he
        exact List.mem_append_left _ (hp e he)
    · rw [flatImpl_stamp_out E i ks pk sk s w j x hw] at hy
      simp only [support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact hp
  · rw [flatImpl_break_eq] at hy
    simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact hp

end F2

/-- **F2.** Along the flattened reduction run from the initial state, every signed message is in
the game log as a service-`i` entry. -/
theorem flatImpl_run_sigLogged (E : Env n D PK SK S) (i : Fin n) (ks : Fin n → PK × SK) (pk : PK)
    (sk : SK) {α : Type} (oa : OracleComp (advSpec n D SK S) α)
    (z) (hz : z ∈ support ((simulateQ (flatImpl E i ks pk sk) oa).run (GState.init, []))) :
    SigLogged i z.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query (flatImpl E i ks pk sk) (SigLogged i)
    (fun t p hp y hy => flatImpl_sigLogged E i ks pk sk t p hp y hy) oa _
    (fun e he => by simp at he) z hz


/-! ### Key resampling (L6) -/

/-- **Key resampling.** Drawing a fresh value for coordinate `i` and writing it into an independent
sample of all coordinates gives the same distribution as the sample itself. -/
theorem sampleAll_update_evalDistEq {α β : Type} :
    ∀ (n : ℕ) (g : Fin n → ProbComp α) (i : Fin n) (F : (Fin n → α) → ProbComp β),
      (do let y ← g i; let xs ← sampleAll n g; F (Function.update xs i y)) =ᵈ
        (do let xs ← sampleAll n g; F xs)
  | 0, _, i, _ => i.elim0
  | n + 1, g, i, F => by
      let : MeasurableSpace β := ⊤
      induction i using Fin.cases with
      | zero =>
          simp only [sampleAll, bind_assoc, pure_bind, Fin.update_cons_zero]
          refine EvalDistEq.bind_right _ (fun y => ?_)
          exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const _ _)
      | succ i =>
          simp only [sampleAll, bind_assoc, pure_bind, ← Fin.cons_update]
          refine (EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap _ _ _)).trans ?_
          refine EvalDistEq.bind_right _ (fun x => ?_)
          exact sampleAll_update_evalDistEq n (fun j => g j.succ) i (fun xs => F (Fin.cons x xs))

/-! ### The reduction -/

/-- The query inputs of the adversary's oracles (the index type of `advSpec n D SK S`, which does
not depend on the secret-key type). -/
abbrev AdvDom (n : ℕ) (D S : Type) : Type := ℕ ⊕ ((ℕ ⊕ (Fin n × Payload n D S)) ⊕ Fin n)

/-- The clock queries that move the time to `b` or later: the reduction against a scheme with
break time `b` stops the adversary at the first of them. -/
def stopAt (b : ℕ) : AdvDom n D S → Bool
  | .inr (.inl (.inl t)) => decide (b ≤ t)
  | _ => false

/-- The stamp queries to service `i`. -/
def isStampOf (i : Fin n) : AdvDom n D S → Bool
  | .inr (.inl (.inr (j, _))) => decide (j = i)
  | _ => false

/-- The reduction's output: the first fresh service-`i` forgery visible before `brk i`, as a
message and signature, or a default pair if there is none. -/
def forgeryOut [DecidableEq D] [DecidableEq S] [Inhabited D] [Inhabited S]
    (E : Env n D PK SK S) (i : Fin n) (pk : PK) (st : GState n D S)
    (out? : Option (D × ℕ × List (Token n S))) : Msg n D S × S :=
  match (visible (E.brk i) st out?).find? (isFreshForgery E i pk st) with
  | some c => (c.2.1, c.2.2)
  | none => default

/-- **The reduction `B_i`** (an EUF-CMA forger against service `i`'s scheme). Given the challenge
public key `pk` and a signing oracle, it samples key pairs for all services, puts `pk` in place of
service `i`'s public key, and runs the adversary **only until its first clock query to `brk i` or
later** (`cutWhen (stopAt (E.brk i))`), simulating the environment itself: service `i` signs
through the signing oracle, every other service with its own key, and `break i` is never answered
with a key (before `brk i` the real game answers `none` too). It outputs the first fresh service-`i`
forgery visible before `brk i`. -/
def reduction [DecidableEq D] [DecidableEq S] [Inhabited D] [Inhabited S]
    (E : Env n D PK SK S) (i : Fin n) (A : Adversary E) : (E.sch i).alg.UnforgeableAdversary where
  main pk := do
    let ks ← (liftM (keygenAll E) : OracleComp (unifSpec + sigSpec n D S) (Fin n → PK × SK))
    let z ← (simulateQ (redImpl E i ks)
      (cutWhen (stopAt (E.brk i)) (A.main (Function.update (pubs ks) i pk)))).run GState.init
    return forgeryOut E i pk z.2 z.1

/-- **Prefix-only (N1).** `B_i` depends on the adversary only through its cut at `brk i`: two
adversaries whose programs agree up to their first clock query to `brk i` or later, for every
vector of public keys, give the same reduction. -/
theorem reduction_eq_of_cut_eq [DecidableEq D] [DecidableEq S] [Inhabited D] [Inhabited S]
    (E : Env n D PK SK S) (i : Fin n) (A A' : Adversary E)
    (h : ∀ pks, cutWhen (stopAt (E.brk i)) (A.main pks) =
      cutWhen (stopAt (E.brk i)) (A'.main pks)) :
    reduction E i A = reduction E i A' := by
  simp only [reduction, h]

/-! ### One step of the honest environment -/

section steps

variable (E : Env n D PK SK S) (ks : Fin n → PK × SK) (s : GState n D S)

/-- What one query to the honest environment can do to the state: the clock either stays or moves
to `max now t` on a clock query `t`, and the log either stays or gains one entry `(j, now, x)` of a
service `j` whose window contains `now`. -/
def StepOK (t : (advSpec n D SK S).Domain) (s s' : GState n D S) : Prop :=
  (s'.now = s.now ∨ ∃ t', t = .inr (.inl (.inl t')) ∧ s'.now = max s.now t') ∧
    (s'.log = s.log ∨ ∃ (j : Fin n) (x : Payload n D S), E.start j ≤ s.now ∧ s.now < E.brk j ∧
      s'.log = s.log ++ [(j, s.now, x)])

lemma gameImpl_step_coin (k : ℕ) (y) (hy : y ∈ support ((gameImpl E ks (.inl k)).run s)) :
    StepOK E (.inl k) s y.2 := by
  simp only [gameImpl, envGen_coin, support_map, Set.mem_image] at hy
  obtain ⟨u, -, rfl⟩ := hy
  exact ⟨Or.inl rfl, Or.inl rfl⟩

lemma gameImpl_step_clock (t : ℕ) (y)
    (hy : y ∈ support ((gameImpl E ks (.inr (.inl (.inl t)))).run s)) :
    StepOK E (.inr (.inl (.inl t))) s y.2 := by
  simp only [gameImpl, envGen_clock, support_pure, Set.mem_singleton_iff] at hy
  subst hy
  exact ⟨Or.inr ⟨t, rfl, rfl⟩, Or.inl rfl⟩

lemma gameImpl_step_stamp (j : Fin n) (x : Payload n D S) (y)
    (hy : y ∈ support ((gameImpl E ks (.inr (.inl (.inr (j, x))))).run s)) :
    StepOK E (.inr (.inl (.inr (j, x)))) s y.2 := by
  simp only [gameImpl, envGen_stamp] at hy
  split_ifs at hy with hw
  · simp only [support_map, Set.mem_image] at hy
    obtain ⟨σ, -, rfl⟩ := hy
    exact ⟨Or.inl rfl, Or.inr ⟨j, x, hw.1, hw.2, rfl⟩⟩
  · simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨Or.inl rfl, Or.inl rfl⟩

lemma gameImpl_step_break (j : Fin n) (y)
    (hy : y ∈ support ((gameImpl E ks (.inr (.inr j))).run s)) :
    StepOK E (.inr (.inr j)) s y.2 := by
  simp only [gameImpl, envGen_break, support_pure, Set.mem_singleton_iff] at hy
  subst hy
  exact ⟨Or.inl rfl, Or.inl rfl⟩

/-- Every query to the honest environment is a `StepOK` step. -/
lemma gameImpl_step (t : (advSpec n D SK S).Domain) (y)
    (hy : y ∈ support ((gameImpl E ks t).run s)) : StepOK E t s y.2 := by
  rcases t with k | (t | ⟨j, x⟩) | j
  · exact gameImpl_step_coin E ks s k y hy
  · exact gameImpl_step_clock E ks s t y hy
  · exact gameImpl_step_stamp E ks s j x y hy
  · exact gameImpl_step_break E ks s j y hy

lemma gameImpl_eq_game'Impl_break (i j : Fin n) (hs : s.now < E.brk i) :
    (gameImpl E ks (.inr (.inr j))).run s = (game'Impl E i ks (.inr (.inr j))).run s := by
  simp only [gameImpl, game'Impl, envGen_break]
  by_cases hj : j = i
  · subst hj
    simp [not_le.2 hs]
  · simp [hj]

/-- Before the break time of `i`, the honest environment and the reduction-compatible one (in which
`break i` never returns a key) answer every query alike. -/
lemma gameImpl_eq_game'Impl (i : Fin n) (t : (advSpec n D SK S).Domain) (hs : s.now < E.brk i) :
    (gameImpl E ks t).run s = (game'Impl E i ks t).run s := by
  rcases t with k | (t | ⟨j, x⟩) | j
  · rfl
  · rfl
  · rfl
  · exact gameImpl_eq_game'Impl_break E ks s i j hs

end steps

/-- Before the break time of `i`, the honest environment keeps the clock before `brk i` on every
query other than a clock query to `brk i` or later. -/
lemma gameImpl_now_lt (E : Env n D PK SK S) (ks : Fin n → PK × SK) (i : Fin n)
    (t : (advSpec n D SK S).Domain) (s : GState n D S) (hst : stopAt (E.brk i) t = false)
    (hs : s.now < E.brk i) (y) (hy : y ∈ support ((gameImpl E ks t).run s)) :
    y.2.now < E.brk i := by
  obtain ⟨hnow, -⟩ := gameImpl_step E ks s t y hy
  rcases hnow with h | ⟨t', rfl, h⟩
  · rw [h]; exact hs
  · simp only [stopAt, decide_eq_false_iff_not, not_le] at hst
    rw [h]; exact max_lt hs hst

/-- **The simulation lemma (L5).** Running the adversary's program cut at `brk i` under `B_i`'s
handler, with `B_i`'s signing queries answered by the logged signing oracle under `(pk, sk)` and the
signing log dropped, is exactly running the same cut program in the honest game in which service
`i`'s key pair is `(pk, sk)`: `B_i`'s view of the adversary equals the adversary's view of the game
up to its first clock query to `brk i` or later (when `0 < brk i`). -/
theorem reduction_view_eq (E : Env n D PK SK S) (i : Fin n) (ks : Fin n → PK × SK) (pk : PK)
    (sk : SK) (hb : 0 < E.brk i) {α : Type} (oa : OracleComp (advSpec n D SK S) α) :
    Prod.map id Prod.fst <$>
        (simulateQ (flatImpl E i ks pk sk) (cutWhen (stopAt (E.brk i)) oa)).run (GState.init, []) =
      (simulateQ (gameImpl E (Function.update ks i (pk, sk))) (cutWhen (stopAt (E.brk i)) oa)).run
        GState.init := by
  rw [flatImpl_run_proj]
  exact (run_simulateQ_cutWhen_congr (gameImpl E (Function.update ks i (pk, sk)))
    (game'Impl E i (Function.update ks i (pk, sk))) (stopAt (E.brk i)) (fun s => s.now < E.brk i)
    (fun t s _ hs => gameImpl_eq_game'Impl E _ s i t hs)
    (fun t s hst hs y hy => gameImpl_now_lt E _ i t s hst hs y hy) oa GState.init hb).symm

/-! ### Probability plumbing -/

/-- Monotonicity of an event computation after a common draw, pointwise on the support. -/
lemma prEvent_bind_le_bind {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ prEvent (g a)) :
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) := by
  have := prEvent_bind_mono_of_forall_le_of_support mx f g id id
    (fun a ha => by simpa only [id_map] using h a ha)
  simpa only [id_map] using this

/-! ### The reduction's experiment -/

/-- The run of `B_i` against the logged signing oracle under `(pk, sk)`: sample all keys, then run
the cut adversary under the flattened reduction handler from the initial state and the empty
signing log. -/
lemma runWithSigningOracle_reduction [DecidableEq D] [DecidableEq S] [Inhabited D] [Inhabited S]
    (E : Env n D PK SK S) (i : Fin n) (A : Adversary E) (pk : PK) (sk : SK) :
    (E.sch i).alg.runWithSigningOracle pk sk ((reduction E i A).main pk) =
      keygenAll E >>= fun ks =>
        (fun y => (forgeryOut E i pk y.2.1 y.1, y.2.2)) <$>
          (simulateQ (flatImpl E i ks pk sk)
            (cutWhen (stopAt (E.brk i)) (A.main (Function.update (pubs ks) i pk)))).run
              (GState.init, []) := by
  have hkey := QueryImpl.run_simulateQ_passthrough_add_liftM
    ((E.sch i).alg.signingOracle pk sk) (keygenAll E)
  simp only [SignatureAlg.runWithSigningOracle_def, reduction, simulateQ_bind, WriterT.run_bind']
  erw [hkey]
  simp only [bind_map_left]
  refine bind_congr fun ks => ?_
  rw [QueryImpl.simulateQ_mapStateTBase_run, run_simulateQ_eq_map_flattenStateTWriterT]
  simp [flatImpl, Functor.map_map]


lemma pubs_update (ks : Fin n → PK × SK) (i : Fin n) (y : PK × SK) :
    pubs (Function.update ks i y) = Function.update (pubs ks) i y.1 := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [pubs]
  · simp [pubs, Function.update_of_ne hj]

/-- A visible fresh forgery, with the signing log inside the game log, makes the reduction's
output a fresh, verifying forgery. -/
lemma wins_of_forgeryVisible [DecidableEq D] [DecidableEq S] [Inhabited D] [Inhabited S]
    (E : Env n D PK SK S) (i : Fin n) (pk : PK) (st : GState n D S) (w : QueryLog (sigSpec n D S))
    (out? : Option (D × ℕ × List (Token n S))) (hlog : SigLogged i (st, w))
    (h : ForgeryVisible E i (E.brk i) pk st out?) :
    (forgeryOut E i pk st out?).1 ∉ w.map Sigma.fst ∧
      (E.sch i).vf pk (forgeryOut E i pk st out?).1 (forgeryOut E i pk st out?).2 = true := by
  obtain ⟨c, hc, hf⟩ := h
  unfold forgeryOut
  cases hfind : (visible (E.brk i) st out?).find? (isFreshForgery E i pk st) with
  | none =>
      rw [List.find?_eq_none] at hfind
      exact absurd hf (hfind c hc)
  | some c' =>
      have hc' := List.find?_some hfind
      simp only [isFreshForgery, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at hc'
      obtain ⟨⟨-, hvf⟩, hnot⟩ := hc'
      refine ⟨fun hmem => ?_, hvf⟩
      obtain ⟨e, he, heq⟩ := List.mem_map.1 hmem
      exact hnot (heq ▸ hlog e he)

/-- **L7, first half.** The probability of a visible fresh forgery in the flattened reduction run
(with the challenge key pair drawn first) is at most `B_i`'s EUF-CMA advantage. -/
theorem prEvent_flat_le_unforgeableAdvantage [DecidableEq D] [DecidableEq S] [Inhabited D]
    [Inhabited S] (E : Env n D PK SK S) (i : Fin n) (A : Adversary E) :
    prEvent ((E.sch i).alg.keygen >>= fun y => keygenAll E >>= fun ks =>
      (fun z => ForgeryVisible E i (E.brk i) y.1 z.2.1 z.1) <$>
        (simulateQ (flatImpl E i ks y.1 y.2)
          (cutWhen (stopAt (E.brk i)) (A.main (Function.update (pubs ks) i y.1)))).run
            (GState.init, [])) ≤
      (E.sch i).alg.unforgeableAdvantage ProbCompRuntime.probComp (reduction E i A) := by
  rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.probComp_evalDist,
    ← prEvent_eq_evalDist_singleton]
  simp only [SignatureAlg.unforgeableExperiment, runWithSigningOracle_reduction,
    (E.sch i).verify_eq, map_bind, bind_assoc, bind_map_left, pure_bind, map_pure,
    QueryLog.wasQueried_eq_decide_mem_map_fst]
  refine prEvent_bind_le_bind _ _ _ fun y _ => ?_
  obtain ⟨pk, sk⟩ := y
  refine prEvent_bind_le_bind _ _ _ fun ks _ => ?_
  rw [bind_pure_comp]
  refine prEvent_mono_of_support _ _ _ fun z hz hfv => ?_
  obtain ⟨h1, h2⟩ := wins_of_forgeryVisible E i pk z.2.1 z.2.2 z.1
    (flatImpl_run_sigLogged E i ks pk sk _ z hz) hfv
  simp [h1, h2]

/-- **L7, second half.** By key resampling (L6) and the simulation (F1), the probability of a
visible fresh forgery in the cut game (with the reduction-compatible environment) equals its
probability in the flattened reduction run. -/
theorem prEvent_cut_eq_flat [DecidableEq D] [DecidableEq S] (E : Env n D PK SK S) (i : Fin n)
    (A : Adversary E) :
    prEvent (keygenAll E >>= fun ks =>
      (fun z => ForgeryVisible E i (E.brk i) (ks i).1 z.2 z.1) <$>
        (simulateQ (game'Impl E i ks) (cutWhen (stopAt (E.brk i)) (A.main (pubs ks)))).run
          GState.init) =
    prEvent ((E.sch i).alg.keygen >>= fun y => keygenAll E >>= fun ks =>
      (fun z => ForgeryVisible E i (E.brk i) y.1 z.2.1 z.1) <$>
        (simulateQ (flatImpl E i ks y.1 y.2)
          (cutWhen (stopAt (E.brk i)) (A.main (Function.update (pubs ks) i y.1)))).run
            (GState.init, [])) := by
  have hF1 : ∀ (y : PK × SK) (ks : Fin n → PK × SK),
      (fun z => ForgeryVisible E i (E.brk i) y.1 z.2.1 z.1) <$>
        (simulateQ (flatImpl E i ks y.1 y.2)
          (cutWhen (stopAt (E.brk i)) (A.main (Function.update (pubs ks) i y.1)))).run
            (GState.init, []) =
      (fun z => ForgeryVisible E i (E.brk i) ((Function.update ks i y) i).1 z.2 z.1) <$>
        (simulateQ (game'Impl E i (Function.update ks i y))
          (cutWhen (stopAt (E.brk i)) (A.main (pubs (Function.update ks i y))))).run
            GState.init := by
    intro y ks
    rw [← flatImpl_run_proj E i ks y.1 y.2, pubs_update, Function.update_self, Functor.map_map]
    rfl
  simp only [hF1]
  have hL6 := sampleAll_update_evalDistEq n (fun j => (E.sch j).alg.keygen) i
    (fun ks => (fun z => ForgeryVisible E i (E.brk i) (ks i).1 z.2 z.1) <$>
      (simulateQ (game'Impl E i ks) (cutWhen (stopAt (E.brk i)) (A.main (pubs ks)))).run
        GState.init)
  have := hL6.prEvent_eq id
  simp only [id_map] at this
  exact this.symm

/-- **L7.** The probability of a visible fresh service-`i` forgery in the cut game is at most the
EUF-CMA advantage of `B_i`. -/
theorem prEvent_cut_le_unforgeableAdvantage [DecidableEq D] [DecidableEq S] [Inhabited D]
    [Inhabited S] (E : Env n D PK SK S) (i : Fin n) (A : Adversary E) :
    prEvent (keygenAll E >>= fun ks =>
      (fun z => ForgeryVisible E i (E.brk i) (ks i).1 z.2 z.1) <$>
        (simulateQ (game'Impl E i ks) (cutWhen (stopAt (E.brk i)) (A.main (pubs ks)))).run
          GState.init) ≤
      (E.sch i).alg.unforgeableAdvantage ProbCompRuntime.probComp (reduction E i A) :=
  (prEvent_cut_eq_flat E i A).trans_le (prEvent_flat_le_unforgeableAdvantage E i A)

/-! ### Query budget (N2) -/

section N2

variable (E : Env n D PK SK S) (i : Fin n) (ks : Fin n → PK × SK) (s : GState n D S)

lemma redImpl_bound_coin (k : ℕ) :
    IsQueryBoundP ((redImpl E i ks (.inl k)).run s) (fun t => t.isRight)
      (if isStampOf i (.inl k : (advSpec n D SK S).Domain) = true then 1 else 0) := by
  simp only [redImpl, envGen_coin, isStampOf, Bool.false_eq_true, ite_false]
  exact (isQueryBoundP_map_iff _ _ _).2 (isQueryBoundP_liftM_isRight _)

lemma redImpl_bound_clock (t : ℕ) :
    IsQueryBoundP ((redImpl E i ks (.inr (.inl (.inl t)))).run s) (fun t => t.isRight)
      (if isStampOf i (.inr (.inl (.inl t)) : (advSpec n D SK S).Domain) = true then 1 else 0) := by
  simp only [redImpl, envGen_clock]
  trivial

lemma redImpl_bound_stamp (j : Fin n) (x : Payload n D S) :
    IsQueryBoundP ((redImpl E i ks (.inr (.inl (.inr (j, x))))).run s) (fun t => t.isRight)
      (if isStampOf i (.inr (.inl (.inr (j, x))) : (advSpec n D SK S).Domain) = true then 1
        else 0) := by
  simp only [redImpl, envGen_stamp, isStampOf, decide_eq_true_eq]
  split_ifs with hw hj
  · subst hj
    refine (isQueryBoundP_map_iff _ _ _).2 ?_
    exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  · refine (isQueryBoundP_map_iff _ _ _).2 ?_
    exact isQueryBoundP_liftM_isRight _
  · trivial
  · trivial

lemma redImpl_bound_break (j : Fin n) :
    IsQueryBoundP ((redImpl E i ks (.inr (.inr j))).run s) (fun t => t.isRight)
      (if isStampOf i (.inr (.inr j) : (advSpec n D SK S).Domain) = true then 1 else 0) := by
  simp only [redImpl, envGen_break]
  trivial

/-- Each step of the reduction's handler makes at most one signing query, and none unless it
answers a stamp query to service `i`. -/
lemma redImpl_bound (t : (advSpec n D SK S).Domain) :
    IsQueryBoundP ((redImpl E i ks t).run s) (fun t => t.isRight)
      (if isStampOf i t = true then 1 else 0) := by
  rcases t with k | (t | ⟨j, x⟩) | j
  · exact redImpl_bound_coin E i ks s k
  · exact redImpl_bound_clock E i ks s t
  · exact redImpl_bound_stamp E i ks s j x
  · exact redImpl_bound_break E i ks s j

end N2

/-- **Query budget (N2).** If the adversary, cut at `brk i`, makes at most `q` stamp queries to
service `i` (for every vector of public keys), then `B_i` makes at most `q` signing queries. -/
theorem reduction_isQueryBoundP [DecidableEq D] [DecidableEq S] [Inhabited D] [Inhabited S]
    (E : Env n D PK SK S) (i : Fin n) (A : Adversary E) (q : ℕ)
    (h : ∀ pks, IsQueryBoundP (cutWhen (stopAt (E.brk i)) (A.main pks))
      (fun t => isStampOf i t = true) q) (pk : PK) :
    IsQueryBoundP ((reduction E i A).main pk) (fun t => t.isRight) q := by
  have h0 := isQueryBoundP_liftM_isRight (hs := sigSpec n D S) (keygenAll E)
  have hrun : ∀ ks : Fin n → PK × SK,
      IsQueryBoundP ((simulateQ (redImpl E i ks)
        (cutWhen (stopAt (E.brk i)) (A.main (Function.update (pubs ks) i pk)))).run GState.init >>=
          fun z => pure (forgeryOut E i pk z.2 z.1)) (fun t => t.isRight) q := fun ks =>
    isQueryBoundP_bind (m := 0) (IsQueryBoundP.simulateQ_run_StateT_of_step (h _)
      (fun t s => redImpl_bound E i ks s t) _) (fun z _ => trivial)
  exact (isQueryBoundP_bind h0 fun ks _ => hrun ks).mono (by simp)

end Renewal

end LeanRecords
