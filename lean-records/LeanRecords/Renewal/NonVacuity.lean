/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import LeanRecords.Renewal.Main
import LeanRecords.BatchSignature

/-!
# The renewal game is neither trivially lost nor trivially won

Companion theorems that make the security theorem (`Renewal/Main.lean`) non-vacuous.

* **Completeness (C1, `honest_chainOK`; thesis Definition 4.2 / Theorem 4.1).** The honest client,
  which stamps the datum and then renews the chain at the times of a schedule, ends with a chain
  that the verifier accepts, whenever the policy is conservative (`pol ≤ brk`), every scheme is
  perfectly complete and the schedule renews each link before the policy break time of its
  service. So the verifier's checks are satisfiable. (An honest chain does not *win*: its first
  stamp is logged, so the freshness condition fails.)
* **The win event is reachable (`advantage_forger_eq_one`).** If some service's scheme admits a
  universal forgery (a function producing a verifying signature on every message), an adversary
  that makes no query wins with probability `1` under any policy, conservative ones included,
  whenever `start i ≤ tver < pol i`. By the security theorem the reductions then have total
  EUF-CMA advantage at least `1` (`one_le_sum_reduction_forger`): they capture the forgery.
* **Policy sharpness (C2 / N3, `advantage_backdate_eq_one`).** If the policy is late for some
  service (`brk i < pol i`, with `start i ≤ brk i`) and that service's scheme is perfectly
  complete, an explicit backdating adversary wins with probability `1`: it waits until `brk i`,
  breaks service `i`, and signs a one-link chain claiming that any datum existed at `start i`. The
  same adversary wins with probability `0` under a conservative policy
  (`advantage_backdate_conservative_eq_zero`), and its reduction `B_i` never runs the break: it is
  the reduction of an adversary that only moves the clock to `brk i`
  (`reduction_backdate_eq_idle`).
* **`pol ≤ brk` cannot be dropped (`exists_late_policy_counterexample`).** In a one-service
  instance with a perfectly complete (and forgeable) scheme and a late policy, the backdating
  adversary has advantage `1` while every reduction has EUF-CMA advantage `0`, so the conclusion
  of `advantage_le` fails.

## Main statements

* `LeanRecords.Renewal.honest_chainOK`, `LeanRecords.Renewal.honest_verifies`: completeness.
* `LeanRecords.Renewal.advantage_forger_eq_one`, `one_le_sum_reduction_forger`: reachability.
* `LeanRecords.Renewal.advantage_backdate_eq_one`: a late policy is fatal.
* `LeanRecords.Renewal.advantage_backdate_conservative_eq_zero`,
  `LeanRecords.Renewal.reduction_backdate_eq_idle`: the backdating adversary under a conservative
  policy, and its reduction.
* `LeanRecords.Renewal.exists_late_policy_counterexample`: the policy hypothesis is necessary.

## Main definitions

* `LeanRecords.Renewal.clockQ`, `stampQ`, `breakQ`: single oracle queries.
* `LeanRecords.Renewal.honestLoop`, `honestClient`: the honest client (Protect, then Prolong).
* `LeanRecords.Renewal.ScheduleOK`: a schedule that renews in time.
* `LeanRecords.Renewal.forger`: the universal forger; `backdate`: the backdating adversary;
  `idle`: the adversary that only moves the clock.
-/

open OracleSpec OracleComp ENNReal

namespace LeanRecords

namespace Renewal

variable {n : ℕ} {D PK SK S : Type}

/-! ### Single queries -/

/-- The query `clock t`. -/
def clockQ (t : ℕ) : OracleComp (advSpec n D SK S) Unit :=
  liftM ((advSpec n D SK S).query (.inr (.inl (.inl t))))

/-- The query `stamp (j, x)`. -/
def stampQ (j : Fin n) (x : Payload n D S) : OracleComp (advSpec n D SK S) (Option (ℕ × S)) :=
  liftM ((advSpec n D SK S).query (.inr (.inl (.inr (j, x)))))

/-- The query `break j`. -/
def breakQ (j : Fin n) : OracleComp (advSpec n D SK S) (Option SK) :=
  liftM ((advSpec n D SK S).query (.inr (.inr j)))

section runs

variable (E : Env n D PK SK S) (ks : Fin n → PK × SK) (s : GState n D S)

lemma run_clockQ (t : ℕ) :
    (simulateQ (gameImpl E ks) (clockQ t)).run s = pure ((), { s with now := max s.now t }) := by
  simp only [clockQ, simulateQ_spec_query]
  rfl

lemma run_stampQ (j : Fin n) (x : Payload n D S) :
    (simulateQ (gameImpl E ks) (stampQ j x)).run s =
      if E.start j ≤ s.now ∧ s.now < E.brk j then
        (fun σ => (some (s.now, σ), { s with log := s.log ++ [(j, s.now, x)] })) <$>
          (E.sch j).alg.sign (ks j).1 (ks j).2 (s.now, x)
      else pure (none, s) := by
  simp only [stampQ, simulateQ_spec_query]
  rfl

lemma run_breakQ (j : Fin n) :
    (simulateQ (gameImpl E ks) (breakQ j)).run s =
      pure (if E.brk j ≤ s.now then some (ks j).2 else none, s) := by
  simp only [breakQ, simulateQ_spec_query]
  rfl

/-- A probabilistic computation run by the adversary itself leaves the game state unchanged. -/
lemma run_liftM_prob {α : Type} (p : ProbComp α) :
    (simulateQ (gameImpl E ks) (liftM p : OracleComp (advSpec n D SK S) α)).run s =
      (fun x => (x, s)) <$> p := by
  rw [← liftComp_eq_liftM, QueryImpl.simulateQ_liftComp_left_eq_of_apply _
    ((QueryImpl.id' unifSpec).liftTarget (StateT (GState n D S) ProbComp)) (fun k => ?_),
    simulateQ_liftTarget, simulateQ_id', liftM_run_StateT, bind_pure_comp]
  refine StateT.ext fun s' => ?_
  simp only [QueryImpl.liftTarget_apply, QueryImpl.id'_apply, liftM_run_StateT, bind_pure_comp]
  rfl

end runs

/-! ### C1: honest chains verify -/

/-- The honest client's loop over a schedule of `(service, time)` pairs: move the clock to the
time, ask the service to stamp the datum with the chain so far, and append the returned token. -/
def honestLoop (d : D) :
    List (Fin n × ℕ) → List (Token n S) → OracleComp (advSpec n D SK S) (List (Token n S))
  | [], P => pure P
  | (j, t) :: rest, P => do
      clockQ t
      let r ← stampQ j (d, P)
      match r with
      | some (t', σ) => honestLoop d rest (P ++ [⟨j, t', σ⟩])
      | none => honestLoop d rest P

/-- **The honest client** (thesis Construction 4.1: Protect, then Prolong at each later scheduled
time). It runs the schedule and outputs the datum, the time of the first stamp and the chain. -/
def honestClient (d : D) (sched : List (Fin n × ℕ)) :
    OracleComp (advSpec n D SK S) (D × ℕ × List (Token n S)) := do
  let P ← honestLoop d sched []
  return (d, (sched.head?.map Prod.snd).getD 0, P)

/-- The time against which scheduled stamp `k` must still be valid: the next scheduled time, or
`tver` after the last one. -/
def schedNext (sched : List (Fin n × ℕ)) (tver : ℕ) (k : ℕ) : ℕ :=
  ((sched[k + 1]?).map Prod.snd).getD tver

/-- A schedule that renews in time under the policy `pol` (thesis Definition 4.2): it is
non-empty, and each scheduled stamp `(j, t)` is no earlier than `start j`, no later than the next
scheduled time (or `tver`), and that next time is strictly before `pol j`. -/
def ScheduleOK (E : Env n D PK SK S) (pol : Fin n → ℕ) (tver : ℕ) (sched : List (Fin n × ℕ)) :
    Prop :=
  sched ≠ [] ∧ ∀ (k : ℕ) (hk : k < sched.length), E.start sched[k].1 ≤ sched[k].2 ∧
    sched[k].2 ≤ schedNext sched tver k ∧ schedNext sched tver k < pol sched[k].1

/-- What the honest loop produces, run from state `s` on a schedule whose stamps all fall in
their services' windows, in non-decreasing time order, starting no earlier than `s.now`: the old
chain `P` extended by one token per scheduled stamp, with the scheduled services and times, each
signature an honest signature on its link message, and the clock at the last scheduled time. -/
theorem honestLoop_spec (E : Env n D PK SK S) (ks : Fin n → PK × SK) (d : D) :
    ∀ (rest : List (Fin n × ℕ)) (P : List (Token n S)) (s : GState n D S),
      (∀ (k : ℕ) (hk : k < rest.length), E.start rest[k].1 ≤ rest[k].2 ∧
        rest[k].2 < E.brk rest[k].1) →
      (∀ (k : ℕ) (hk : k + 1 < rest.length), rest[k].2 ≤ rest[k + 1].2) →
      (∀ h : 0 < rest.length, s.now ≤ rest[0].2) →
      ∀ z ∈ support ((simulateQ (gameImpl E ks) (honestLoop d rest P)).run s),
        z.1.take P.length = P ∧
        (z.1.drop P.length).map (fun τ => (τ.svc, τ.time)) = rest ∧
        (∀ (k : ℕ) (hk : k < z.1.length), P.length ≤ k →
          z.1[k].sig ∈ support ((E.sch z.1[k].svc).alg.sign (ks z.1[k].svc).1 (ks z.1[k].svc).2
            (linkMsg d z.1 k z.1[k]))) ∧
        z.2.now = ((rest.getLast?).map Prod.snd).getD s.now
  | [], P, s, _, _, _, z, hz => by
      simp only [honestLoop, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      refine ⟨List.take_length, by simp, fun k hk hle => absurd hk (by simpa using hle), by simp⟩
  | (j, t) :: rest, P, s, hwin, hmono, hfirst, z, hz => by
      have hst : s.now ≤ t := hfirst (by simp)
      obtain ⟨hstart, hbrk⟩ := hwin 0 (by simp)
      simp only [List.getElem_cons_zero] at hstart hbrk
      simp only [honestLoop, simulateQ_bind, StateT.run_bind, run_clockQ, pure_bind,
        max_eq_right hst, run_stampQ] at hz
      simp only [hstart, hbrk, and_self, ite_true, bind_map_left, mem_support_bind_iff] at hz
      obtain ⟨σ, hσ, hz⟩ := hz
      set P₁ := P ++ [(⟨j, t, σ⟩ : Token n S)] with hP₁
      obtain ⟨htake, hdrop, hsig, hnow⟩ := honestLoop_spec E ks d rest P₁ _
        (fun k hk => hwin (k + 1) (by simpa using hk))
        (fun k hk => hmono (k + 1) (by simpa using hk))
        (fun h => by simpa using hmono 0 (by simpa using h)) z hz
      obtain ⟨R, hR⟩ : ∃ R, z.1 = P₁ ++ R := by
        have h := List.take_append_drop P₁.length z.1
        rw [htake] at h
        exact ⟨_, h.symm⟩
      have hRmap : R.map (fun τ => (τ.svc, τ.time)) = rest := by
        rw [← hdrop, hR, List.drop_left]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hR, hP₁, List.append_assoc, List.take_left]
      · rw [hR, hP₁, List.append_assoc, List.drop_left]
        simpa using hRmap
      · intro k hk hle
        rcases Nat.lt_or_ge k P₁.length with hk' | hk'
        · have hkP : k = P.length := by simp [hP₁] at hk'; omega
          subst hkP
          have hzk : z.1[P.length] = ⟨j, t, σ⟩ := by simp [hR, hP₁]
          have hzt : z.1.take P.length = P := by
            rw [hR, hP₁, List.append_assoc, List.take_left]
          simp only [hzk, linkMsg, hzt]
          exact hσ
        · exact hsig k hk hk'
      · rw [hnow]
        cases hl : rest.getLast? with
        | none =>
            rw [List.getLast?_eq_none_iff] at hl
            subst hl
            simp
        | some a => simp [List.getLast?_cons, hl]

/-- **Paper 2, result 3, completeness (C1; thesis Definition 4.2 / Theorem 4.1).** If the policy is
conservative, every scheme is perfectly complete and the schedule renews in time, then every run of
the honest client (under every key vector that key generation can output) ends no later than
`tver` with a chain that the verifier accepts. -/
theorem honest_chainOK (E : Env n D PK SK S) (pol : Fin n → ℕ) (hpol : ∀ i, pol i ≤ E.brk i)
    (hcomp : ∀ i, (E.sch i).alg.PerfectlyComplete ProbCompRuntime.probComp) (d : D) (tver : ℕ)
    (sched : List (Fin n × ℕ)) (hsched : ScheduleOK E pol tver sched) :
    ∀ ks ∈ support (keygenAll E),
      ∀ z ∈ support ((simulateQ (gameImpl E ks) (honestClient d sched)).run GState.init),
        z.2.now ≤ tver ∧ ChainOK E pol (pubs ks) tver z.1.1 z.1.2.1 z.1.2.2 := by
  intro ks hks z hz
  obtain ⟨hne, hok⟩ := hsched
  simp only [honestClient, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  have hlen : 0 < sched.length := List.length_pos_of_ne_nil hne
  obtain ⟨-, hdrop, hsig, hnow⟩ := honestLoop_spec E ks d sched [] GState.init
    (fun k hk => ⟨(hok k hk).1, lt_of_le_of_lt (hok k hk).2.1
      (lt_of_lt_of_le (hok k hk).2.2 (hpol _))⟩)
    (fun k hk => by simpa [schedNext, List.getElem?_eq_getElem hk] using (hok k (by omega)).2.1)
    (fun _ => Nat.zero_le _) y hy
  simp only [List.length_nil, List.drop_zero] at hdrop
  set Z := y.1 with hZ
  have hZlen : Z.length = sched.length := by rw [← hdrop, List.length_map]
  have hZk : ∀ (k : ℕ) (hk : k < Z.length),
      Z[k].svc = (sched[k]'(hZlen ▸ hk)).1 ∧ Z[k].time = (sched[k]'(hZlen ▸ hk)).2 := by
    intro k hk
    have := congrArg (fun l => l[k]?) hdrop
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (hZlen ▸ hk), Option.map_some, Option.some.injEq] at this
    exact ⟨by rw [← this], by rw [← this]⟩
  have hnext : ∀ k, nextTime Z tver k = schedNext sched tver k := by
    intro k
    simp only [nextTime, schedNext, ← hdrop, List.getElem?_map, Option.map_map]
    rfl
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · -- the clock ends at the last scheduled time, which is at most `tver`
    have hlast := (hok (sched.length - 1) (by omega)).2.1
    have hsn : schedNext sched tver (sched.length - 1) = tver := by
      simp [schedNext, List.getElem?_eq_none (show sched.length ≤ sched.length - 1 + 1 by omega)]
    rw [hsn] at hlast
    rw [hnow, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simpa using hlast
  · -- the first link has the claimed time
    have h0 : 0 < Z.length := hZlen ▸ hlen
    show Z.head?.map Token.time = some ((sched.head?.map Prod.snd).getD 0)
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0, Option.map_some, (hZk 0 h0).2,
      List.head?_eq_getElem?, List.getElem?_eq_getElem hlen]
    rfl
  · obtain ⟨hsvc, -⟩ := hZk k hk
    obtain ⟨h1, h2, h3⟩ := hok k (hZlen ▸ hk)
    refine ⟨?_, ?_, ?_⟩
    · have hc := (perfectlyComplete_iff_forall_mem_support _).1 (hcomp Z[k].svc)
        _ _ (mem_support_sampleAll _ ks hks Z[k].svc) _ _ (hsig k hk (Nat.zero_le _))
      simp only [(E.sch _).verify_eq, support_pure, Set.mem_singleton_iff, forall_eq] at hc
      exact hc
    · rw [hnext, hsvc]; exact h1.trans h2
    · rw [hnext, hsvc]; exact h3

/-- **C1, probability form.** Under the hypotheses of `honest_chainOK`, the honest client's run
(with freshly generated keys) ends no later than `tver` with an accepted chain with probability
`1`. -/
theorem honest_verifies (E : Env n D PK SK S) (pol : Fin n → ℕ) (hpol : ∀ i, pol i ≤ E.brk i)
    (hcomp : ∀ i, (E.sch i).alg.PerfectlyComplete ProbCompRuntime.probComp) (d : D) (tver : ℕ)
    (sched : List (Fin n × ℕ)) (hsched : ScheduleOK E pol tver sched) :
    Pr{let x ← (keygenAll E >>= fun ks => (fun z => (ks, z)) <$>
        (simulateQ (gameImpl E ks) (honestClient d sched)).run GState.init)}[
      x.2.2.now ≤ tver ∧ ChainOK E pol (pubs x.1) tver x.2.1.1 x.2.1.2.1 x.2.1.2.2] = 1 := by
  refine (prEvent_eq_one_iff _ _).2 fun x hx => ?_
  simp only [mem_support_bind_iff, support_map, Set.mem_image] at hx
  obtain ⟨ks, hks, z, hz, rfl⟩ := hx
  exact honest_chainOK E pol hpol hcomp d tver sched hsched ks hks z hz

/-! ### C2: a late policy is fatal -/

/-- **The backdating adversary** against service `i`, for the datum `d`. It moves the clock to
`brk i`, breaks service `i`, signs `(start i, (d, []))` itself with the stolen key and outputs the
one-link chain `(d, start i, [⟨i, start i, σ⟩])`. It never asks for a stamp. -/
def backdate (E : Env n D PK SK S) (i : Fin n) (d : D) : Adversary E where
  main pks := do
    clockQ (E.brk i)
    let r ← breakQ i
    match r with
    | some sk => do
        let σ ← (liftM ((E.sch i).alg.sign (pks i) sk (E.start i, (d, []))) :
          OracleComp (advSpec n D SK S) S)
        return (d, E.start i, [⟨i, E.start i, σ⟩])
    | none => return (d, E.start i, [])

/-- **Paper 2, result 3, policy sharpness (C2 / N3).** If the verifier's policy for some service
`i` is later than its break time (`brk i < pol i`), with `start i ≤ brk i`, and `i`'s scheme is
perfectly complete, then the backdating adversary wins the game at verification time `brk i` with
probability `1`, for any datum `d`: it obtains an accepted chain claiming that `d` existed at
`start i`, although nothing was ever stamped. -/
theorem advantage_backdate_eq_one [DecidableEq D] [DecidableEq S] (E : Env n D PK SK S)
    (pol : Fin n → ℕ) (i : Fin n) (d : D) (hlate : E.brk i < pol i) (hstart : E.start i ≤ E.brk i)
    (hcomp : (E.sch i).alg.PerfectlyComplete ProbCompRuntime.probComp) :
    advantage E pol (backdate E i d) (E.brk i) = 1 := by
  rw [perfectlyComplete_iff_forall_mem_support] at hcomp
  rw [advantage, ← prEvent_eq_evalDist_singleton, prEvent_eq_one_iff]
  intro b hb
  simp only [experiment, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨ks, hks, z, hz, rfl⟩ := hb
  have hki := mem_support_sampleAll _ ks hks i
  simp only [backdate, simulateQ_bind, StateT.run_bind, run_clockQ, pure_bind, run_breakQ,
    GState.init, Nat.zero_max, le_refl, ite_true] at hz
  simp only [run_liftM_prob, simulateQ_pure, StateT.run_pure, bind_map_left,
    support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff, exists_prop] at hz
  obtain ⟨σ, hσ, rfl⟩ := hz
  have hvf : (E.sch i).vf (ks i).1 (E.start i, (d, [])) σ = true := by
    have := hcomp _ _ hki _ _ hσ
    simp only [(E.sch i).verify_eq, support_pure, Set.mem_singleton_iff, forall_eq] at this
    exact this
  simp only [decide_eq_true_eq]
  refine ⟨le_refl _, ⟨by simp, fun j hj => ?_⟩, by simp⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hj
  subst hj
  refine ⟨?_, ?_, ?_⟩
  · simpa [linkMsg, pubs] using hvf
  · simpa [nextTime] using hstart
  · simpa [nextTime] using hlate

/-- The backdating adversary loses under a conservative policy: the same adversary that wins with
probability `1` under a late policy (`advantage_backdate_eq_one`) wins with probability `0` once
`pol i ≤ brk i`. -/
theorem advantage_backdate_conservative_eq_zero [DecidableEq D] [DecidableEq S]
    (E : Env n D PK SK S) (pol : Fin n → ℕ) (i : Fin n) (d : D) (hpol : pol i ≤ E.brk i) :
    advantage E pol (backdate E i d) (E.brk i) = 0 := by
  rw [advantage, ← prEvent_eq_evalDist_singleton]
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun b hb => ?_
  simp only [experiment, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨ks, -, z, hz, rfl⟩ := hb
  simp only [backdate, simulateQ_bind, StateT.run_bind, run_clockQ, pure_bind, run_breakQ,
    GState.init, Nat.zero_max, le_refl, ite_true] at hz
  simp only [run_liftM_prob, simulateQ_pure, StateT.run_pure, bind_map_left,
    support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff, exists_prop] at hz
  obtain ⟨σ, -, rfl⟩ := hz
  simp only [decide_eq_true_eq]
  rintro ⟨-, ⟨-, hP⟩, -⟩
  have h := (hP 0 (by simp)).2.2
  simp [nextTime] at h
  omega

/-- The adversary that only moves the clock to `brk i` and then outputs an empty chain. -/
def idle (E : Env n D PK SK S) (i : Fin n) (d : D) : Adversary E where
  main _ := do
    clockQ (E.brk i)
    return (d, E.start i, [])

/-- The backdating adversary's cut at `brk i` is empty: it stops at its first query. -/
lemma cutWhen_backdate (E : Env n D PK SK S) (i : Fin n) (d : D) (pks : Fin n → PK) :
    cutWhen (stopAt (E.brk i)) ((backdate E i d).main pks) = pure none := by
  simp only [backdate, clockQ]
  rw [cutWhen_query_bind]
  simp [stopAt]

/-- **N1 in action.** The reduction `B_i` for the backdating adversary, which breaks service `i`,
is the reduction for the adversary that only moves the clock to `brk i`: `B_i` never runs the
break. -/
theorem reduction_backdate_eq_idle [DecidableEq D] [DecidableEq S] [Inhabited D] [Inhabited S]
    (E : Env n D PK SK S) (i : Fin n) (d : D) :
    reduction E i (backdate E i d) = reduction E i (idle E i d) := by
  refine reduction_eq_of_cut_eq E i _ _ fun pks => ?_
  rw [cutWhen_backdate]
  simp only [idle, clockQ]
  rw [cutWhen_query_bind]
  simp [stopAt]

/-! ### The win event is reachable -/

/-- **A universal forger** for service `i`, given a forging function `f` (a signature for any
message under any public key): it makes no query and outputs the one-link chain claiming that `d`
existed at time `t`, signed by `f`. -/
def forger (E : Env n D PK SK S) (i : Fin n) (f : PK → Msg n D S → S) (d : D) (t : ℕ) :
    Adversary E where
  main pks := pure (d, t, [⟨i, t, f (pks i) (t, (d, []))⟩])

/-- **Paper 2, result 3, non-vacuity: the win event is reachable.** If service `i`'s scheme admits
a universal forgery `f` (under every public key that key generation can output), the forger wins
with probability `1` at every verification time with `start i ≤ tver < pol i`, under any policy
(conservative ones included), for any datum and claimed time. -/
theorem advantage_forger_eq_one [DecidableEq D] [DecidableEq S] (E : Env n D PK SK S)
    (pol : Fin n → ℕ) (i : Fin n) (f : PK → Msg n D S → S) (d : D) (t tver : ℕ)
    (hf : ∀ y ∈ support (E.sch i).alg.keygen, ∀ msg, (E.sch i).vf y.1 msg (f y.1 msg) = true)
    (hstart : E.start i ≤ tver) (hpol : tver < pol i) :
    advantage E pol (forger E i f d t) tver = 1 := by
  rw [advantage, ← prEvent_eq_evalDist_singleton, prEvent_eq_one_iff]
  intro b hb
  simp only [experiment, forger, simulateQ_pure, StateT.run_pure, pure_bind,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨ks, hks, rfl⟩ := hb
  have hvf := hf _ (mem_support_sampleAll _ ks hks i) (t, (d, []))
  simp only [decide_eq_true_eq]
  refine ⟨Nat.zero_le _, ⟨rfl, fun j hj => ?_⟩, by simp [GState.init]⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hj
  subst hj
  refine ⟨?_, ?_, ?_⟩
  · simpa [linkMsg, pubs] using hvf
  · simpa [nextTime] using hstart
  · simpa [nextTime] using hpol

/-- **The reductions capture the forgery.** Under a conservative policy, a universal forgery for a
service `i` with `start i ≤ tver < pol i` forces the reductions' EUF-CMA advantages to sum to at
least `1` (by `advantage_forger_eq_one` and `advantage_le`). -/
theorem one_le_sum_reduction_forger [DecidableEq D] [DecidableEq S] [Inhabited D] [Inhabited S]
    (E : Env n D PK SK S) (pol : Fin n → ℕ) (hpolb : ∀ j, pol j ≤ E.brk j) (i : Fin n)
    (f : PK → Msg n D S → S) (d : D) (t tver : ℕ)
    (hf : ∀ y ∈ support (E.sch i).alg.keygen, ∀ msg, (E.sch i).vf y.1 msg (f y.1 msg) = true)
    (hstart : E.start i ≤ tver) (hpol : tver < pol i) :
    1 ≤ ∑ j ∈ Finset.univ.filter (fun j => E.start j ≤ tver),
      (E.sch j).alg.unforgeableAdvantage ProbCompRuntime.probComp
        (reduction E j (forger E i f d t)) :=
  (advantage_forger_eq_one E pol i f d t tver hf hstart hpol).symm.le.trans
    (advantage_le E pol hpolb _ tver)

/-! ### The policy hypothesis cannot be dropped -/

namespace Toy

/-- A toy scheme on the messages of a one-service game with data `Unit` and signatures `Bool`:
trivial keys, `sign` returns `true`, and a signature verifies iff it is `true`. It is perfectly
complete (and forgeable by anyone), and the reductions' default signature `false` never
verifies. -/
def sig : DetSig (Msg 1 Unit Bool) Unit Unit Bool where
  alg := { keygen := pure ((), ()), sign := fun _ _ _ => pure true, verify := fun _ _ σ => pure σ }
  vf _ _ σ := σ
  verify_eq _ _ _ := rfl

/-- One service, with window `[0, 5)`. -/
def env : Env 1 Unit Unit Unit Bool where
  sch _ := sig
  start _ := 0
  brk _ := 5

lemma sig_complete : sig.alg.PerfectlyComplete ProbCompRuntime.probComp :=
  (perfectlyComplete_iff_forall_mem_support _).2 fun _ _ _ _ σ hσ v hv => by
    simp only [sig, support_pure, Set.mem_singleton_iff] at hσ hv
    rw [hv, hσ]

/-- In the toy, `B_0` for the backdating adversary has EUF-CMA advantage `0`: it is cut at once
and outputs the default pair, whose signature `false` does not verify. -/
lemma reduction_backdate_zero :
    (env.sch 0).alg.unforgeableAdvantage ProbCompRuntime.probComp
      (reduction env 0 (backdate env 0 ())) = 0 := by
  rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.probComp_evalDist,
    ← prEvent_eq_evalDist_singleton]
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun b hb => ?_
  simp only [SignatureAlg.unforgeableExperiment, runWithSigningOracle_reduction, cutWhen_backdate,
    simulateQ_pure, StateT.run_pure, map_pure] at hb
  simp [env, sig, forgeryOut, visible, GState.init, keygenAll, sampleAll] at hb
  rw [hb]
  decide

end Toy

/-- **Paper 2, result 3, non-vacuity: the hypothesis `pol ≤ brk` of `advantage_le` cannot be
dropped.** There are an environment (one service with window `[0, 5)` and a perfectly complete
scheme), a policy that is late for every service, an adversary (the backdating adversary) and a
verification time for which the advantage is `1` while every reduction `B_i` has EUF-CMA
advantage `0`; so the conclusion of `advantage_le` fails. -/
theorem exists_late_policy_counterexample :
    ∃ (E : Env 1 Unit Unit Unit Bool) (pol : Fin 1 → ℕ) (A : Adversary E) (tver : ℕ),
      (∀ i, E.brk i < pol i) ∧ (∀ i, (E.sch i).alg.PerfectlyComplete ProbCompRuntime.probComp) ∧
      advantage E pol A tver = 1 ∧
      ∑ i ∈ Finset.univ.filter (fun i => E.start i ≤ tver),
        (E.sch i).alg.unforgeableAdvantage ProbCompRuntime.probComp (reduction E i A) = 0 := by
  refine ⟨Toy.env, fun _ => 6, backdate Toy.env 0 (), 5, fun _ => show 5 < 6 by decide,
    fun _ => Toy.sig_complete,
    advantage_backdate_eq_one Toy.env (fun _ => 6) 0 () (by decide) (by decide) Toy.sig_complete,
    ?_⟩
  refine Finset.sum_eq_zero fun i _ => ?_
  fin_cases i
  exact Toy.reduction_backdate_zero

end Renewal

end LeanRecords
