/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import LeanRecords.Renewal.HashMain
import LeanRecords.BatchSignature

/-!
# The hashed renewal game is neither trivially lost nor trivially won (R3b companions)

The companions of the R3b bound (`Renewal/HashMain.lean`), as `Renewal/NonVacuity.lean` gives
them for R3a.

* **Completeness (`hhonest_chainOK`, `hhonest_verifies`).** The honest client, which stamps the
  datum under a hash and renews the chain (re-hashing the datum with the chain so far) at the
  services, hashes and times of a schedule, ends with a chain that the hashed verifier accepts,
  whenever the signature policy is conservative (`pol ≤ brk`), every scheme is perfectly complete,
  and the schedule renews each link before the signature policy of its service and the hash
  policy of its hash. This holds for every vector of hash keys.
* **Late signature policy (`hadvantage_backdate_eq_one`).** If the signature policy is late for a
  service `i` (`brk i < pol i`, with `start i ≤ brk i`), its scheme is perfectly complete, and some
  hash `h` is still trusted at `brk i` (`brk i < hpol h`), the backdating adversary wins with
  probability `1`: it waits until `brk i`, breaks service `i`, and signs a one-link chain under
  `h` claiming that any datum existed at `start i`.
* **Late hash policy (`hadvantage_collide_eq_one`).** If the hash policy is late for a hash `h`
  (`hbrk h < hpol h`), some service `i` can stamp at its start time `start i ≤ hbrk h`, its
  signature is still trusted at `hbrk h` (`hbrk h < pol i`), its scheme is perfectly complete, and
  every key of `h` gives `(d', [])` a second preimage of `(d, [])` (a function `f` of the key),
  then an adversary that stamps `(d', [])` at `start i`, moves the clock to `hbrk h` and reuses the
  token for `(d, [])` wins with probability `1` at verification time `hbrk h`.
* **`hpol ≤ hbrk` cannot be dropped (`exists_late_hash_policy_counterexample`).** In a one-service,
  one-hash instance with a constant hash, a conservative signature policy and a late hash policy,
  an adversary of the same kind (it stamps `(false, [])` at time `0`, moves the clock to the hash
  break time and reuses the token for `(true, [])`) wins with probability `1`, while `B_0` and the
  collision finder `C_0` (which is cut at the hash's break time, before the claim is shown) both
  have advantage `0`; so the conclusion of `hadvantage_le` fails.

## Main definitions

* `LeanRecords.Renewal.Hashed.hclockQ`, `hstampQ`, `hbreakQ`: single oracle queries.
* `LeanRecords.Renewal.Hashed.hhonestLoop`, `hhonestClient`, `HScheduleOK`: the honest client.
* `LeanRecords.Renewal.Hashed.hbackdate`: the backdating adversary; `hcollide`: the adversary
  that reuses a token for a second preimage after the hash's break time.

## Main statements

* `LeanRecords.Renewal.Hashed.hhonest_chainOK`, `hhonest_verifies`: completeness.
* `LeanRecords.Renewal.Hashed.hadvantage_backdate_eq_one`: a late signature policy is fatal.
* `LeanRecords.Renewal.Hashed.hadvantage_collide_eq_one`: a late hash policy is fatal.
* `LeanRecords.Renewal.Hashed.exists_late_hash_policy_counterexample`: `hpol ≤ hbrk` is necessary.
-/

open OracleSpec OracleComp ENNReal CollisionResistance

namespace LeanRecords

namespace Renewal

namespace Hashed

variable {n m : ℕ} {D PK SK S K Dg : Type}

/-! ### Single queries -/

/-- The query `clock t`. -/
def hclockQ (t : ℕ) : OracleComp (hadvSpec n m D Dg SK S) Unit :=
  liftM ((hadvSpec n m D Dg SK S).query (.inr (.inl (.inl t))))

/-- The query `stamp (j, h, x)`. -/
def hstampQ (j : Fin n) (h : Fin m) (x : HPayload n m D Dg S) :
    OracleComp (hadvSpec n m D Dg SK S) (Option (ℕ × S)) :=
  liftM ((hadvSpec n m D Dg SK S).query (.inr (.inl (.inr (j, h, x)))))

/-- The query `break j`. -/
def hbreakQ (j : Fin n) : OracleComp (hadvSpec n m D Dg SK S) (Option SK) :=
  liftM ((hadvSpec n m D Dg SK S).query (.inr (.inr j)))

section runs

variable (E : HEnv n m D PK SK S K Dg) (ks : Fin n → PK × SK) (hks : Fin m → K)
  (s : HState n m D Dg S)

lemma run_hclockQ (t : ℕ) :
    (simulateQ (hgameImpl E ks hks) (hclockQ t)).run s =
      pure ((), { s with now := max s.now t }) := by
  simp only [hclockQ, simulateQ_spec_query]
  rfl

lemma run_hstampQ (j : Fin n) (h : Fin m) (x : HPayload n m D Dg S) :
    (simulateQ (hgameImpl E ks hks) (hstampQ j h x)).run s =
      if E.start j ≤ s.now ∧ s.now < E.brk j then
        (fun σ => (some (s.now, σ), { s with log := s.log ++ [(j, s.now, h, x)] })) <$>
          (E.sch j).alg.sign (ks j).1 (ks j).2 (s.now, h, E.H hks h x)
      else pure (none, s) := by
  simp only [hstampQ, simulateQ_spec_query]
  rfl

lemma run_hbreakQ (j : Fin n) :
    (simulateQ (hgameImpl E ks hks) (hbreakQ j)).run s =
      pure (if E.brk j ≤ s.now then some (ks j).2 else none, s) := by
  simp only [hbreakQ, simulateQ_spec_query]
  rfl

/-- A probabilistic computation run by the adversary itself leaves the game state unchanged. -/
lemma run_hliftM_prob {α : Type} (p : ProbComp α) :
    (simulateQ (hgameImpl E ks hks) (liftM p : OracleComp (hadvSpec n m D Dg SK S) α)).run s =
      (fun x => (x, s)) <$> p := by
  rw [← liftComp_eq_liftM, QueryImpl.simulateQ_liftComp_left_eq_of_apply _
    ((QueryImpl.id' unifSpec).liftTarget (StateT (HState n m D Dg S) ProbComp)) (fun k => ?_),
    simulateQ_liftTarget, simulateQ_id', liftM_run_StateT, bind_pure_comp]
  refine StateT.ext fun s' => ?_
  simp only [QueryImpl.liftTarget_apply, QueryImpl.id'_apply, liftM_run_StateT, bind_pure_comp]
  rfl

end runs

/-! ### Completeness -/

/-- The honest client's loop over a schedule of `(service, hash, time)` triples: move the clock to
the time, ask the service to stamp the datum with the chain so far under the hash, and append the
returned token, with the digest the client computes itself. -/
def hhonestLoop (E : HEnv n m D PK SK S K Dg) (hks : Fin m → K) (d : D) :
    List (Fin n × Fin m × ℕ) → List (HToken n m Dg S) →
      OracleComp (hadvSpec n m D Dg SK S) (List (HToken n m Dg S))
  | [], P => pure P
  | (j, a, t) :: rest, P => do
      hclockQ t
      let r ← hstampQ j a (d, P)
      match r with
      | some (t', σ) => hhonestLoop E hks d rest (P ++ [⟨j, t', a, E.H hks a (d, P), σ⟩])
      | none => hhonestLoop E hks d rest P

/-- **The honest client** (PST 2016 Construction 1: Protect, then Prolong at each later scheduled
time, each time under the scheduled hash). It runs the schedule and outputs the datum, the time of
the first stamp and the chain. -/
def hhonestClient (E : HEnv n m D PK SK S K Dg) (hks : Fin m → K) (d : D)
    (sched : List (Fin n × Fin m × ℕ)) :
    OracleComp (hadvSpec n m D Dg SK S) (D × ℕ × List (HToken n m Dg S)) := do
  let P ← hhonestLoop E hks d sched []
  return (d, (sched.head?.map fun e => e.2.2).getD 0, P)

/-- The next scheduled time, or `tver` after the last one. -/
def hschedNext (sched : List (Fin n × Fin m × ℕ)) (tver : ℕ) (k : ℕ) : ℕ :=
  ((sched[k + 1]?).map fun e => e.2.2).getD tver

/-- A schedule that renews in time under the policies `pol` and `hpol`: it is non-empty, and each
scheduled stamp `(j, a, t)` is no earlier than `start j`, no later than the next scheduled time (or
`tver`), and that next time is strictly before `pol j` and `hpol a`. -/
def HScheduleOK (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ) (hpol : Fin m → ℕ) (tver : ℕ)
    (sched : List (Fin n × Fin m × ℕ)) : Prop :=
  sched ≠ [] ∧ ∀ (k : ℕ) (hk : k < sched.length), E.start sched[k].1 ≤ sched[k].2.2 ∧
    sched[k].2.2 ≤ hschedNext sched tver k ∧ hschedNext sched tver k < pol sched[k].1 ∧
    hschedNext sched tver k < hpol sched[k].2.1

/-- What the honest loop produces, run from state `s` on a schedule whose stamps all fall in their
services' windows, in non-decreasing time order, starting no earlier than `s.now`: the old chain
`P` extended by one token per scheduled stamp, with the scheduled services, hashes and times, each
digest the hash of the datum with the chain before it, each signature an honest signature on its
message, and the clock at the last scheduled time. -/
theorem hhonestLoop_spec (E : HEnv n m D PK SK S K Dg) (ks : Fin n → PK × SK) (hks : Fin m → K)
    (d : D) :
    ∀ (rest : List (Fin n × Fin m × ℕ)) (P : List (HToken n m Dg S)) (s : HState n m D Dg S),
      (∀ (k : ℕ) (hk : k < rest.length), E.start rest[k].1 ≤ rest[k].2.2 ∧
        rest[k].2.2 < E.brk rest[k].1) →
      (∀ (k : ℕ) (hk : k + 1 < rest.length), rest[k].2.2 ≤ rest[k + 1].2.2) →
      (∀ h : 0 < rest.length, s.now ≤ rest[0].2.2) →
      ∀ z ∈ support ((simulateQ (hgameImpl E ks hks) (hhonestLoop E hks d rest P)).run s),
        z.1.take P.length = P ∧
        (z.1.drop P.length).map (fun τ => (τ.svc, τ.alg, τ.time)) = rest ∧
        (∀ (k : ℕ) (hk : k < z.1.length), P.length ≤ k →
          z.1[k].digest = E.H hks z.1[k].alg (d, z.1.take k) ∧
          z.1[k].sig ∈ support ((E.sch z.1[k].svc).alg.sign (ks z.1[k].svc).1
            (ks z.1[k].svc).2 (z.1[k].time, z.1[k].alg, z.1[k].digest))) ∧
        z.2.now = ((rest.getLast?).map fun e => e.2.2).getD s.now
  | [], P, s, _, _, _, z, hz => by
      simp only [hhonestLoop, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      refine ⟨List.take_length, by simp, fun k hk hle => absurd hk (by simpa using hle), by simp⟩
  | (j, a, t) :: rest, P, s, hwin, hmono, hfirst, z, hz => by
      have hst : s.now ≤ t := hfirst (by simp)
      obtain ⟨hstart, hbrk⟩ := hwin 0 (by simp)
      simp only [List.getElem_cons_zero] at hstart hbrk
      simp only [hhonestLoop, simulateQ_bind, StateT.run_bind, run_hclockQ, pure_bind,
        max_eq_right hst, run_hstampQ] at hz
      simp only [hstart, hbrk, and_self, ite_true, bind_map_left, mem_support_bind_iff] at hz
      obtain ⟨σ, hσ, hz⟩ := hz
      set P₁ := P ++ [(⟨j, t, a, E.H hks a (d, P), σ⟩ : HToken n m Dg S)] with hP₁
      obtain ⟨htake, hdrop, hsig, hnow⟩ := hhonestLoop_spec E ks hks d rest P₁ _
        (fun k hk => hwin (k + 1) (by simpa using hk))
        (fun k hk => hmono (k + 1) (by simpa using hk))
        (fun h => by simpa using hmono 0 (by simpa using h)) z hz
      obtain ⟨R, hR⟩ : ∃ R, z.1 = P₁ ++ R := by
        have h' := List.take_append_drop P₁.length z.1
        rw [htake] at h'
        exact ⟨_, h'.symm⟩
      have hRmap : R.map (fun τ => (τ.svc, τ.alg, τ.time)) = rest := by
        rw [← hdrop, hR, List.drop_left]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hR, hP₁, List.append_assoc, List.take_left]
      · rw [hR, hP₁, List.append_assoc, List.drop_left]
        simpa using hRmap
      · intro k hk hle
        rcases Nat.lt_or_ge k P₁.length with hk' | hk'
        · have hkP : k = P.length := by simp [hP₁] at hk'; omega
          subst hkP
          have hzk : z.1[P.length] = ⟨j, t, a, E.H hks a (d, P), σ⟩ := by simp [hR, hP₁]
          have hzt : z.1.take P.length = P := by
            rw [hR, hP₁, List.append_assoc, List.take_left]
          constructor
          · simp only [hzk, hzt]
          · simp only [hzk]
            exact hσ
        · exact hsig k hk hk'
      · rw [hnow]
        cases hl : rest.getLast? with
        | none =>
            rw [List.getLast?_eq_none_iff] at hl
            subst hl
            simp
        | some e => simp [List.getLast?_cons, hl]

/-- **Paper 2, result 3, part R3b, completeness.** If the signature policy is conservative, every
scheme is perfectly complete and the schedule renews in time under both policies, then every run
of the honest client (under every signature key vector that key generation can output, and every
vector of hash keys) ends no later than `tver` with a chain that the hashed verifier accepts. -/
theorem hhonest_chainOK (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ) (hpol : Fin m → ℕ)
    (hpolb : ∀ i, pol i ≤ E.brk i)
    (hcomp : ∀ i, (E.sch i).alg.PerfectlyComplete ProbCompRuntime.probComp) (d : D) (tver : ℕ)
    (sched : List (Fin n × Fin m × ℕ)) (hsched : HScheduleOK E pol hpol tver sched) :
    ∀ ks ∈ support (skeygen E), ∀ hks : Fin m → K,
      ∀ z ∈ support ((simulateQ (hgameImpl E ks hks) (hhonestClient E hks d sched)).run
          HState.init),
        z.2.now ≤ tver ∧ HChainOK E pol hpol (pubs ks) hks tver z.1.1 z.1.2.1 z.1.2.2 := by
  intro ks hks' hks z hz
  obtain ⟨hne, hok⟩ := hsched
  simp only [hhonestClient, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  have hlen : 0 < sched.length := List.length_pos_of_ne_nil hne
  obtain ⟨-, hdrop, hsig, hnow⟩ := hhonestLoop_spec E ks hks d sched [] HState.init
    (fun k hk => ⟨(hok k hk).1, lt_of_le_of_lt (hok k hk).2.1
      (lt_of_lt_of_le (hok k hk).2.2.1 (hpolb _))⟩)
    (fun k hk => by simpa [hschedNext, List.getElem?_eq_getElem hk] using (hok k (by omega)).2.1)
    (fun _ => Nat.zero_le _) y hy
  simp only [List.length_nil, List.drop_zero] at hdrop
  set Z := y.1 with hZ
  have hZlen : Z.length = sched.length := by rw [← hdrop, List.length_map]
  have hZk : ∀ (k : ℕ) (hk : k < Z.length),
      Z[k].svc = (sched[k]'(hZlen ▸ hk)).1 ∧ Z[k].alg = (sched[k]'(hZlen ▸ hk)).2.1 ∧
        Z[k].time = (sched[k]'(hZlen ▸ hk)).2.2 := by
    intro k hk
    have := congrArg (fun l => l[k]?) hdrop
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (hZlen ▸ hk), Option.map_some, Option.some.injEq] at this
    exact ⟨by rw [← this], by rw [← this], by rw [← this]⟩
  have hnext : ∀ k, hnextTime Z tver k = hschedNext sched tver k := by
    intro k
    simp only [hnextTime, hschedNext, ← hdrop, List.getElem?_map, Option.map_map]
    rfl
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · -- the clock ends at the last scheduled time, which is at most `tver`
    have hlast := (hok (sched.length - 1) (by omega)).2.1
    have hsn : hschedNext sched tver (sched.length - 1) = tver := by
      simp [hschedNext,
        List.getElem?_eq_none (show sched.length ≤ sched.length - 1 + 1 by omega)]
    rw [hsn] at hlast
    rw [hnow, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simpa using hlast
  · -- the first link has the claimed time
    have h0 : 0 < Z.length := hZlen ▸ hlen
    show Z.head?.map HToken.time = some ((sched.head?.map fun e => e.2.2).getD 0)
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0, Option.map_some, (hZk 0 h0).2.2,
      List.head?_eq_getElem?, List.getElem?_eq_getElem hlen]
    rfl
  · obtain ⟨hsvc, halg, htime⟩ := hZk k hk
    obtain ⟨h1, h2, h3, h4⟩ := hok k (hZlen ▸ hk)
    obtain ⟨hdig, hsg⟩ := hsig k hk (Nat.zero_le _)
    refine ⟨hdig, ?_, ?_, ?_, ?_, ?_⟩
    · have hc := (perfectlyComplete_iff_forall_mem_support _).1 (hcomp Z[k].svc)
        _ _ (mem_support_sampleAll _ ks hks' Z[k].svc) _ _ hsg
      simp only [(E.sch _).verify_eq, support_pure, Set.mem_singleton_iff, forall_eq] at hc
      exact hc
    · rw [hnext, hsvc]; exact h1.trans h2
    · rw [hnext, hsvc]; exact h3
    · rw [hnext, halg]; exact h4
    · rw [htime, halg]; exact lt_of_le_of_lt h2 h4

/-- **R3b completeness, probability form.** Under the hypotheses of `hhonest_chainOK`, the honest
client's run (with freshly generated signature and hash keys) ends no later than `tver` with an
accepted chain with probability `1`. -/
theorem hhonest_verifies (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ) (hpol : Fin m → ℕ)
    (hpolb : ∀ i, pol i ≤ E.brk i)
    (hcomp : ∀ i, (E.sch i).alg.PerfectlyComplete ProbCompRuntime.probComp) (d : D) (tver : ℕ)
    (sched : List (Fin n × Fin m × ℕ)) (hsched : HScheduleOK E pol hpol tver sched) :
    Pr{let x ← (skeygen E >>= fun ks => hkeygen E >>= fun hks => (fun z => (ks, hks, z)) <$>
        (simulateQ (hgameImpl E ks hks) (hhonestClient E hks d sched)).run HState.init)}[
      x.2.2.2.now ≤ tver ∧
        HChainOK E pol hpol (pubs x.1) x.2.1 tver x.2.2.1.1 x.2.2.1.2.1 x.2.2.1.2.2] = 1 := by
  refine (prEvent_eq_one_iff _ _).2 fun x hx => ?_
  simp only [mem_support_bind_iff, support_map, Set.mem_image] at hx
  obtain ⟨ks, hks', hks, -, z, hz, rfl⟩ := hx
  exact hhonest_chainOK E pol hpol hpolb hcomp d tver sched hsched ks hks' hks z hz

/-! ### A late signature policy is fatal -/

/-- **The backdating adversary** against service `i`, under hash `h`, for the datum `d`. It moves
the clock to `brk i`, breaks service `i`, signs `(start i, h, H_h(d, []))` itself with the stolen
key and outputs the one-link chain claiming that `d` existed at `start i`. It never asks for a
stamp. -/
def hbackdate (E : HEnv n m D PK SK S K Dg) (i : Fin n) (h : Fin m) (d : D) : HAdversary E where
  main pks hks := do
    hclockQ (E.brk i)
    let r ← hbreakQ i
    match r with
    | some sk => do
        let σ ← (liftM ((E.sch i).alg.sign (pks i) sk (E.start i, h, E.H hks h (d, []))) :
          OracleComp (hadvSpec n m D Dg SK S) S)
        return (d, E.start i, [⟨i, E.start i, h, E.H hks h (d, []), σ⟩])
    | none => return (d, E.start i, [])

/-- **Paper 2, result 3, part R3b, sharpness of the signature policy.** If the signature policy
for some service `i` is later than its break time (`brk i < pol i`), with `start i ≤ brk i`, `i`'s
scheme is perfectly complete, and some hash `h` is still trusted at `brk i` (`brk i < hpol h`),
then the backdating adversary wins the hashed game at verification time `brk i` with probability
`1`, for any datum `d`, although nothing was ever stamped. -/
theorem hadvantage_backdate_eq_one [DecidableEq D] [DecidableEq Dg] [DecidableEq S]
    (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ) (hpol : Fin m → ℕ) (i : Fin n) (h : Fin m)
    (d : D) (hlate : E.brk i < pol i) (hstart : E.start i ≤ E.brk i) (hh : E.brk i < hpol h)
    (hcomp : (E.sch i).alg.PerfectlyComplete ProbCompRuntime.probComp) :
    hadvantage E pol hpol (hbackdate E i h d) (E.brk i) = 1 := by
  rw [perfectlyComplete_iff_forall_mem_support] at hcomp
  rw [hadvantage, ← prEvent_eq_evalDist_singleton, prEvent_eq_one_iff]
  intro b hb
  simp only [hexperiment, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨ks, hks', hks, -, z, hz, rfl⟩ := hb
  have hki := mem_support_sampleAll _ ks hks' i
  simp only [hbackdate, simulateQ_bind, StateT.run_bind, run_hclockQ, pure_bind, run_hbreakQ,
    HState.init, Nat.zero_max, le_refl, ite_true] at hz
  simp only [run_hliftM_prob, simulateQ_pure, StateT.run_pure, bind_map_left,
    support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff, exists_prop] at hz
  obtain ⟨σ, hσ, rfl⟩ := hz
  have hvf : (E.sch i).vf (ks i).1 (E.start i, h, E.H hks h (d, [])) σ = true := by
    have := hcomp _ _ hki _ _ hσ
    simp only [(E.sch i).verify_eq, support_pure, Set.mem_singleton_iff, forall_eq] at this
    exact this
  simp only [decide_eq_true_eq]
  refine ⟨le_refl _, ⟨by simp, fun j hj => ?_⟩, by simp⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hj
  subst hj
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [pubs] using hvf
  · simpa [hnextTime] using hstart
  · simpa [hnextTime] using hlate
  · simpa [hnextTime] using hh
  · simpa using lt_of_le_of_lt hstart hh

/-! ### A late hash policy is fatal -/

/-- **The collision adversary** against hash `h`, through service `i`, for the datum `d`, given a
second-preimage function `f` (a datum `f k` with `H_h^k(f k, []) = H_h^k(d, [])`). It asks
service `i` to stamp `(f k, [])` under `h` at time `start i`, moves the clock to `hbrk h`, and
then claims that `d` existed at the stamp's time, reusing the token. -/
def hcollide (E : HEnv n m D PK SK S K Dg) (i : Fin n) (h : Fin m) (d : D) (f : K → D) :
    HAdversary E where
  main _ hks := do
    hclockQ (E.start i)
    let r ← hstampQ i h (f (hks h), [])
    hclockQ (E.hbrk h)
    match r with
    | some (t, σ) => return (d, t, [⟨i, t, h, E.H hks h (f (hks h), []), σ⟩])
    | none => return (d, E.start i, [])

/-- **Paper 2, result 3, part R3b, sharpness of the hash policy.** If the hash policy for some
hash `h` is later than its break time (`hbrk h < hpol h`), some service `i` can stamp at its start
time (`start i < brk i`) no later than `hbrk h` (`start i ≤ hbrk h`), its signature is still
trusted at `hbrk h` (`hbrk h < pol i`), its scheme is perfectly complete, and every key `k` of `h`
gives a second preimage `(f k, []) ≠ (d, [])` of `(d, [])`, then the collision adversary wins at
verification time `hbrk h` with probability `1`: it obtains an accepted chain claiming that `d`
existed at `start i`, although only `f k` was ever stamped. -/
theorem hadvantage_collide_eq_one [DecidableEq D] [DecidableEq Dg] [DecidableEq S]
    (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ) (hpol : Fin m → ℕ) (i : Fin n) (h : Fin m)
    (d : D) (f : K → D) (hlate : E.hbrk h < hpol h) (hstart : E.start i ≤ E.hbrk h)
    (hwin : E.start i < E.brk i) (hsig : E.hbrk h < pol i)
    (hcomp : (E.sch i).alg.PerfectlyComplete ProbCompRuntime.probComp)
    (hf : ∀ k ∈ support (E.hash h).keygen,
      f k ≠ d ∧ (E.hash h).hash k (f k, []) = (E.hash h).hash k (d, [])) :
    hadvantage E pol hpol (hcollide E i h d f) (E.hbrk h) = 1 := by
  rw [perfectlyComplete_iff_forall_mem_support] at hcomp
  rw [hadvantage, ← prEvent_eq_evalDist_singleton, prEvent_eq_one_iff]
  intro b hb
  simp only [hexperiment, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨ks, hks', hks, hhks, z, hz, rfl⟩ := hb
  have hki := mem_support_sampleAll _ ks hks' i
  obtain ⟨hne, hcol⟩ := hf _ (mem_support_sampleAll _ hks hhks h)
  simp only [hcollide, simulateQ_bind, StateT.run_bind, run_hclockQ, pure_bind, run_hstampQ,
    HState.init, Nat.zero_max, le_refl, hwin, and_self, ite_true, bind_map_left,
    max_eq_right hstart, List.nil_append, mem_support_bind_iff] at hz
  obtain ⟨σ, hσ, hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  have hvf : (E.sch i).vf (ks i).1 (E.start i, h, E.H hks h (f (hks h), [])) σ = true := by
    have := hcomp _ _ hki _ _ hσ
    simp only [(E.sch i).verify_eq, support_pure, Set.mem_singleton_iff, forall_eq] at this
    exact this
  simp only [decide_eq_true_eq]
  refine ⟨le_refl _, ⟨by simp, fun j hj => ?_⟩, ?_⟩
  · simp only [List.length_singleton, Nat.lt_one_iff] at hj
    subst hj
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [HEnv.H] using hcol
    · simpa [pubs] using hvf
    · simpa [hnextTime] using hstart
    · simpa [hnextTime] using hsig
    · simpa [hnextTime] using hlate
    · simpa using lt_of_le_of_lt hstart hlate
  · simpa using hne

/-! ### The hash-policy hypothesis cannot be dropped -/

namespace HToy

/-- A toy scheme: trivial keys, `sign` returns `true`, and a signature verifies iff it is `true`.
It is perfectly complete, and the reductions' default signature `false` never verifies. -/
def sig : DetSig (HMsg 1 Unit) Unit Unit Bool where
  alg := { keygen := pure ((), ()), sign := fun _ _ _ => pure true, verify := fun _ _ σ => pure σ }
  vf _ _ σ := σ
  verify_eq _ _ _ := rfl

/-- One service with window `[0, 10)`; one constant hash with break time `5`; data `Bool`. -/
def env : HEnv 1 1 Bool Unit Unit Bool Unit Unit where
  sch _ := sig
  start _ := 0
  brk _ := 10
  hash _ := { keygen := pure (), hash := fun _ _ => () }
  hbrk _ := 5

lemma sig_complete : sig.alg.PerfectlyComplete ProbCompRuntime.probComp :=
  (perfectlyComplete_iff_forall_mem_support _).2 fun _ _ _ _ σ hσ v hv => by
    simp only [sig, support_pure, Set.mem_singleton_iff] at hσ hv
    rw [hv, hσ]

/-- The oracles of the toy game. -/
abbrev Spec := hadvSpec 1 1 Bool Unit Unit Bool

/-- The continuation after the stamp: move to time `5`, then output the backdated claim. -/
def cont (r : Option (ℕ × Bool)) : OracleComp Spec (Bool × ℕ × List (HToken 1 1 Unit Bool)) :=
  (hclockQ 5 : OracleComp Spec Unit) >>= fun _ =>
    match r with
    | some (t, σ) => pure (true, t, [⟨0, t, 0, (), σ⟩])
    | none => pure (true, 0, [])

/-- The adversary: it stamps `(false, [])` at time `0`, moves the clock to the hash break time
`5`, then claims that `true` existed at time `0`, reusing the token (the digests agree). -/
def late : HAdversary env where
  main _ _ := (hstampQ 0 0 (false, []) : OracleComp Spec (Option (ℕ × Bool))) >>= cont

lemma skeygen_env : skeygen env = pure (fun _ => ((), ())) := by
  simp only [skeygen, sampleAll, env, sig, pure_bind]

lemma hkeygen_env : hkeygen env = pure (fun _ => ()) := by
  simp only [hkeygen, sampleAll, env, pure_bind]

lemma cutWhen_late_5 (pks : Fin 1 → Unit) (hks : Fin 1 → Unit) :
    cutWhen (hstopAt 5) (late.main pks hks) =
      liftM (Spec.query (.inr (.inl (.inr (0, 0, (false, [])))))) >>= fun _ => pure none := by
  simp only [late, hstampQ]
  rw [cutWhen_query_bind]
  simp only [hstopAt, Bool.false_eq_true, ite_false, cont, hclockQ]
  congr 1

lemma cutWhen_late_10 (pks : Fin 1 → Unit) (hks : Fin 1 → Unit) :
    cutWhen (hstopAt 10) (late.main pks hks) =
      liftM (Spec.query (.inr (.inl (.inr (0, 0, (false, [])))))) >>= fun r =>
        liftM (Spec.query (.inr (.inl (.inl 5)))) >>= fun _ =>
          match r with
          | some (t, σ) => pure (some (true, t, [⟨0, t, 0, (), σ⟩]))
          | none => pure (some (true, 0, [])) := by
  simp only [late, hstampQ]
  rw [cutWhen_query_bind]
  simp only [hstopAt, Bool.false_eq_true, ite_false, cont, hclockQ]
  congr 1
  funext r
  rw [cutWhen_query_bind]
  simp only [hstopAt, show ¬ (10 ≤ 5) by decide, decide_false, Bool.false_eq_true, ite_false]
  congr 1
  funext u
  rcases r with _ | ⟨t, σ⟩ <;> rfl

lemma run_late (ks : Fin 1 → Unit × Unit) (hks : Fin 1 → Unit) :
    (simulateQ (hgameImpl env ks hks) (late.main (pubs ks) hks)).run HState.init =
      pure ((true, 0, [⟨0, 0, 0, (), true⟩]), ⟨5, [(0, 0, 0, (false, []))]⟩) := by
  simp only [late, hstampQ, cont, hclockQ, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  rfl

/-- With a late hash policy (`hpol = 6 > 5 = hbrk`) and a conservative signature policy, the
adversary wins with probability `1`. -/
theorem late_wins : hadvantage env (fun _ => 10) (fun _ => 6) late 5 = 1 := by
  rw [hadvantage, ← prEvent_eq_evalDist_singleton, prEvent_eq_one_iff]
  intro b hb
  simp only [hexperiment, skeygen_env, hkeygen_env, pure_bind, run_late, support_pure,
    Set.mem_singleton_iff] at hb
  subst hb
  decide

/-- With the conservative hash policy `hpol = hbrk = 5`, the same adversary loses. -/
theorem late_conservative : hadvantage env (fun _ => 10) (fun _ => 5) late 5 = 0 := by
  rw [hadvantage, ← prEvent_eq_evalDist_singleton]
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun b hb => ?_
  simp only [hexperiment, skeygen_env, hkeygen_env, pure_bind, run_late, support_pure,
    Set.mem_singleton_iff] at hb
  subst hb
  decide

/-- `C_0`, cut at the hash break time `5`, never sees the claim: advantage `0`. -/
theorem late_cr_zero : keyedCRAdvantage (env.hash 0) (hcrReduction env 0 late) = 0 := by
  rw [keyedCRAdvantage, ← prEvent_eq_evalDist_singleton]
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun b hb => ?_
  simp only [keyedCRExperiment, hcrReduction, skeygen_env, hkeygen_env, pure_bind] at hb
  simp only [show env.hbrk 0 = 5 from rfl, cutWhen_late_5] at hb
  simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind,
    StateT.run_pure] at hb
  simp [hgameImpl, henvGen, sig, HState.init, env] at hb
  subst hb
  decide

lemma heufOut_late :
    heufOut env (fun _ => ()) 0 () ⟨5, [(0, 0, 0, (false, []))]⟩
      (some (true, 0, [⟨0, 0, 0, (), true⟩])) = default := by
  decide

/-- `B_0` finds no fresh signature (the only token is honest): advantage `0`. -/
theorem late_euf_zero :
    (env.sch 0).alg.unforgeableAdvantage ProbCompRuntime.probComp (hreduction env 0 late) = 0 := by
  rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.probComp_evalDist,
    ← prEvent_eq_evalDist_singleton]
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun b hb => ?_
  simp only [SignatureAlg.unforgeableExperiment, hrunWithSigningOracle_reduction, skeygen_env,
    hkeygen_env, pure_bind] at hb
  simp only [show env.brk 0 = 10 from rfl, cutWhen_late_10] at hb
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hb
  simp only [show (env.sch 0).alg.keygen = pure ((), ()) from rfl, pure_bind] at hb
  rw [hflat_stamp_self env 0 _ _ _ _ HState.init [] 0 (false, []) (by decide)] at hb
  simp only [show (env.sch 0).alg.sign = fun _ _ _ => (pure true : ProbComp Bool) from rfl,
    map_pure, pure_bind] at hb
  simp only [hflat_clock_eq, pure_bind, simulateQ_pure, StateT.run_pure, map_pure] at hb
  simp only [show (env.sch 0).alg.verify = fun _ _ σ => (pure σ : ProbComp Bool) from rfl,
    pure_bind, support_pure, Set.mem_singleton_iff] at hb
  simp only [HState.init, Nat.zero_max, List.nil_append] at hb
  rw [heufOut_late] at hb
  subst hb
  simp [show (default : HMsg 1 Unit × Bool).2 = false from rfl]

end HToy

/-- **Paper 2, result 3, part R3b, non-vacuity: the hypothesis `hpol ≤ hbrk` of `hadvantage_le`
cannot be dropped.** There are an environment (one service with a perfectly complete scheme, one
hash), a conservative signature policy, a hash policy that is late for every hash, an adversary
and a verification time for which the advantage is `1` while every reduction `B_i` and every
collision finder `C_h` has advantage `0`; so the conclusion of `hadvantage_le` fails. (`C_h` is
cut at the hash's break time, before the claim is shown.) -/
theorem exists_late_hash_policy_counterexample :
    ∃ (E : HEnv 1 1 Bool Unit Unit Bool Unit Unit) (pol : Fin 1 → ℕ) (hpol : Fin 1 → ℕ)
      (A : HAdversary E) (tver : ℕ),
      (∀ i, pol i ≤ E.brk i) ∧ (∀ h, E.hbrk h < hpol h) ∧
      (∀ i, (E.sch i).alg.PerfectlyComplete ProbCompRuntime.probComp) ∧
      hadvantage E pol hpol A tver = 1 ∧
      (∑ i ∈ Finset.univ.filter (fun i => E.start i ≤ tver),
        (E.sch i).alg.unforgeableAdvantage ProbCompRuntime.probComp (hreduction E i A)) +
        ∑ h, keyedCRAdvantage (E.hash h) (hcrReduction E h A) = 0 := by
  have h1 : ∀ i : Fin 1, (HToy.env.sch i).alg.unforgeableAdvantage ProbCompRuntime.probComp
      (hreduction HToy.env i HToy.late) = 0 := fun i => by fin_cases i; exact HToy.late_euf_zero
  have h2 : ∀ h : Fin 1, keyedCRAdvantage (HToy.env.hash h) (hcrReduction HToy.env h HToy.late) =
      0 := fun h => by fin_cases h; exact HToy.late_cr_zero
  refine ⟨HToy.env, fun _ => 10, fun _ => 6, HToy.late, 5, fun _ => le_rfl,
    fun _ => show 5 < 6 by decide, fun _ => HToy.sig_complete, HToy.late_wins, ?_⟩
  simp [h1, h2]

end Hashed

end Renewal

end LeanRecords
