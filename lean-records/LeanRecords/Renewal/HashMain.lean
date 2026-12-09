/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import LeanRecords.Renewal.HashModel

/-!
# Renewal-chain soundness with hash renewal (paper 2, result 3, part R3b)

Under conservative policies for signatures (`pol ≤ brk`) and hashes (`hpol ≤ hbrk`), the advantage
in the hashed renewal game is at most the sum of the EUF-CMA advantages of the signature reductions
`B_i` over the services that started by `tver`, plus the sum over all hash functions `h` of the
keyed collision-resistance advantages of the collision finders `C_h`.

* `B_i = hreduction E i A` is built as in R3a: it embeds its challenge key as service `i`'s key,
  samples every other signature key and all hash keys, and runs the adversary only until its first
  clock query to `brk i` or later.
* `C_h = hcrReduction E h A` embeds its challenge hash key as hash `h`'s key, samples every other
  key itself, runs the adversary against the honest environment **only until its first clock query
  to `hbrk h` or later**, and outputs the first collision of `h` between a payload stamped under `h`
  before `hbrk h` and a different visible prefix. It never runs anything the adversary does from
  `hbrk h` on.

## Main statements

* `LeanRecords.Renewal.Hashed.hreduction_eq_of_cut_eq`, `hcrReduction_eq_of_cut_eq`: both
  reductions depend on the adversary only through its cut at the relevant break time (N1).
* `LeanRecords.Renewal.Hashed.hreduction_isQueryBoundP`: `B_i` makes at most as many signing
  queries as the cut adversary makes stamp queries to service `i` (N2).
* `LeanRecords.Renewal.Hashed.hlogBefore_run`: every logged stamp is no later than the clock.
* `LeanRecords.Renewal.Hashed.hflat_run_proj`, `hflat_run_sigLogged`: the simulation for `B_i`.
* `LeanRecords.Renewal.Hashed.hprEvent_full_le_cut_euf`, `hprEvent_full_le_cut_cr`: cutting at the
  break times.
* `LeanRecords.Renewal.Hashed.hprEvent_cut_le_unforgeableAdvantage`,
  `hprEvent_cut_le_keyedCRAdvantage`: the cut events are bounded by the reductions' advantages.
* `LeanRecords.Renewal.Hashed.hadvantage_le`: the R3b bound.

## Scope

* **Deviation D8: stamp requests carry the preimage** (see `Renewal/HashModel.lean`): the service
  hashes the submitted payload itself. Digest-only requests, as in RFC 3161 and in PST 2016's
  `Timestamp(i, H, h)`, are **not covered**: the theorem says nothing about an adversary that has
  a digest stamped and finds a matching preimage later.
* TS-LTIS / PST-style hash renewal (re-hash `(d, P)` under a fresh hash), **not** RFC 4998
  hash-tree renewal; no RFC 3161 or RFC 4998 coverage is claimed.
* The verifier checks, beyond PST's Verify, that each token's own time is before its hash policy
  (see `Renewal/HashModel.lean` for why the bound needs it with these reductions).
* Keyed collision resistance in the standard model; an unkeyed hash is the case `K = Unit`, read
  in Rogaway's human-ignorance sense, as in result 1.
* Classical adversaries; no running times or step bounds. The bound is in terms of the named
  reductions; reading their work as the adversary's pre-break work plus simulation is a meta-level
  remark, not a theorem.
* The theorem also needs `[NeZero m] [Inhabited D] [Inhabited Dg] [Inhabited S]` (at least one
  hash function; default outputs of the reductions).
* Completeness and policy sharpness (signature and hash policies) are in
  `Renewal/HashNonVacuity.lean`.
-/

open OracleSpec OracleComp ENNReal CollisionResistance

namespace LeanRecords

namespace Renewal

namespace Hashed

variable {n m : ℕ} {D PK SK S K Dg : Type}

/-! ### Handlers -/

/-- The signing-oracle interface of a hashed service. -/
abbrev hsigSpec (m : ℕ) (Dg S : Type) := HMsg m Dg →ₒ S

/-- The hashed game in which `break i` never returns a key. -/
def hgame'Impl (E : HEnv n m D PK SK S K Dg) (i : Fin n) (ks : Fin n → PK × SK) (hks : Fin m → K) :
    QueryImpl (hadvSpec n m D Dg SK S) (StateT (HState n m D Dg S) ProbComp) :=
  henvGen E hks (fun k => (liftM (unifSpec.query k) : ProbComp (Fin (k + 1))))
    (fun j msg => (E.sch j).alg.sign (ks j).1 (ks j).2 msg)
    (fun j => if j = i then none else some (ks j).2)

/-- The handler of `B_i`: service `i` signs through the signing oracle. -/
def hredImpl (E : HEnv n m D PK SK S K Dg) (i : Fin n) (ks : Fin n → PK × SK) (hks : Fin m → K) :
    QueryImpl (hadvSpec n m D Dg SK S)
      (StateT (HState n m D Dg S) (OracleComp (unifSpec + hsigSpec m Dg S))) :=
  henvGen E hks (fun k => liftM (liftM (unifSpec.query k) : ProbComp (Fin (k + 1))))
    (fun j msg => if j = i then liftM ((unifSpec + hsigSpec m Dg S).query (.inr msg))
      else liftM ((E.sch j).alg.sign (ks j).1 (ks j).2 msg))
    (fun j => if j = i then none else some (ks j).2)

/-- `B_i`'s handler with its signing queries answered by the logged signing oracle. -/
def hflatImpl (E : HEnv n m D PK SK S K Dg) (i : Fin n) (ks : Fin n → PK × SK) (hks : Fin m → K)
    (pk : PK) (sk : SK) :
    QueryImpl (hadvSpec n m D Dg SK S)
      (StateT (HState n m D Dg S × QueryLog (hsigSpec m Dg S)) ProbComp) :=
  (QueryImpl.mapStateTBase (unifSpec.passthrough + (E.sch i).alg.signingOracle pk sk)
    (hredImpl E i ks hks)).flattenStateTWriterT

lemma hflatImpl_run (E : HEnv n m D PK SK S K Dg) (i : Fin n) (ks : Fin n → PK × SK)
    (hks : Fin m → K) (pk : PK) (sk : SK) (t : (hadvSpec n m D Dg SK S).Domain)
    (s : HState n m D Dg S) (w : QueryLog (hsigSpec m Dg S)) :
    (hflatImpl E i ks hks pk sk t).run (s, w) =
      (fun z => (z.1.1, (z.1.2, w ++ z.2))) <$>
        (simulateQ (unifSpec.passthrough + (E.sch i).alg.signingOracle pk sk)
          ((hredImpl E i ks hks t).run s)).run := rfl

/-! ### The simulation of one query (F1) -/

section F1

variable (E : HEnv n m D PK SK S K Dg) (i : Fin n) (ks : Fin n → PK × SK) (hks : Fin m → K)
  (pk : PK) (sk : SK) (s : HState n m D Dg S) (w : QueryLog (hsigSpec m Dg S))

lemma hflat_proj_coin (k : ℕ) :
    Prod.map id Prod.fst <$> (hflatImpl E i ks hks pk sk (.inl k)).run (s, w) =
      (hgame'Impl E i (Function.update ks i (pk, sk)) hks (.inl k)).run s := by
  rw [hflatImpl_run]
  simp only [hredImpl, hgame'Impl, henvGen_coin, simulateQ_map, WriterT.run_map',
    QueryImpl.run_simulateQ_passthrough_add_liftM, Functor.map_map]
  rfl

lemma hflat_proj_clock (t : ℕ) :
    Prod.map id Prod.fst <$> (hflatImpl E i ks hks pk sk (.inr (.inl (.inl t)))).run (s, w) =
      (hgame'Impl E i (Function.update ks i (pk, sk)) hks (.inr (.inl (.inl t)))).run s := by
  rw [hflatImpl_run]
  simp only [hredImpl, hgame'Impl, henvGen_clock, simulateQ_pure, WriterT.run_pure', map_pure]
  rfl

lemma hflat_proj_stamp (j : Fin n) (h : Fin m) (x : HPayload n m D Dg S) :
    Prod.map id Prod.fst <$>
        (hflatImpl E i ks hks pk sk (.inr (.inl (.inr (j, h, x))))).run (s, w) =
      (hgame'Impl E i (Function.update ks i (pk, sk)) hks
        (.inr (.inl (.inr (j, h, x))))).run s := by
  rw [hflatImpl_run]
  by_cases hw : E.start j ≤ s.now ∧ s.now < E.brk j
  · by_cases hj : j = i
    · subst hj
      simp only [hredImpl, hgame'Impl, henvGen_stamp, hw, and_self, ite_true, simulateQ_map,
        WriterT.run_map', simulateQ_spec_query, Functor.map_map, SignatureAlg.signingOracle,
        Function.update_self]
      simp
    · simp only [hredImpl, hgame'Impl, henvGen_stamp, hw, hj, and_self, ite_true, ite_false,
        simulateQ_map, WriterT.run_map', QueryImpl.run_simulateQ_passthrough_add_liftM,
        Functor.map_map, Function.update_of_ne hj]
      rfl
  · simp only [hredImpl, hgame'Impl, henvGen_stamp, hw, ite_false, simulateQ_pure,
      WriterT.run_pure', map_pure]
    rfl

lemma hflat_proj_break (j : Fin n) :
    Prod.map id Prod.fst <$> (hflatImpl E i ks hks pk sk (.inr (.inr j))).run (s, w) =
      (hgame'Impl E i (Function.update ks i (pk, sk)) hks (.inr (.inr j))).run s := by
  rw [hflatImpl_run]
  by_cases hj : j = i
  · subst hj
    simp only [hredImpl, hgame'Impl, henvGen_break, ite_true, simulateQ_pure, WriterT.run_pure',
      map_pure]
    rfl
  · simp only [hredImpl, hgame'Impl, henvGen_break, hj, ite_false, simulateQ_pure,
      WriterT.run_pure', map_pure, Function.update_of_ne hj]
    rfl

end F1

lemma hflat_proj (E : HEnv n m D PK SK S K Dg) (i : Fin n) (ks : Fin n → PK × SK)
    (hks : Fin m → K) (pk : PK) (sk : SK) (t : (hadvSpec n m D Dg SK S).Domain)
    (p : HState n m D Dg S × QueryLog (hsigSpec m Dg S)) :
    Prod.map id Prod.fst <$> (hflatImpl E i ks hks pk sk t).run p =
      (hgame'Impl E i (Function.update ks i (pk, sk)) hks t).run p.1 := by
  obtain ⟨s, w⟩ := p
  rcases t with k | (t | ⟨j, h, x⟩) | j
  · exact hflat_proj_coin E i ks hks pk sk s w k
  · exact hflat_proj_clock E i ks hks pk sk s w t
  · exact hflat_proj_stamp E i ks hks pk sk s w j h x
  · exact hflat_proj_break E i ks hks pk sk s w j

/-- **F1 (hashed).** -/
theorem hflat_run_proj (E : HEnv n m D PK SK S K Dg) (i : Fin n) (ks : Fin n → PK × SK)
    (hks : Fin m → K) (pk : PK) (sk : SK) {α : Type} (oa : OracleComp (hadvSpec n m D Dg SK S) α)
    (s : HState n m D Dg S) (w : QueryLog (hsigSpec m Dg S)) :
    Prod.map id Prod.fst <$> (simulateQ (hflatImpl E i ks hks pk sk) oa).run (s, w) =
      (simulateQ (hgame'Impl E i (Function.update ks i (pk, sk)) hks) oa).run s :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (fun t p => hflat_proj E i ks hks pk sk t p) oa (s, w)

/-! ### The signing log is signed in the game log (F2) -/

/-- Every message in the signing log was signed by service `i` in the game log. -/
def HSigLogged [DecidableEq Dg] (E : HEnv n m D PK SK S K Dg) (hks : Fin m → K) (i : Fin n)
    (p : HState n m D Dg S × QueryLog (hsigSpec m Dg S)) : Prop :=
  ∀ e ∈ p.2, signedBy E hks i p.1 e.1 = true

lemma signedBy_append [DecidableEq Dg] (E : HEnv n m D PK SK S K Dg) (hks : Fin m → K)
    (i : Fin n) (s : HState n m D Dg S) (L : List (Fin n × ℕ × Fin m × HPayload n m D Dg S))
    (msg : HMsg m Dg) (h : signedBy E hks i s msg = true) :
    signedBy E hks i { s with log := s.log ++ L } msg = true := by
  simp only [signedBy, List.any_append, Bool.or_eq_true] at h ⊢
  exact Or.inl h

section F2

variable (E : HEnv n m D PK SK S K Dg) (i : Fin n) (ks : Fin n → PK × SK) (hks : Fin m → K)
  (pk : PK) (sk : SK) (s : HState n m D Dg S) (w : QueryLog (hsigSpec m Dg S))

lemma hflat_stamp_self (h : Fin m) (x : HPayload n m D Dg S)
    (hw : E.start i ≤ s.now ∧ s.now < E.brk i) :
    (hflatImpl E i ks hks pk sk (.inr (.inl (.inr (i, h, x))))).run (s, w) =
      (fun σ => (some (s.now, σ), ({ s with log := s.log ++ [(i, s.now, h, x)] },
        w ++ [⟨(s.now, h, E.H hks h x), σ⟩]))) <$>
          (E.sch i).alg.sign pk sk (s.now, h, E.H hks h x) := by
  rw [hflatImpl_run]
  simp only [hredImpl, henvGen_stamp, hw, and_self, ite_true, simulateQ_map,
    WriterT.run_map', simulateQ_spec_query, Functor.map_map, SignatureAlg.signingOracle]
  simp

lemma hflat_coin_eq (k : ℕ) :
    (hflatImpl E i ks hks pk sk (.inl k)).run (s, w) =
      (fun u => (u, (s, w))) <$> (liftM (unifSpec.query k) : ProbComp (Fin (k + 1))) := by
  rw [hflatImpl_run]
  simp only [hredImpl, henvGen_coin, simulateQ_map, WriterT.run_map',
    QueryImpl.run_simulateQ_passthrough_add_liftM, Functor.map_map]
  simp

lemma hflat_clock_eq (t : ℕ) :
    (hflatImpl E i ks hks pk sk (.inr (.inl (.inl t)))).run (s, w) =
      pure ((), ({ s with now := max s.now t }, w)) := by
  rw [hflatImpl_run]
  simp only [hredImpl, henvGen_clock, simulateQ_pure, WriterT.run_pure', map_pure]
  simp

lemma hflat_stamp_other (j : Fin n) (h : Fin m) (x : HPayload n m D Dg S) (hj : j ≠ i)
    (hw : E.start j ≤ s.now ∧ s.now < E.brk j) :
    (hflatImpl E i ks hks pk sk (.inr (.inl (.inr (j, h, x))))).run (s, w) =
      (fun σ => (some (s.now, σ), ({ s with log := s.log ++ [(j, s.now, h, x)] }, w))) <$>
        (E.sch j).alg.sign (ks j).1 (ks j).2 (s.now, h, E.H hks h x) := by
  rw [hflatImpl_run]
  simp only [hredImpl, henvGen_stamp, hw, hj, and_self, ite_true, ite_false,
    simulateQ_map, WriterT.run_map', QueryImpl.run_simulateQ_passthrough_add_liftM,
    Functor.map_map]
  simp

lemma hflat_stamp_out (j : Fin n) (h : Fin m) (x : HPayload n m D Dg S)
    (hw : ¬ (E.start j ≤ s.now ∧ s.now < E.brk j)) :
    (hflatImpl E i ks hks pk sk (.inr (.inl (.inr (j, h, x))))).run (s, w) =
      pure (none, (s, w)) := by
  rw [hflatImpl_run]
  simp only [hredImpl, henvGen_stamp, hw, ite_false, simulateQ_pure, WriterT.run_pure', map_pure]
  simp

lemma hflat_break_eq (j : Fin n) :
    (hflatImpl E i ks hks pk sk (.inr (.inr j))).run (s, w) =
      pure (if E.brk j ≤ s.now then (if j = i then none else some (ks j).2) else none, (s, w)) := by
  rw [hflatImpl_run]
  simp only [hredImpl, henvGen_break, simulateQ_pure, WriterT.run_pure', map_pure]
  simp

lemma hflat_sigLogged [DecidableEq Dg] (t : (hadvSpec n m D Dg SK S).Domain)
    (p : HState n m D Dg S × QueryLog (hsigSpec m Dg S)) (hp : HSigLogged E hks i p)
    (y) (hy : y ∈ support ((hflatImpl E i ks hks pk sk t).run p)) : HSigLogged E hks i y.2 := by
  obtain ⟨s, w⟩ := p
  rcases t with k | (t | ⟨j, h, x⟩) | j
  · rw [hflat_coin_eq] at hy
    simp only [support_map, Set.mem_image] at hy
    obtain ⟨u, -, rfl⟩ := hy
    exact hp
  · rw [hflat_clock_eq] at hy
    simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact hp
  · by_cases hw : E.start j ≤ s.now ∧ s.now < E.brk j
    · by_cases hj : j = i
      · subst hj
        rw [hflat_stamp_self E j ks hks pk sk s w h x hw] at hy
        simp only [support_map, Set.mem_image] at hy
        obtain ⟨σ, -, rfl⟩ := hy
        intro e he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact signedBy_append E hks j s _ _ (hp e he)
        · simp [signedBy]
      · rw [hflat_stamp_other E i ks hks pk sk s w j h x hj hw] at hy
        simp only [support_map, Set.mem_image] at hy
        obtain ⟨σ, -, rfl⟩ := hy
        intro e he
        exact signedBy_append E hks i s _ _ (hp e he)
    · rw [hflat_stamp_out E i ks hks pk sk s w j h x hw] at hy
      simp only [support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact hp
  · rw [hflat_break_eq] at hy
    simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact hp

end F2

/-- **F2 (hashed).** -/
theorem hflat_run_sigLogged [DecidableEq Dg] (E : HEnv n m D PK SK S K Dg) (i : Fin n)
    (ks : Fin n → PK × SK) (hks : Fin m → K) (pk : PK) (sk : SK) {α : Type}
    (oa : OracleComp (hadvSpec n m D Dg SK S) α) (z)
    (hz : z ∈ support ((simulateQ (hflatImpl E i ks hks pk sk) oa).run (HState.init, []))) :
    HSigLogged E hks i z.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query (hflatImpl E i ks hks pk sk)
    (HSigLogged E hks i) (fun t p hp y hy => hflat_sigLogged E i ks hks pk sk t p hp y hy) oa _
    (fun e he => by simp at he) z hz

/-! ### The reductions -/

/-- The clock queries to `b` or later. -/
def hstopAt (b : ℕ) : HAdvDom n m D Dg S → Bool
  | .inr (.inl (.inl t)) => decide (b ≤ t)
  | _ => false

/-- `B_i`'s output: the first fresh service-`i` forgery visible before `brk i`, or a default. -/
def heufOut [DecidableEq Dg] [Inhabited Dg] [Inhabited S] [NeZero m]
    (E : HEnv n m D PK SK S K Dg) (hks : Fin m → K) (i : Fin n) (pk : PK)
    (st : HState n m D Dg S) (out? : Option (D × ℕ × List (HToken n m Dg S))) : HMsg m Dg × S :=
  match ((hvisPayloads (E.brk i) st out?).flatMap htokens).find?
      (isHFreshForgery E hks i pk st) with
  | some c => (c.2.1, c.2.2)
  | none => default

/-- **The signature reduction `B_i` (R3b).** -/
def hreduction [DecidableEq Dg] [Inhabited Dg] [Inhabited S] [NeZero m]
    (E : HEnv n m D PK SK S K Dg) (i : Fin n) (A : HAdversary E) :
    (E.sch i).alg.UnforgeableAdversary where
  main pk := do
    let kk ← (liftM (do let ks ← skeygen E; let hks ← hkeygen E; pure (ks, hks)) :
      OracleComp (unifSpec + hsigSpec m Dg S) ((Fin n → PK × SK) × (Fin m → K)))
    let z ← (simulateQ (hredImpl E i kk.1 kk.2)
      (cutWhen (hstopAt (E.brk i)) (A.main (Function.update (pubs kk.1) i pk) kk.2))).run
        HState.init
    return heufOut E kk.2 i pk z.2 z.1

/-- `B_i` depends on the adversary only through its cut at `brk i`. -/
theorem hreduction_eq_of_cut_eq [DecidableEq Dg] [Inhabited Dg] [Inhabited S] [NeZero m]
    (E : HEnv n m D PK SK S K Dg) (i : Fin n) (A A' : HAdversary E)
    (h : ∀ pks hks, cutWhen (hstopAt (E.brk i)) (A.main pks hks) =
      cutWhen (hstopAt (E.brk i)) (A'.main pks hks)) :
    hreduction E i A = hreduction E i A' := by
  simp only [hreduction, h]

/-! ### Query budget of `B_i` (N2) -/

/-- The stamp queries to service `i` (under any hash). -/
def isHStampOf (i : Fin n) : HAdvDom n m D Dg S → Bool
  | .inr (.inl (.inr (j, _, _))) => decide (j = i)
  | _ => false

section N2

variable (E : HEnv n m D PK SK S K Dg) (i : Fin n) (ks : Fin n → PK × SK) (hks : Fin m → K)
  (s : HState n m D Dg S)

lemma hredImpl_bound_coin (k : ℕ) :
    IsQueryBoundP ((hredImpl E i ks hks (.inl k)).run s) (fun t => t.isRight)
      (if isHStampOf i (.inl k : (hadvSpec n m D Dg SK S).Domain) = true then 1 else 0) := by
  simp only [hredImpl, henvGen_coin, isHStampOf, Bool.false_eq_true, ite_false]
  exact (isQueryBoundP_map_iff _ _ _).2 (isQueryBoundP_liftM_isRight _)

lemma hredImpl_bound_clock (t : ℕ) :
    IsQueryBoundP ((hredImpl E i ks hks (.inr (.inl (.inl t)))).run s) (fun t => t.isRight)
      (if isHStampOf i (.inr (.inl (.inl t)) : (hadvSpec n m D Dg SK S).Domain) = true then 1
        else 0) := by
  simp only [hredImpl, henvGen_clock]
  trivial

lemma hredImpl_bound_stamp (j : Fin n) (h : Fin m) (x : HPayload n m D Dg S) :
    IsQueryBoundP ((hredImpl E i ks hks (.inr (.inl (.inr (j, h, x))))).run s) (fun t => t.isRight)
      (if isHStampOf i (.inr (.inl (.inr (j, h, x))) : (hadvSpec n m D Dg SK S).Domain) = true
        then 1 else 0) := by
  simp only [hredImpl, henvGen_stamp, isHStampOf, decide_eq_true_eq]
  split_ifs with hw hj
  · subst hj
    refine (isQueryBoundP_map_iff _ _ _).2 ?_
    exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  · refine (isQueryBoundP_map_iff _ _ _).2 ?_
    exact isQueryBoundP_liftM_isRight _
  · trivial
  · trivial

lemma hredImpl_bound_break (j : Fin n) :
    IsQueryBoundP ((hredImpl E i ks hks (.inr (.inr j))).run s) (fun t => t.isRight)
      (if isHStampOf i (.inr (.inr j) : (hadvSpec n m D Dg SK S).Domain) = true then 1 else 0) := by
  simp only [hredImpl, henvGen_break]
  trivial

/-- Each step of `B_i`'s handler makes at most one signing query, and none unless it answers a
stamp query to service `i`. -/
lemma hredImpl_bound (t : (hadvSpec n m D Dg SK S).Domain) :
    IsQueryBoundP ((hredImpl E i ks hks t).run s) (fun t => t.isRight)
      (if isHStampOf i t = true then 1 else 0) := by
  rcases t with k | (t | ⟨j, h, x⟩) | j
  · exact hredImpl_bound_coin E i ks hks s k
  · exact hredImpl_bound_clock E i ks hks s t
  · exact hredImpl_bound_stamp E i ks hks s j h x
  · exact hredImpl_bound_break E i ks hks s j

end N2

/-- **Query budget (N2, hashed).** If the adversary, cut at `brk i`, makes at most `q` stamp
queries to service `i` (for every vector of public keys and hash keys), then `B_i` makes at most
`q` signing queries. -/
theorem hreduction_isQueryBoundP [DecidableEq Dg] [Inhabited Dg] [Inhabited S] [NeZero m]
    (E : HEnv n m D PK SK S K Dg) (i : Fin n) (A : HAdversary E) (q : ℕ)
    (h : ∀ pks hks, IsQueryBoundP (cutWhen (hstopAt (E.brk i)) (A.main pks hks))
      (fun t => isHStampOf i t = true) q) (pk : PK) :
    IsQueryBoundP ((hreduction E i A).main pk) (fun t => t.isRight) q := by
  have h0 := isQueryBoundP_liftM_isRight (hs := hsigSpec m Dg S)
    (do let ks ← skeygen E; let hks ← hkeygen E; pure (ks, hks))
  have hrun : ∀ kk : (Fin n → PK × SK) × (Fin m → K),
      IsQueryBoundP ((simulateQ (hredImpl E i kk.1 kk.2)
        (cutWhen (hstopAt (E.brk i)) (A.main (Function.update (pubs kk.1) i pk) kk.2))).run
          HState.init >>= fun z => pure (heufOut E kk.2 i pk z.2 z.1)) (fun t => t.isRight) q :=
    fun kk => isQueryBoundP_bind (m := 0) (IsQueryBoundP.simulateQ_run_StateT_of_step (h _ _)
      (fun t s => hredImpl_bound E i kk.1 kk.2 s t) _) (fun z _ => trivial)
  exact (isQueryBoundP_bind h0 fun kk _ => hrun kk).mono (by simp)

/-- All collision candidates for hash `h` visible before `c`. -/
def hcrCandidates (h : Fin m) (c : ℕ) (st : HState n m D Dg S)
    (out? : Option (D × ℕ × List (HToken n m Dg S))) :
    List (HPayload n m D Dg S × HPayload n m D Dg S) :=
  (st.log.filter fun e => decide (e.2.2.1 = h ∧ e.2.1 < c)).flatMap fun e =>
    ((hvisPayloads c st out?).flatMap hprefixes).map fun y => (e.2.2.2, y)

/-- `C_h`'s output: the first visible collision of `h`, or a default pair. -/
def hcrOut [DecidableEq D] [DecidableEq Dg] [DecidableEq S] [Inhabited D]
    (E : HEnv n m D PK SK S K Dg) (hks : Fin m → K) (h : Fin m) (c : ℕ) (st : HState n m D Dg S)
    (out? : Option (D × ℕ × List (HToken n m Dg S))) :
    HPayload n m D Dg S × HPayload n m D Dg S :=
  match (hcrCandidates h c st out?).find?
      (fun p => decide (p.1 ≠ p.2 ∧ E.H hks h p.1 = E.H hks h p.2)) with
  | some p => p
  | none => default

/-- **The collision finder `C_h` (R3b).** Given the key `k` of hash `h`, it samples all other
keys, runs the adversary against the honest environment (with `k` as `h`'s key) only until its
first clock query to `hbrk h` or later, and outputs the first visible collision of `h`. -/
def hcrReduction [DecidableEq D] [DecidableEq Dg] [DecidableEq S] [Inhabited D]
    (E : HEnv n m D PK SK S K Dg) (h : Fin m) (A : HAdversary E) :
    KeyedCRAdversary K (HPayload n m D Dg S) := fun k => do
  let ks ← skeygen E
  let hks ← hkeygen E
  let z ← (simulateQ (hgameImpl E ks (Function.update hks h k))
    (cutWhen (hstopAt (E.hbrk h)) (A.main (pubs ks) (Function.update hks h k)))).run HState.init
  return hcrOut E (Function.update hks h k) h (E.hbrk h) z.2 z.1

/-- `C_h` depends on the adversary only through its cut at `hbrk h`. -/
theorem hcrReduction_eq_of_cut_eq [DecidableEq D] [DecidableEq Dg] [DecidableEq S] [Inhabited D]
    (E : HEnv n m D PK SK S K Dg) (h : Fin m) (A A' : HAdversary E)
    (hc : ∀ pks hks, cutWhen (hstopAt (E.hbrk h)) (A.main pks hks) =
      cutWhen (hstopAt (E.hbrk h)) (A'.main pks hks)) :
    hcrReduction E h A = hcrReduction E h A' := by
  funext k
  unfold hcrReduction
  simp only [hc]

/-! ### The reductions' experiments -/

lemma hrunWithSigningOracle_reduction [DecidableEq Dg] [Inhabited Dg] [Inhabited S] [NeZero m]
    (E : HEnv n m D PK SK S K Dg) (i : Fin n) (A : HAdversary E) (pk : PK) (sk : SK) :
    (E.sch i).alg.runWithSigningOracle pk sk ((hreduction E i A).main pk) =
      (do let ks ← skeygen E; let hks ← hkeygen E; pure (ks, hks)) >>= fun kk =>
        (fun y => (heufOut E kk.2 i pk y.2.1 y.1, y.2.2)) <$>
          (simulateQ (hflatImpl E i kk.1 kk.2 pk sk)
            (cutWhen (hstopAt (E.brk i)) (A.main (Function.update (pubs kk.1) i pk) kk.2))).run
              (HState.init, []) := by
  have hkey := QueryImpl.run_simulateQ_passthrough_add_liftM
    ((E.sch i).alg.signingOracle pk sk) (do let ks ← skeygen E; let hks ← hkeygen E; pure (ks, hks))
  simp only [SignatureAlg.runWithSigningOracle_def, hreduction, simulateQ_bind, WriterT.run_bind']
  erw [hkey]
  simp only [bind_map_left]
  refine bind_congr fun kk => ?_
  rw [QueryImpl.simulateQ_mapStateTBase_run, run_simulateQ_eq_map_flattenStateTWriterT]
  simp [hflatImpl, Functor.map_map]

lemma wins_of_eufVisible [DecidableEq Dg] [Inhabited Dg] [Inhabited S] [NeZero m]
    (E : HEnv n m D PK SK S K Dg) (hks : Fin m → K) (i : Fin n) (pk : PK) (st : HState n m D Dg S)
    (w : QueryLog (hsigSpec m Dg S)) (out? : Option (D × ℕ × List (HToken n m Dg S)))
    (hlog : HSigLogged E hks i (st, w)) (h : EUFVisible E hks i (E.brk i) pk st out?) :
    (heufOut E hks i pk st out?).1 ∉ w.map Sigma.fst ∧
      (E.sch i).vf pk (heufOut E hks i pk st out?).1 (heufOut E hks i pk st out?).2 = true := by
  obtain ⟨x, hx, c, hc, hf⟩ := h
  unfold heufOut
  cases hfind : ((hvisPayloads (E.brk i) st out?).flatMap htokens).find?
      (isHFreshForgery E hks i pk st) with
  | none =>
      rw [List.find?_eq_none] at hfind
      exact absurd hf (hfind c (List.mem_flatMap.2 ⟨x, hx, hc⟩))
  | some c' =>
      have hc' := List.find?_some hfind
      simp only [isHFreshForgery, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc'
      obtain ⟨⟨-, hvf⟩, hnot⟩ := hc'
      refine ⟨fun hmem => ?_, hvf⟩
      obtain ⟨e, he, heq⟩ := List.mem_map.1 hmem
      have := hlog e he
      rw [heq] at this
      simp [this] at hnot

/-- The flattened `B_i` run bounds `B_i`'s EUF-CMA advantage from below. -/
theorem hprEvent_flat_le_unforgeableAdvantage [DecidableEq Dg] [Inhabited Dg] [Inhabited S]
    [NeZero m] (E : HEnv n m D PK SK S K Dg) (i : Fin n) (A : HAdversary E) :
    prEvent ((E.sch i).alg.keygen >>= fun y => skeygen E >>= fun ks => hkeygen E >>= fun hks =>
      (fun z => EUFVisible E hks i (E.brk i) y.1 z.2.1 z.1) <$>
        (simulateQ (hflatImpl E i ks hks y.1 y.2)
          (cutWhen (hstopAt (E.brk i)) (A.main (Function.update (pubs ks) i y.1) hks))).run
            (HState.init, [])) ≤
      (E.sch i).alg.unforgeableAdvantage ProbCompRuntime.probComp (hreduction E i A) := by
  rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.probComp_evalDist,
    ← prEvent_eq_evalDist_singleton]
  simp only [SignatureAlg.unforgeableExperiment, hrunWithSigningOracle_reduction,
    (E.sch i).verify_eq, map_bind, bind_assoc, bind_map_left, pure_bind, map_pure,
    QueryLog.wasQueried_eq_decide_mem_map_fst]
  refine prEvent_bind_le_bind _ _ _ fun y _ => ?_
  obtain ⟨pk, sk⟩ := y
  refine prEvent_bind_le_bind _ _ _ fun ks _ => ?_
  refine prEvent_bind_le_bind _ _ _ fun hks _ => ?_
  rw [bind_pure_comp]
  refine prEvent_mono_of_support _ _ _ fun z hz hfv => ?_
  obtain ⟨h1, h2⟩ := wins_of_eufVisible E hks i pk z.2.1 z.2.2 z.1
    (hflat_run_sigLogged E i ks hks pk sk _ z hz) hfv
  simp [h1, h2]

/-- Key resampling and F1 turn the cut game (with `break i` disabled) into the flattened run. -/
theorem hprEvent_cut_eq_flat [DecidableEq Dg] (E : HEnv n m D PK SK S K Dg) (i : Fin n)
    (A : HAdversary E) :
    prEvent (skeygen E >>= fun ks => hkeygen E >>= fun hks =>
      (fun z => EUFVisible E hks i (E.brk i) (ks i).1 z.2 z.1) <$>
        (simulateQ (hgame'Impl E i ks hks)
          (cutWhen (hstopAt (E.brk i)) (A.main (pubs ks) hks))).run HState.init) =
    prEvent ((E.sch i).alg.keygen >>= fun y => skeygen E >>= fun ks => hkeygen E >>= fun hks =>
      (fun z => EUFVisible E hks i (E.brk i) y.1 z.2.1 z.1) <$>
        (simulateQ (hflatImpl E i ks hks y.1 y.2)
          (cutWhen (hstopAt (E.brk i)) (A.main (Function.update (pubs ks) i y.1) hks))).run
            (HState.init, [])) := by
  have hF1 : ∀ (y : PK × SK) (ks : Fin n → PK × SK) (hks : Fin m → K),
      (fun z => EUFVisible E hks i (E.brk i) y.1 z.2.1 z.1) <$>
        (simulateQ (hflatImpl E i ks hks y.1 y.2)
          (cutWhen (hstopAt (E.brk i)) (A.main (Function.update (pubs ks) i y.1) hks))).run
            (HState.init, []) =
      (fun z => EUFVisible E hks i (E.brk i) ((Function.update ks i y) i).1 z.2 z.1) <$>
        (simulateQ (hgame'Impl E i (Function.update ks i y) hks)
          (cutWhen (hstopAt (E.brk i)) (A.main (pubs (Function.update ks i y)) hks))).run
            HState.init := by
    intro y ks hks
    rw [← hflat_run_proj E i ks hks y.1 y.2, pubs_update, Function.update_self, Functor.map_map]
    rfl
  simp only [hF1]
  have hL6 := sampleAll_update_evalDistEq n (fun j => (E.sch j).alg.keygen) i
    (fun ks => hkeygen E >>= fun hks => (fun z => EUFVisible E hks i (E.brk i) (ks i).1 z.2 z.1) <$>
      (simulateQ (hgame'Impl E i ks hks)
        (cutWhen (hstopAt (E.brk i)) (A.main (pubs ks) hks))).run HState.init)
  have := hL6.prEvent_eq id
  simp only [id_map] at this
  exact this.symm

/-- **L7 (hashed, signatures).** -/
theorem hprEvent_cut_le_unforgeableAdvantage [DecidableEq Dg] [Inhabited Dg] [Inhabited S]
    [NeZero m] (E : HEnv n m D PK SK S K Dg) (i : Fin n) (A : HAdversary E) :
    prEvent (skeygen E >>= fun ks => hkeygen E >>= fun hks =>
      (fun z => EUFVisible E hks i (E.brk i) (ks i).1 z.2 z.1) <$>
        (simulateQ (hgame'Impl E i ks hks)
          (cutWhen (hstopAt (E.brk i)) (A.main (pubs ks) hks))).run HState.init) ≤
      (E.sch i).alg.unforgeableAdvantage ProbCompRuntime.probComp (hreduction E i A) :=
  (hprEvent_cut_eq_flat E i A).trans_le (hprEvent_flat_le_unforgeableAdvantage E i A)

lemma hcrOut_spec [DecidableEq D] [DecidableEq Dg] [DecidableEq S] [Inhabited D]
    (E : HEnv n m D PK SK S K Dg) (hks : Fin m → K) (h : Fin m) (c : ℕ) (st : HState n m D Dg S)
    (out? : Option (D × ℕ × List (HToken n m Dg S))) (hcr : CRVisible E hks h c st out?) :
    (hcrOut E hks h c st out?).1 ≠ (hcrOut E hks h c st out?).2 ∧
      E.H hks h (hcrOut E hks h c st out?).1 = E.H hks h (hcrOut E hks h c st out?).2 := by
  obtain ⟨e, he, heh, hec, x, hx, y, hy, hne, hH⟩ := hcr
  have hmem : (e.2.2.2, y) ∈ hcrCandidates h c st out? :=
    List.mem_flatMap.2 ⟨e, List.mem_filter.2 ⟨he, by simp [heh, hec]⟩,
      List.mem_map.2 ⟨y, List.mem_flatMap.2 ⟨x, hx, hy⟩, rfl⟩⟩
  unfold hcrOut
  cases hfind : (hcrCandidates h c st out?).find?
      (fun p => decide (p.1 ≠ p.2 ∧ E.H hks h p.1 = E.H hks h p.2)) with
  | none =>
      rw [List.find?_eq_none] at hfind
      exact absurd (decide_eq_true ⟨hne, hH⟩) (hfind _ hmem)
  | some p => simpa using List.find?_some hfind

/-- **L7 (hashed, collisions).** The probability of a visible collision of `h` in the cut honest
game is at most the keyed-CR advantage of `C_h`. -/
theorem hprEvent_cut_le_keyedCRAdvantage [DecidableEq D] [DecidableEq Dg] [DecidableEq S]
    [Inhabited D] (E : HEnv n m D PK SK S K Dg) (h : Fin m) (A : HAdversary E) :
    prEvent (skeygen E >>= fun ks => hkeygen E >>= fun hks =>
      (fun z => CRVisible E hks h (E.hbrk h) z.2 z.1) <$>
        (simulateQ (hgameImpl E ks hks)
          (cutWhen (hstopAt (E.hbrk h)) (A.main (pubs ks) hks))).run HState.init) ≤
      keyedCRAdvantage (E.hash h) (hcrReduction E h A) := by
  let G : (Fin n → PK × SK) → (Fin m → K) → ProbComp Prop := fun ks hks =>
    (fun z => CRVisible E hks h (E.hbrk h) z.2 z.1) <$>
      (simulateQ (hgameImpl E ks hks)
        (cutWhen (hstopAt (E.hbrk h)) (A.main (pubs ks) hks))).run HState.init
  -- resample the key of `h`, then draw it first
  have h1 : (skeygen E >>= fun ks => hkeygen E >>= fun hks => G ks hks) =ᵈ
      ((E.hash h).keygen >>= fun k => skeygen E >>= fun ks => hkeygen E >>= fun hks =>
        G ks (Function.update hks h k)) := by
    let : MeasurableSpace Prop := ⊤
    refine (EvalDistEq.bind_right _ fun ks =>
      (sampleAll_update_evalDistEq m (fun h => (E.hash h).keygen) h (G ks)).symm).trans ?_
    exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap _ _ _)
  have h1' := h1.prEvent_eq id
  simp only [id_map] at h1'
  change prEvent (skeygen E >>= fun ks => hkeygen E >>= fun hks => G ks hks) ≤ _
  rw [h1', keyedCRAdvantage, ← prEvent_eq_evalDist_singleton]
  simp only [keyedCRExperiment, hcrReduction, map_bind, bind_assoc, pure_bind, map_pure]
  refine prEvent_bind_le_bind _ _ _ fun k _ => ?_
  refine prEvent_bind_le_bind _ _ _ fun ks _ => ?_
  refine prEvent_bind_le_bind _ _ _ fun hks _ => ?_
  simp only [G, bind_pure_comp]
  refine prEvent_mono _ _ _ fun z hz => ?_
  obtain ⟨hne, hH⟩ := hcrOut_spec E _ h _ _ _ hz
  simp only [HEnv.H, Function.update_self] at hH
  simp [hne, hH]

/-! ### One step of the honest hashed environment -/

section steps

variable (E : HEnv n m D PK SK S K Dg) (ks : Fin n → PK × SK) (hks : Fin m → K)
  (s : HState n m D Dg S)

/-- What one query can do to the state. -/
def HStepOK (t : (hadvSpec n m D Dg SK S).Domain) (s s' : HState n m D Dg S) : Prop :=
  (s'.now = s.now ∨ ∃ t', t = .inr (.inl (.inl t')) ∧ s'.now = max s.now t') ∧
    (s'.log = s.log ∨ ∃ (j : Fin n) (h : Fin m) (x : HPayload n m D Dg S),
      E.start j ≤ s.now ∧ s.now < E.brk j ∧ s'.log = s.log ++ [(j, s.now, h, x)])

lemma hgame_step_coin (k : ℕ) (y) (hy : y ∈ support ((hgameImpl E ks hks (.inl k)).run s)) :
    HStepOK E (.inl k) s y.2 := by
  simp only [hgameImpl, henvGen_coin, support_map, Set.mem_image] at hy
  obtain ⟨u, -, rfl⟩ := hy
  exact ⟨Or.inl rfl, Or.inl rfl⟩

lemma hgame_step_clock (t : ℕ) (y)
    (hy : y ∈ support ((hgameImpl E ks hks (.inr (.inl (.inl t)))).run s)) :
    HStepOK E (.inr (.inl (.inl t))) s y.2 := by
  simp only [hgameImpl, henvGen_clock, support_pure, Set.mem_singleton_iff] at hy
  subst hy
  exact ⟨Or.inr ⟨t, rfl, rfl⟩, Or.inl rfl⟩

lemma hgame_step_stamp (j : Fin n) (h : Fin m) (x : HPayload n m D Dg S) (y)
    (hy : y ∈ support ((hgameImpl E ks hks (.inr (.inl (.inr (j, h, x))))).run s)) :
    HStepOK E (.inr (.inl (.inr (j, h, x)))) s y.2 := by
  simp only [hgameImpl, henvGen_stamp] at hy
  split_ifs at hy with hw
  · simp only [support_map, Set.mem_image] at hy
    obtain ⟨σ, -, rfl⟩ := hy
    exact ⟨Or.inl rfl, Or.inr ⟨j, h, x, hw.1, hw.2, rfl⟩⟩
  · simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨Or.inl rfl, Or.inl rfl⟩

lemma hgame_step_break (j : Fin n) (y)
    (hy : y ∈ support ((hgameImpl E ks hks (.inr (.inr j))).run s)) :
    HStepOK E (.inr (.inr j)) s y.2 := by
  simp only [hgameImpl, henvGen_break, support_pure, Set.mem_singleton_iff] at hy
  subst hy
  exact ⟨Or.inl rfl, Or.inl rfl⟩

lemma hgame_step (t : (hadvSpec n m D Dg SK S).Domain) (y)
    (hy : y ∈ support ((hgameImpl E ks hks t).run s)) : HStepOK E t s y.2 := by
  rcases t with k | (t | ⟨j, h, x⟩) | j
  · exact hgame_step_coin E ks hks s k y hy
  · exact hgame_step_clock E ks hks s t y hy
  · exact hgame_step_stamp E ks hks s j h x y hy
  · exact hgame_step_break E ks hks s j y hy

lemma hgame_eq_game'_break (i j : Fin n) (hs : s.now < E.brk i) :
    (hgameImpl E ks hks (.inr (.inr j))).run s = (hgame'Impl E i ks hks (.inr (.inr j))).run s := by
  simp only [hgameImpl, hgame'Impl, henvGen_break]
  by_cases hj : j = i
  · subst hj
    simp [not_le.2 hs]
  · simp [hj]

lemma hgame_eq_game' (i : Fin n) (t : (hadvSpec n m D Dg SK S).Domain) (hs : s.now < E.brk i) :
    (hgameImpl E ks hks t).run s = (hgame'Impl E i ks hks t).run s := by
  rcases t with k | (t | ⟨j, h, x⟩) | j
  · rfl
  · rfl
  · rfl
  · exact hgame_eq_game'_break E ks hks s i j hs

end steps

/-! ### Logged stamps are in the past -/

/-- Every logged stamp carries a time no later than the clock. -/
def HLogBefore (s : HState n m D Dg S) : Prop := ∀ e ∈ s.log, e.2.1 ≤ s.now

lemma hlogBefore_step (E : HEnv n m D PK SK S K Dg) (t : (hadvSpec n m D Dg SK S).Domain)
    (s s' : HState n m D Dg S) (hs : HLogBefore s) (hst : HStepOK E t s s') : HLogBefore s' := by
  obtain ⟨hnow, hlog⟩ := hst
  have hle : s.now ≤ s'.now := by
    rcases hnow with h' | ⟨t', -, h'⟩
    · exact h'.ge
    · rw [h']; exact le_max_left _ _
  intro e he
  rcases hlog with h' | ⟨j, h, x, -, -, h'⟩
  · rw [h'] at he
    exact (hs e he).trans hle
  · rw [h'] at he
    rcases List.mem_append.1 he with he | he
    · exact (hs e he).trans hle
    · rw [List.mem_singleton] at he
      subst he
      exact hle

/-- **The run invariant (hashed).** Along every honest run from the initial state, every logged
stamp carries a time no later than the clock. -/
theorem hlogBefore_run (E : HEnv n m D PK SK S K Dg) (ks : Fin n → PK × SK) (hks : Fin m → K)
    {α : Type} (oa : OracleComp (hadvSpec n m D Dg SK S) α)
    (z) (hz : z ∈ support ((simulateQ (hgameImpl E ks hks) oa).run HState.init)) :
    HLogBefore z.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query (hgameImpl E ks hks) HLogBefore
    (fun t s hs y hy => hlogBefore_step E t s y.2 hs (hgame_step E ks hks s t y hy)) oa _
    (fun e he => by simp [HState.init] at he) z hz

/-! ### After the cut -/

/-- After the clock reached `c` (from the state `s₀` at the cut): the clock is at least `c`, and
every entry logged since has time at least `c` and lies in its service's window. -/
def AfterCutH (E : HEnv n m D PK SK S K Dg) (c : ℕ) (s₀ s : HState n m D Dg S) : Prop :=
  c ≤ s.now ∧ ∃ L, s.log = s₀.log ++ L ∧ ∀ e ∈ L, c ≤ e.2.1 ∧ e.2.1 < E.brk e.1

lemma afterCutH_step (E : HEnv n m D PK SK S K Dg) (c : ℕ) (s₀ : HState n m D Dg S)
    (t : (hadvSpec n m D Dg SK S).Domain) (s s' : HState n m D Dg S)
    (hJ : AfterCutH E c s₀ s) (hst : HStepOK E t s s') : AfterCutH E c s₀ s' := by
  obtain ⟨hb, L, hL, hLe⟩ := hJ
  obtain ⟨hnow, hlog⟩ := hst
  refine ⟨?_, ?_⟩
  · rcases hnow with h' | ⟨t', -, h'⟩ <;> rw [h'] <;> omega
  · rcases hlog with h' | ⟨j, h, x, -, hj, h'⟩
    · exact ⟨L, h'.trans hL, hLe⟩
    · refine ⟨L ++ [(j, s.now, h, x)], by rw [h', hL, List.append_assoc], fun e he => ?_⟩
      rcases List.mem_append.1 he with he | he
      · exact hLe e he
      · rw [List.mem_singleton] at he
        subst he
        exact ⟨hb, hj⟩

lemma hvisPayloads_afterCut (E : HEnv n m D PK SK S K Dg) (c : ℕ) (s₀ s : HState n m D Dg S)
    (out : D × ℕ × List (HToken n m Dg S)) (hJ : AfterCutH E c s₀ s) :
    hvisPayloads c s (some out) = hvisPayloads c s₀ none := by
  obtain ⟨hb, L, hL, hLe⟩ := hJ
  have hf : L.filter (fun e => decide (e.2.1 < c)) = [] :=
    List.filter_eq_nil_iff.2 fun e he => by simpa using (hLe e he).1
  simp [hvisPayloads, hL, List.filter_append, hf, not_lt.2 hb]

lemma eufVisible_afterCut_iff [DecidableEq Dg] (E : HEnv n m D PK SK S K Dg) (hks : Fin m → K)
    (i : Fin n) (pk : PK) (s₀ s : HState n m D Dg S) (out : D × ℕ × List (HToken n m Dg S))
    (hJ : AfterCutH E (E.brk i) s₀ s) :
    EUFVisible E hks i (E.brk i) pk s (some out) ↔ EUFVisible E hks i (E.brk i) pk s₀ none := by
  have hvis := hvisPayloads_afterCut E (E.brk i) s₀ s out hJ
  obtain ⟨hb, L, hL, hLe⟩ := hJ
  have hsig : ∀ msg, signedBy E hks i s msg = signedBy E hks i s₀ msg := by
    intro msg
    have hnone : L.any (fun e => decide (e.1 = i ∧ e.2.1 = msg.1 ∧ e.2.2.1 = msg.2.1 ∧
        E.H hks msg.2.1 e.2.2.2 = msg.2.2)) = false := by
      rw [List.any_eq_false]
      intro e he hd
      simp only [decide_eq_true_eq] at hd
      have := hLe e he
      rw [hd.1] at this
      omega
    simp only [signedBy, hL, List.any_append, hnone, Bool.or_false]
  have hfresh : ∀ c, isHFreshForgery E hks i pk s c = isHFreshForgery E hks i pk s₀ c := by
    intro c
    simp only [isHFreshForgery, hsig]
  simp only [EUFVisible, hvis, hfresh]

lemma crVisible_afterCut_iff [DecidableEq D] [DecidableEq Dg] [DecidableEq S]
    (E : HEnv n m D PK SK S K Dg) (hks : Fin m → K) (h : Fin m) (c : ℕ) (s₀ s : HState n m D Dg S)
    (out : D × ℕ × List (HToken n m Dg S)) (hJ : AfterCutH E c s₀ s) :
    CRVisible E hks h c s (some out) ↔ CRVisible E hks h c s₀ none := by
  have hvis := hvisPayloads_afterCut E c s₀ s out hJ
  obtain ⟨hb, L, hL, hLe⟩ := hJ
  simp only [CRVisible, hvis, hL, List.mem_append]
  constructor
  · rintro ⟨e, he | he, heh, hec, rest⟩
    · exact ⟨e, he, heh, hec, rest⟩
    · exact absurd hec (not_lt.2 (hLe e he).1)
  · rintro ⟨e, he, heh, hec, rest⟩
    exact ⟨e, Or.inl he, heh, hec, rest⟩

lemma hafterCut_of_stop (E : HEnv n m D PK SK S K Dg) (ks : Fin n → PK × SK) (hks : Fin m → K)
    (c : ℕ) (t : (hadvSpec n m D Dg SK S).Domain) (s : HState n m D Dg S)
    (hst : hstopAt c t = true) (k : (hadvSpec n m D Dg SK S).Range t → OracleComp
      (hadvSpec n m D Dg SK S) (D × ℕ × List (HToken n m Dg S)))
    (z) (hz : z ∈ support ((simulateQ (hgameImpl E ks hks)
      (liftM ((hadvSpec n m D Dg SK S).query t) >>= k)).run s)) :
    AfterCutH E c s z.2 := by
  rcases t with k' | (t | ⟨j, h, x⟩) | j
  · simp [hstopAt] at hst
  · simp only [hstopAt, decide_eq_true_eq] at hst
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have h0 : AfterCutH E c s y.2 := by
      simp only [hgameImpl, henvGen_clock, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨le_max_of_le_right hst, [], by simp, by simp⟩
    exact OracleComp.simulateQ_run_preserves_inv_of_query (hgameImpl E ks hks)
      (AfterCutH E c s) (fun t s' hs' y' hy' => afterCutH_step E c s t s' y'.2 hs'
        (hgame_step E ks hks s' t y' hy')) _ y.2 h0 z hz
  · simp [hstopAt] at hst
  · simp [hstopAt] at hst

/-- Cutting at `brk i` for the signature event. -/
theorem hprEvent_full_le_cut_euf [DecidableEq Dg] (E : HEnv n m D PK SK S K Dg) (i : Fin n)
    (ks : Fin n → PK × SK) (hks : Fin m → K)
    (oa : OracleComp (hadvSpec n m D Dg SK S) (D × ℕ × List (HToken n m Dg S)))
    (hb : 0 < E.brk i) :
    Pr{let z ← (simulateQ (hgameImpl E ks hks) oa).run HState.init}[
        EUFVisible E hks i (E.brk i) (ks i).1 z.2 (some z.1)] ≤
      Pr{let z ← ((simulateQ (hgame'Impl E i ks hks) (cutWhen (hstopAt (E.brk i)) oa)).run
        HState.init)}[EUFVisible E hks i (E.brk i) (ks i).1 z.2 z.1] := by
  refine prEvent_run_le_cutWhen (hgameImpl E ks hks) (hgame'Impl E i ks hks) (hstopAt (E.brk i))
    (fun s => s.now < E.brk i) (fun t s _ hs => hgame_eq_game' E ks hks s i t hs) ?_
    (fun x s => EUFVisible E hks i (E.brk i) (ks i).1 s (some x))
    (fun o s => EUFVisible E hks i (E.brk i) (ks i).1 s o) (fun _ _ _ h => h) ?_ oa HState.init hb
  · intro t s hst hs y hy
    obtain ⟨hnow, -⟩ := hgame_step E ks hks s t y hy
    rcases hnow with h | ⟨t', rfl, h⟩
    · rw [h]; exact hs
    · simp only [hstopAt, decide_eq_false_iff_not, not_le] at hst
      rw [h]; exact max_lt hs hst
  · intro t s hst _ hE k z hz
    exact fun hfv => hE ((eufVisible_afterCut_iff E hks i _ s z.2 z.1
      (hafterCut_of_stop E ks hks _ t s hst k z hz)).1 hfv)

/-- Cutting at `hbrk h` for the collision event. -/
theorem hprEvent_full_le_cut_cr [DecidableEq D] [DecidableEq Dg] [DecidableEq S]
    (E : HEnv n m D PK SK S K Dg) (h : Fin m) (ks : Fin n → PK × SK) (hks : Fin m → K)
    (oa : OracleComp (hadvSpec n m D Dg SK S) (D × ℕ × List (HToken n m Dg S))) :
    Pr{let z ← (simulateQ (hgameImpl E ks hks) oa).run HState.init}[
        CRVisible E hks h (E.hbrk h) z.2 (some z.1)] ≤
      Pr{let z ← ((simulateQ (hgameImpl E ks hks) (cutWhen (hstopAt (E.hbrk h)) oa)).run
        HState.init)}[CRVisible E hks h (E.hbrk h) z.2 z.1] := by
  refine prEvent_run_le_cutWhen (hgameImpl E ks hks) (hgameImpl E ks hks) (hstopAt (E.hbrk h))
    (fun _ => True) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ => trivial)
    (fun x s => CRVisible E hks h (E.hbrk h) s (some x))
    (fun o s => CRVisible E hks h (E.hbrk h) s o) (fun _ _ _ h => h) ?_ oa HState.init trivial
  intro t s hst _ hE k z hz
  exact fun hcr => hE ((crVisible_afterCut_iff E hks h _ s z.2 z.1
    (hafterCut_of_stop E ks hks _ t s hst k z hz)).1 hcr)

/-! ### The headline theorem (R3b) -/

/-- **Paper 2, result 3, part R3b: renewal-chain soundness with hash renewal.** Under conservative
policies for signatures (`pol ≤ brk`) and hashes (`hpol ≤ hbrk`), the advantage of any adversary
in the hashed renewal game is at most the sum of the EUF-CMA advantages of the reductions `B_i`
over the services that started by `tver`, plus the sum over all hash functions of the keyed
collision-resistance advantages of the collision finders `C_h`. Each reduction runs the adversary
only until its first clock query to the relevant break time. The game is the one of
`Renewal/HashModel.lean`: stamp requests carry the preimage (D8; digest-only requests as in
RFC 3161 or PST 2016 are not covered), and adversaries are classical, with no running times. -/
theorem hadvantage_le [DecidableEq D] [DecidableEq Dg] [DecidableEq S] [Inhabited D]
    [Inhabited Dg] [Inhabited S] [NeZero m] (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ)
    (hpol : Fin m → ℕ) (hpolb : ∀ i, pol i ≤ E.brk i) (hhpol : ∀ h, hpol h ≤ E.hbrk h)
    (A : HAdversary E) (tver : ℕ) :
    hadvantage E pol hpol A tver ≤
      (∑ i ∈ Finset.univ.filter (fun i => E.start i ≤ tver),
        (E.sch i).alg.unforgeableAdvantage ProbCompRuntime.probComp (hreduction E i A)) +
      ∑ h, keyedCRAdvantage (E.hash h) (hcrReduction E h A) := by
  classical
  let mx : ProbComp ((Fin n → PK × SK) × (Fin m → K) ×
      ((D × ℕ × List (HToken n m Dg S)) × HState n m D Dg S)) :=
    skeygen E >>= fun ks => hkeygen E >>= fun hks =>
      (fun z => (ks, hks, z)) <$> (simulateQ (hgameImpl E ks hks) (A.main (pubs ks) hks)).run
        HState.init
  have h0 : hadvantage E pol hpol A tver =
      prEvent ((fun x => HWins E pol hpol (pubs x.1) x.2.1 tver x.2.2.1 x.2.2.2) <$> mx) := by
    rw [prEvent_eq_evalDist_decide]
    simp [hadvantage, hexperiment, mx]
  have heuf : ∀ i, prEvent ((fun x => EUFVisible E x.2.1 i (E.brk i) (pubs x.1 i) x.2.2.2
      (some x.2.2.1)) <$> mx) ≤
      (E.sch i).alg.unforgeableAdvantage ProbCompRuntime.probComp (hreduction E i A) := by
    intro i
    by_cases hb : E.brk i = 0
    · rw [prEvent_eq_zero_of_forall_not _ _ fun x => by
        rintro ⟨y, hy, -⟩
        rw [hb] at hy
        cases hc : x.2.2.2.now <;> simp [hvisPayloads] at hy]
      exact zero_le
    · refine le_trans ?_ (hprEvent_cut_le_unforgeableAdvantage E i A)
      simp only [mx, map_bind, Functor.map_map]
      refine prEvent_bind_le_bind _ _ _ fun ks _ => ?_
      refine prEvent_bind_le_bind _ _ _ fun hks _ => ?_
      exact hprEvent_full_le_cut_euf E i ks hks _ (Nat.pos_of_ne_zero hb)
  have hcr : ∀ h, prEvent ((fun x => CRVisible E x.2.1 h (E.hbrk h) x.2.2.2 (some x.2.2.1)) <$>
      mx) ≤ keyedCRAdvantage (E.hash h) (hcrReduction E h A) := by
    intro h
    refine le_trans ?_ (hprEvent_cut_le_keyedCRAdvantage E h A)
    simp only [mx, map_bind, Functor.map_map]
    refine prEvent_bind_le_bind _ _ _ fun ks _ => ?_
    refine prEvent_bind_le_bind _ _ _ fun hks _ => ?_
    exact hprEvent_full_le_cut_cr E h ks hks _
  calc hadvantage E pol hpol A tver
      = prEvent ((fun x => HWins E pol hpol (pubs x.1) x.2.1 tver x.2.2.1 x.2.2.2) <$> mx) := h0
    _ ≤ prEvent ((fun x => (∃ i ∈ Finset.univ.filter (fun i => E.start i ≤ tver),
          EUFVisible E x.2.1 i (E.brk i) (pubs x.1 i) x.2.2.2 (some x.2.2.1)) ∨
          (∃ h ∈ (Finset.univ : Finset (Fin m)),
            CRVisible E x.2.1 h (E.hbrk h) x.2.2.2 (some x.2.2.1))) <$> mx) :=
        prEvent_mono_of_support _ _ _ fun x hx hw => by
          have hinv : HLogBefore x.2.2.2 := by
            simp only [mx, mem_support_bind_iff, support_map, Set.mem_image] at hx
            obtain ⟨ks, -, hks, -, z, hz, rfl⟩ := hx
            exact hlogBefore_run E ks hks _ z hz
          rcases exists_bad_of_wins E pol hpol hpolb hhpol _ _ tver _ _ hinv hw with
            ⟨i, hi, hv⟩ | ⟨h, hv⟩
          · exact Or.inl ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, hv⟩
          · exact Or.inr ⟨h, Finset.mem_univ _, hv⟩
    _ ≤ prEvent ((fun x => ∃ i ∈ Finset.univ.filter (fun i => E.start i ≤ tver),
          EUFVisible E x.2.1 i (E.brk i) (pubs x.1 i) x.2.2.2 (some x.2.2.1)) <$> mx) +
        prEvent ((fun x => ∃ h ∈ (Finset.univ : Finset (Fin m)),
          CRVisible E x.2.1 h (E.hbrk h) x.2.2.2 (some x.2.2.1)) <$> mx) :=
        prEvent_or_le _ _ _
    _ ≤ (∑ i ∈ Finset.univ.filter (fun i => E.start i ≤ tver),
          prEvent ((fun x => EUFVisible E x.2.1 i (E.brk i) (pubs x.1 i) x.2.2.2
            (some x.2.2.1)) <$> mx)) +
        ∑ h, prEvent ((fun x => CRVisible E x.2.1 h (E.hbrk h) x.2.2.2 (some x.2.2.1)) <$> mx) :=
        add_le_add (prEvent_exists_finset_le _ _ _) (prEvent_exists_finset_le _ _ _)
    _ ≤ _ := add_le_add (Finset.sum_le_sum fun i _ => heuf i) (Finset.sum_le_sum fun h _ => hcr h)

end Hashed

end Renewal

end LeanRecords
