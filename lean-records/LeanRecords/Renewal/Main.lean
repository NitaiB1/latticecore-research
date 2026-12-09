/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import LeanRecords.Renewal.Reduction

/-!
# Renewal-chain soundness (paper 2, result 3, part R3a)

The headline theorem: under a conservative break-time policy (`pol ≤ brk`), the advantage of any
adversary in the renewal game is at most the sum, over the services that started by the
verification time, of the EUF-CMA advantages of the named reductions `B_i` (Geihs, PhD thesis
2018, Theorem 4.2, in concrete-security form).

The proof:

1. (L1, `exists_forgeryVisible_of_wins`, with the run invariant `logBefore_run`: every logged
   stamp is no later than the clock) a win contains a fresh forgery of some service `i` with
   `start i ≤ tver`, visible before `brk i`;
2. (L2) the union bound over those services;
3. (L3 + L4, `prEvent_full_le_cut`) for each `i`, the probability of that event in the full run is
   at most its probability in the run cut at the adversary's first clock query to `brk i` or
   later: once the clock reaches `brk i`, service `i` stamps nothing more and every later log entry
   carries a time `≥ brk i`, so nothing that happens afterwards can create a visible fresh
   service-`i` forgery;
4. (L7, `prEvent_cut_le_unforgeableAdvantage`) the cut probability is at most the EUF-CMA advantage
   of `B_i`.

Services with `brk i = 0` contribute nothing: no forgery is visible before time `0`.

## Scope

TS-LTIS-style signature renewal (Geihs's thesis, Construction 4.1), not RFC 4998 evidence records.
Classical adversaries; no running times or step bounds (a VCVio adversary carries none): the bound
is in terms of the named reductions `B_i`, and reading `B_i`'s work as the adversary's pre-`brk i`
work plus simulation is a meta-level remark. The verifier checks exactly Geihs's condition (each
link valid at the next link's time, `start ≤ t_{j+1} < pol`); link times need not be ordered.

## Main statements

* `LeanRecords.Renewal.logBefore_run`: in every reachable state, every logged stamp carries a time
  no later than the clock.
* `LeanRecords.Renewal.prEvent_full_le_cut`: cutting at the break time.
* `LeanRecords.Renewal.advantage_le`: renewal-chain soundness.
-/

open OracleSpec OracleComp ENNReal

namespace LeanRecords

namespace Renewal

variable {n : ℕ} {D PK SK S : Type}

/-! ### After the cut (L4) -/

/-- The invariant after the clock has reached `b = brk i`, relative to the state `s₀` at the cut:
the clock is at least `b`, and every log entry added since has time at least `b` and belongs to a
service other than `i`. -/
def AfterCut (i : Fin n) (b : ℕ) (s₀ s : GState n D S) : Prop :=
  b ≤ s.now ∧ ∃ L, s.log = s₀.log ++ L ∧ ∀ e ∈ L, b ≤ e.2.1 ∧ e.1 ≠ i

lemma afterCut_step (E : Env n D PK SK S) (i : Fin n) (s₀ : GState n D S)
    (t : (advSpec n D SK S).Domain)
    (s s' : GState n D S) (h : AfterCut i (E.brk i) s₀ s) (hst : StepOK E t s s') :
    AfterCut i (E.brk i) s₀ s' := by
  obtain ⟨hb, L, hL, hLe⟩ := h
  obtain ⟨hnow, hlog⟩ := hst
  refine ⟨?_, ?_⟩
  · rcases hnow with h' | ⟨t', -, h'⟩ <;> rw [h'] <;> omega
  · rcases hlog with h' | ⟨j, x, -, hj, h'⟩
    · exact ⟨L, h'.trans hL, hLe⟩
    · refine ⟨L ++ [(j, s.now, x)], by rw [h', hL, List.append_assoc], fun e he => ?_⟩
      rcases List.mem_append.1 he with he | he
      · exact hLe e he
      · rw [List.mem_singleton] at he
        subst he
        refine ⟨hb, fun hji => ?_⟩
        dsimp only at hji
        subst hji
        omega

/-- Once the cut invariant holds, a visible fresh forgery in the final state and output is exactly a
visible fresh forgery at the cut (with no output). -/
lemma forgeryVisible_afterCut_iff [DecidableEq D] [DecidableEq S] (E : Env n D PK SK S) (i : Fin n)
    (pk : PK) (s₀ s : GState n D S) (out : D × ℕ × List (Token n S))
    (h : AfterCut i (E.brk i) s₀ s) :
    ForgeryVisible E i (E.brk i) pk s (some out) ↔ ForgeryVisible E i (E.brk i) pk s₀ none := by
  obtain ⟨hb, L, hL, hLe⟩ := h
  have hvis : visible (E.brk i) s (some out) = visible (E.brk i) s₀ none := by
    have hf : L.filter (fun e => decide (e.2.1 < E.brk i)) = [] :=
      List.filter_eq_nil_iff.2 fun e he => by simpa using (hLe e he).1
    simp [visible, hL, List.filter_append, hf, not_lt.2 hb]
  have hfresh : ∀ c, isFreshForgery E i pk s c = isFreshForgery E i pk s₀ c := by
    intro c
    have : (i, c.2.1) ∈ s.log ↔ (i, c.2.1) ∈ s₀.log := by
      rw [hL, List.mem_append]
      exact ⟨fun h => h.resolve_right fun h' => (hLe _ h').2 rfl, Or.inl⟩
    simp only [isFreshForgery, this]
  simp only [ForgeryVisible, hvis, hfresh]

lemma not_forgeryVisible_zero [DecidableEq D] [DecidableEq S] (E : Env n D PK SK S) (i : Fin n)
    (pk : PK) (st : GState n D S) (out? : Option (D × ℕ × List (Token n S))) :
    ¬ ForgeryVisible E i 0 pk st out? := by
  rintro ⟨c, hc, -⟩
  cases out? <;> simp [visible] at hc

/-! ### Logged stamps are in the past -/

/-- Every logged stamp carries a time no later than the clock. -/
def LogBefore (s : GState n D S) : Prop := ∀ e ∈ s.log, e.2.1 ≤ s.now

lemma logBefore_step (E : Env n D PK SK S) (t : (advSpec n D SK S).Domain) (s s' : GState n D S)
    (h : LogBefore s) (hst : StepOK E t s s') : LogBefore s' := by
  obtain ⟨hnow, hlog⟩ := hst
  have hle : s.now ≤ s'.now := by
    rcases hnow with h' | ⟨t', -, h'⟩
    · exact h'.ge
    · rw [h']; exact le_max_left _ _
  intro e he
  rcases hlog with h' | ⟨j, x, -, -, h'⟩
  · rw [h'] at he
    exact (h e he).trans hle
  · rw [h'] at he
    rcases List.mem_append.1 he with he | he
    · exact (h e he).trans hle
    · rw [List.mem_singleton] at he
      subst he
      exact hle

/-- **The run invariant.** Along every honest run from the initial state, every logged stamp
carries a time no later than the clock. -/
theorem logBefore_run (E : Env n D PK SK S) (ks : Fin n → PK × SK) {α : Type}
    (oa : OracleComp (advSpec n D SK S) α)
    (z) (hz : z ∈ support ((simulateQ (gameImpl E ks) oa).run GState.init)) : LogBefore z.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query (gameImpl E ks) LogBefore
    (fun t s hs y hy => logBefore_step E t s y.2 hs (gameImpl_step E ks s t y hy)) oa _
    (fun e he => by simp [GState.init] at he) z hz

/-! ### The cut lemma for the renewal game (L3 + L4) -/

/-- **Cutting at the break time (L3 + L4).** For any adversary program and keys, the probability
that a fresh service-`i` forgery is visible before `brk i` in the full honest run is at most its
probability in the run of the program cut at its first clock query to `brk i` or later, under the
reduction-compatible environment. -/
theorem prEvent_full_le_cut [DecidableEq D] [DecidableEq S] (E : Env n D PK SK S) (i : Fin n)
    (ks : Fin n → PK × SK) (oa : OracleComp (advSpec n D SK S) (D × ℕ × List (Token n S)))
    (hb : 0 < E.brk i) :
    Pr{let z ← (simulateQ (gameImpl E ks) oa).run GState.init}[
        ForgeryVisible E i (E.brk i) (ks i).1 z.2 (some z.1)] ≤
      Pr{let z ← (simulateQ (game'Impl E i ks) (cutWhen (stopAt (E.brk i)) oa)).run GState.init}[
        ForgeryVisible E i (E.brk i) (ks i).1 z.2 z.1] := by
  refine prEvent_run_le_cutWhen (gameImpl E ks) (game'Impl E i ks) (stopAt (E.brk i))
    (fun s => s.now < E.brk i) (fun t s _ hs => gameImpl_eq_game'Impl E ks s i t hs) ?_
    (fun x s => ForgeryVisible E i (E.brk i) (ks i).1 s (some x))
    (fun o s => ForgeryVisible E i (E.brk i) (ks i).1 s o) (fun _ _ _ h => h) ?_ oa GState.init hb
  · -- non-stopping queries keep the clock before `brk i`
    intro t s hst hs y hy
    obtain ⟨hnow, -⟩ := gameImpl_step E ks s t y hy
    rcases hnow with h | ⟨t', rfl, h⟩
    · rw [h]; exact hs
    · simp only [stopAt, decide_eq_false_iff_not, not_le] at hst
      rw [h]; exact max_lt hs hst
  · -- after a stopping query, nothing that happens can produce a new visible forgery
    intro t s hst hs hE k z hz
    rcases t with k' | (t | ⟨j, x⟩) | j
    · simp [stopAt] at hst
    · simp only [stopAt, decide_eq_true_eq] at hst
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      have hy' := gameImpl_step E ks s _ y hy
      have h0 : AfterCut i (E.brk i) s y.2 := by
        obtain ⟨hnow, hlog⟩ := hy'
        refine ⟨?_, [], ?_, by simp⟩
        · rcases hnow with h | ⟨t', ht', h⟩
          · -- a clock query always moves to `max now t`
            simp only [gameImpl, envGen_clock, support_pure, Set.mem_singleton_iff] at hy
            subst hy
            exact le_max_of_le_right hst
          · cases ht'
            rw [h]; exact le_max_of_le_right hst
        · rcases hlog with h | ⟨j, x, -, -, h⟩
          · simp [h]
          · simp only [gameImpl, envGen_clock, support_pure, Set.mem_singleton_iff] at hy
            subst hy
            simp at h
      have hJ := OracleComp.simulateQ_run_preserves_inv_of_query (gameImpl E ks)
        (AfterCut i (E.brk i) s) (fun t s' hs' y' hy' => afterCut_step E i s t s' y'.2 hs'
          (gameImpl_step E ks s' t y' hy')) _ y.2 h0 z hz
      exact fun hfv => hE ((forgeryVisible_afterCut_iff E i _ s z.2 z.1 hJ).1 hfv)
    · simp [stopAt] at hst
    · simp [stopAt] at hst

/-! ### The headline theorem -/

/-- **Paper 2, result 3, part R3a: renewal-chain soundness** (Geihs, PhD thesis 2018,
Theorem 4.2, concrete-security form). If the verifier's break-time policy is conservative
(`pol i ≤ brk i` for every service), the advantage of any adversary in the renewal game with
verification time `tver` is at most the sum, over the services that started by `tver`, of the
EUF-CMA advantage of the named reduction `B_i = reduction E i A` against service `i`'s scheme.
Each `B_i` runs the adversary only until its first clock query to `brk i` or later
(`reduction_eq_of_cut_eq`) and makes at most as many signing queries as the adversary's stamp
queries to service `i` before that point (`reduction_isQueryBoundP`). -/
theorem advantage_le [DecidableEq D] [DecidableEq S] [Inhabited D] [Inhabited S]
    (E : Env n D PK SK S) (pol : Fin n → ℕ) (hpol : ∀ i, pol i ≤ E.brk i) (A : Adversary E)
    (tver : ℕ) :
    advantage E pol A tver ≤
      ∑ i ∈ Finset.univ.filter (fun i => E.start i ≤ tver),
        (E.sch i).alg.unforgeableAdvantage ProbCompRuntime.probComp (reduction E i A) := by
  classical
  let mx : ProbComp ((Fin n → PK × SK) × ((D × ℕ × List (Token n S)) × GState n D S)) :=
    keygenAll E >>= fun ks =>
      (fun z => (ks, z)) <$> (simulateQ (gameImpl E ks) (A.main (pubs ks))).run GState.init
  have h0 : advantage E pol A tver =
      prEvent ((fun x => Wins E pol (pubs x.1) tver x.2.1 x.2.2) <$> mx) := by
    rw [prEvent_eq_evalDist_decide]
    simp [advantage, experiment, mx]
  have hstep : ∀ i, prEvent ((fun x => ForgeryVisible E i (E.brk i) (pubs x.1 i) x.2.2 (some x.2.1))
      <$> mx) ≤ (E.sch i).alg.unforgeableAdvantage ProbCompRuntime.probComp (reduction E i A) := by
    intro i
    by_cases hb : E.brk i = 0
    · rw [prEvent_eq_zero_of_forall_not _ _ fun x => by
        rw [hb]; exact not_forgeryVisible_zero E i _ _ _]
      exact zero_le
    · refine le_trans ?_ (prEvent_cut_le_unforgeableAdvantage E i A)
      simp only [mx, map_bind, Functor.map_map]
      refine prEvent_bind_le_bind _ _ _ fun ks _ => ?_
      exact prEvent_full_le_cut E i ks _ (Nat.pos_of_ne_zero hb)
  calc advantage E pol A tver
      = prEvent ((fun x => Wins E pol (pubs x.1) tver x.2.1 x.2.2) <$> mx) := h0
    _ ≤ prEvent ((fun x => ∃ i ∈ Finset.univ.filter (fun i => E.start i ≤ tver),
          ForgeryVisible E i (E.brk i) (pubs x.1 i) x.2.2 (some x.2.1)) <$> mx) :=
        prEvent_mono_of_support _ _ _ fun x hx hw => by
          have hinv : LogBefore x.2.2 := by
            simp only [mx, mem_support_bind_iff, support_map, Set.mem_image] at hx
            obtain ⟨ks, -, z, hz, rfl⟩ := hx
            exact logBefore_run E ks _ z hz
          obtain ⟨i, hi, hfv⟩ := exists_forgeryVisible_of_wins E pol hpol _ tver _ _ hinv hw
          exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, hfv⟩
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => E.start i ≤ tver),
          prEvent ((fun x => ForgeryVisible E i (E.brk i) (pubs x.1 i) x.2.2 (some x.2.1))
            <$> mx) :=
        prEvent_exists_finset_le _ _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => hstep i

end Renewal

end LeanRecords
