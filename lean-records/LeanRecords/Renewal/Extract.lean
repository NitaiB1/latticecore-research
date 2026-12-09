/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import LeanRecords.Renewal.Model

/-!
# Extracting a forgery from a winning chain

If the adversary wins the renewal game under a conservative policy (`pol ≤ brk`), some link of its
chain is a signature that its service never issued, and it was shown before that service's break
time: inside a payload the adversary asked to stamp before the break, or in the final output if
the game ended before the break. This is the pure, combinatorial core of Geihs's Theorem 4.2
(thesis pp. 30–31, the "key step" and gap G2 of the spec): the proof takes the **last** link whose
`(service, time, payload)` was never stamped.

## Main definitions

* `LeanRecords.Renewal.exposed x`: the tokens inside payload `x`, each with its service, the
  message it must sign and its signature.
* `LeanRecords.Renewal.visible b st out?`: the tokens shown before time `b`: those inside payloads
  stamped at times `< b`, and those in the output if the game ended before `b`.
* `LeanRecords.Renewal.isFreshForgery E i pk st c`: `c` is a service-`i` token that verifies under
  `pk` and whose message service `i` never stamped.
* `LeanRecords.Renewal.ForgeryVisible E i b pk st out?`: some fresh service-`i` forgery is visible
  before `b`.

## Main statements

* `LeanRecords.Renewal.exists_forgeryVisible_of_wins`: a winning final state and output, under a
  policy with `pol ≤ brk` and with every logged stamp no later than the clock, contain a fresh
  forgery of some service `i` with `start i ≤ tver` that is visible before `brk i`.
-/

open OracleSpec OracleComp ENNReal

namespace LeanRecords

namespace Renewal

variable {n : ℕ} {D PK SK S : Type}

/-- The tokens inside a payload `x = (d, P)`: for each link `j`, its service, the message it must
sign (`linkMsg d P j P[j]`) and its signature. -/
def exposed (x : Payload n D S) : List (Fin n × Msg n D S × S) :=
  x.2.mapIdx fun j τ => (τ.svc, linkMsg x.1 x.2 j τ, τ.sig)

/-- The tokens visible before time `b`: those inside payloads stamped at a time `< b`, and those of
the output if there is one and the clock is still before `b`. -/
def visible (b : ℕ) (st : GState n D S) (out? : Option (D × ℕ × List (Token n S))) :
    List (Fin n × Msg n D S × S) :=
  (st.log.filter fun e => decide (e.2.1 < b)).flatMap (fun e => exposed e.2.2) ++
    (match out? with
     | some o => if st.now < b then exposed (o.1, o.2.2) else []
     | none => [])

/-- `c` is a fresh forgery for service `i` under `pk`: it is a service-`i` token, it verifies, and
service `i` never stamped its message. -/
def isFreshForgery [DecidableEq D] [DecidableEq S] (E : Env n D PK SK S) (i : Fin n) (pk : PK)
    (st : GState n D S) (c : Fin n × Msg n D S × S) : Bool :=
  decide (c.1 = i) && (E.sch i).vf pk c.2.1 c.2.2 && !decide ((i, c.2.1) ∈ st.log)

/-- A fresh service-`i` forgery is visible before time `b`. -/
def ForgeryVisible [DecidableEq D] [DecidableEq S] (E : Env n D PK SK S) (i : Fin n) (b : ℕ)
    (pk : PK) (st : GState n D S) (out? : Option (D × ℕ × List (Token n S))) : Prop :=
  ∃ c ∈ visible b st out?, isFreshForgery E i pk st c = true

lemma mem_exposed (x : Payload n D S) (j : ℕ) (hj : j < x.2.length) :
    (x.2[j].svc, linkMsg x.1 x.2 j x.2[j], x.2[j].sig) ∈ exposed x := by
  rw [List.mem_iff_getElem]
  exact ⟨j, by simpa [exposed] using hj, by simp [exposed]⟩

lemma nextTime_of_lt (P : List (Token n S)) (tver j : ℕ) (hj : j + 1 < P.length) :
    nextTime P tver j = P[j + 1].time := by
  simp [nextTime, List.getElem?_eq_getElem hj]

lemma nextTime_of_ge (P : List (Token n S)) (tver j : ℕ) (hj : P.length ≤ j + 1) :
    nextTime P tver j = tver := by
  simp [nextTime, List.getElem?_eq_none hj]

/-- A "next time" is at most `tver` when the next link, if there is one, carries a time at most
`tver` (after the last link the next time is `tver` itself). -/
lemma nextTime_le_tver (P : List (Token n S)) (tver j : ℕ)
    (h : ∀ hj : j + 1 < P.length, P[j + 1].time ≤ tver) : nextTime P tver j ≤ tver := by
  by_cases hj : j + 1 < P.length
  · rw [nextTime_of_lt _ _ _ hj]; exact h hj
  · rw [nextTime_of_ge _ _ _ (by omega)]

/-- **Extraction (L1).** If the adversary wins with output `out` and final state `st`, the policy is
conservative (`pol ≤ brk`), and every logged stamp carries a time no later than the final clock
(true of every reachable state, `logBefore_run`), then for some service `i` that started by `tver`,
a fresh service-`i` forgery is visible before `brk i`. The forgery is the last link of the chain
whose `(service, time, payload)` was never stamped. Either the link after it was stamped, at a time
`t_{j+1}` with `start i ≤ t_{j+1} < pol i ≤ brk i` (and `t_{j+1} ≤ now ≤ tver` because it was
logged), or it is the last link and `start i ≤ tver < pol i ≤ brk i`. No ordering of the link
times is used. -/
theorem exists_forgeryVisible_of_wins [DecidableEq D] [DecidableEq S] (E : Env n D PK SK S)
    (pol : Fin n → ℕ) (hpol : ∀ i, pol i ≤ E.brk i) (pks : Fin n → PK) (tver : ℕ)
    (out : D × ℕ × List (Token n S)) (st : GState n D S) (hlog : ∀ e ∈ st.log, e.2.1 ≤ st.now)
    (h : Wins E pol pks tver out st) :
    ∃ i, E.start i ≤ tver ∧ ForgeryVisible E i (E.brk i) (pks i) st (some out) := by
  obtain ⟨d, t, P⟩ := out
  obtain ⟨hnow, ⟨hhead, hP⟩, hfresh⟩ := h
  dsimp only at hhead hP hfresh hnow
  -- every unstamped link yields the conclusion, by induction on the number of links after it
  have key : ∀ (m j : ℕ) (hj : j < P.length), j + 1 + m = P.length →
      (P[j].svc, linkMsg d P j P[j]) ∉ st.log →
      ∃ i, E.start i ≤ tver ∧ ForgeryVisible E i (E.brk i) (pks i) st (some (d, t, P)) := by
    intro m
    induction m with
    | zero =>
        intro j hj hlast hun
        obtain ⟨hvf, hst, hpolj⟩ := hP j hj
        have hnext : nextTime P tver j = tver := nextTime_of_ge _ _ _ (by omega)
        rw [hnext] at hst hpolj
        refine ⟨P[j].svc, hst, ⟨(P[j].svc, linkMsg d P j P[j], P[j].sig), ?_, ?_⟩⟩
        · refine List.mem_append_right _ ?_
          have hlt : st.now < E.brk P[j].svc := lt_of_le_of_lt hnow (hpolj.trans_le (hpol _))
          simp only [hlt, ite_true]
          exact mem_exposed (d, P) j hj
        · simp [isFreshForgery, hvf, hun]
    | succ m ih =>
        intro j hj hlen hun
        by_cases hun' : (P[j + 1].svc, linkMsg d P (j + 1) P[j + 1]) ∉ st.log
        · exact ih (j + 1) (by omega) (by omega) hun'
        · rw [not_not] at hun'
          obtain ⟨hvf, hst, hpolj⟩ := hP j hj
          have hnext : nextTime P tver j = P[j + 1].time := nextTime_of_lt _ _ _ (by omega)
          -- the next link was stamped, so its time is at most the final clock, hence `≤ tver`
          have hle : nextTime P tver j ≤ tver :=
            nextTime_le_tver P tver j fun _ => (hlog _ hun').trans hnow
          refine ⟨P[j].svc, hst.trans hle,
            ⟨(P[j].svc, linkMsg d P j P[j], P[j].sig), ?_, ?_⟩⟩
          · refine List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_filter.2 ⟨hun', ?_⟩, ?_⟩)
            · rw [hnext] at hpolj
              exact decide_eq_true (hpolj.trans_le (hpol _))
            · have hjt : j < (P.take (j + 1)).length := by simp; omega
              have h1 := mem_exposed (d, P.take (j + 1)) j hjt
              have h2 : (P.take (j + 1))[j] = P[j] := List.getElem_take
              simp only [h2] at h1
              have h3 : List.take j (List.take (j + 1) P) = List.take j P := by
                rw [List.take_take, Nat.min_eq_left (Nat.le_succ j)]
              simpa [linkMsg, h3] using h1
          · simp [isFreshForgery, hvf, hun]
  -- the first link was never stamped, by the freshness condition
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀, P.head? = some τ₀ := Option.isSome_iff_exists.1
    (by cases hP0 : P.head? <;> simp_all)
  have hpos : 0 < P.length := List.length_pos_of_ne_nil (by rintro rfl; simp at hτ₀)
  have h0 : P[0] = τ₀ := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at hτ₀
    exact Option.some.inj hτ₀
  have ht0 : τ₀.time = t := by simpa [hτ₀] using hhead
  refine key (P.length - 1) 0 hpos (by omega) fun hmem => hfresh _ hmem ?_
  simp [linkMsg, h0, ht0]

end Renewal

end LeanRecords
