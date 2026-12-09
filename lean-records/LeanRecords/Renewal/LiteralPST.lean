/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import LeanRecords.Renewal.HashNonVacuity

/-!
# The literal PST verifier: the hash-renewal bound fails without the token-time check

Paper 2, §5 (Definition `def:hrenew` and the paragraph before Theorem `thm:hash-renew`). The
hashed verifier of `Renewal/HashModel.lean` (`HLinkOK`) checks, for each link `j`, beyond the
verifier of Geihs, Demirel and Buchmann (PST 2016, Construction 1), that the token's own time is
before the hash policy of its hash: `P[j].time < hpol P[j].alg`. This file mechanises the attack
that motivates that check.

* **The literal verifier** `HLinkOKLit` / `HChainOKLit` is `HLinkOK` / `HChainOK` without the
  check `P[j].time < hpol P[j].alg`: each link need only be valid when the next one is made
  (`hLinkOK_iff_lit`). `HWinsLit`, `hexperimentLit` and `hadvantageLit` are the game with this
  verifier; it is at least as easy to win as the game with the check
  (`hadvantage_le_hadvantageLit`).
* **The attack** (`hrenewForge`). With a forged service-`i` signature on `(t₀, h, H_h(d, []))`
  for a future time `t₀`, the adversary moves the clock to `t₁ ≤ t₀`, has service `i'` renew the
  forged token under a hash `h'` at `t₁`, moves the clock to `t₀`, and asks service `i` to stamp
  a payload `x` under `h` (in the attack, a second preimage of `(d, [])`, so that service `i`
  signs exactly the forged message). It outputs the two-link chain claiming that `d` existed at
  `t₀`.
* **It wins the literal game with probability `1`** (`hadvantageLit_renewForge_eq_one`) under the
  stated timing conditions, a forgery for the one message, perfect completeness of service `i'`,
  and `x ≠ (d, [])`; **it loses the game with the check** whenever `hpol h ≤ t₀`
  (`hadvantage_renewForge_eq_zero`).
* **The bound of `thm:hash-renew` fails for the literal verifier, for its reductions `B'_i`, `C_h`**
  (`exists_literal_verifier_counterexample`, `not_hadvantageLit_le`). In an instance with one
  service (perfectly complete scheme), two hashes, conservative policies `pol = brk` and
  `hpol = hbrk`, the attacking adversary wins the literal game with probability `1` (and the game
  with the check with probability `0`), while the reductions of `hadvantage_le` all have advantage
  `0`: `B_0` sees the forged message signed by the end of its run (the stamp at `t₀ < brk 0`), so
  the forgery is not fresh; the collision finder of hash `0` is cut at `hbrk 0 ≤ t₀`, before the
  second preimage is stamped; and hash `1` separates every pair its finder sees. The scheme is
  forgeable by anyone and hash `0` is constant: a toy instance, as in
  `exists_late_hash_policy_counterexample`.

## Main definitions

* `LeanRecords.Renewal.Hashed.HLinkOKLit`, `HChainOKLit`, `HWinsLit`, `hexperimentLit`,
  `hadvantageLit`: the hashed game with the literal (PST) verifier.
* `LeanRecords.Renewal.Hashed.forgedToken`, `hrenewForge`: the attack.

## Main statements

* `LeanRecords.Renewal.Hashed.hLinkOK_iff_lit`, `hadvantage_le_hadvantageLit`.
* `LeanRecords.Renewal.Hashed.hadvantageLit_renewForge_eq_one`,
  `hadvantage_renewForge_eq_zero`.
* `LeanRecords.Renewal.Hashed.exists_literal_verifier_counterexample`, `not_hadvantageLit_le`.
-/

open OracleSpec OracleComp ENNReal CollisionResistance

namespace LeanRecords

namespace Renewal

namespace Hashed

variable {n m : ℕ} {D PK SK S K Dg : Type}

/-! ### The literal verifier -/

/-- Link `j` is valid for the **literal** (PST 2016) verifier: as `HLinkOK`, without the check that
the token's own time is before the hash policy of its hash. Its digest is the hash of
`(d, P.take j)` under its hash, its signature verifies on `(time, alg, digest)`, and the next
link's time (or `tver`) lies in its service's trusted window `[start, pol)` and is strictly before
the hash policy of its hash. -/
def HLinkOKLit (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ) (hpol : Fin m → ℕ)
    (pks : Fin n → PK) (hks : Fin m → K) (tver : ℕ) (d : D) (P : List (HToken n m Dg S)) (j : ℕ)
    (hj : j < P.length) : Prop :=
  P[j].digest = E.H hks P[j].alg (d, P.take j) ∧
    (E.sch P[j].svc).vf (pks P[j].svc) (P[j].time, P[j].alg, P[j].digest) P[j].sig = true ∧
    E.start P[j].svc ≤ hnextTime P tver j ∧ hnextTime P tver j < pol P[j].svc ∧
    hnextTime P tver j < hpol P[j].alg

instance [DecidableEq Dg] (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ) (hpol : Fin m → ℕ)
    (pks : Fin n → PK) (hks : Fin m → K) (tver : ℕ) (d : D) (P : List (HToken n m Dg S)) (j : ℕ)
    (hj : j < P.length) : Decidable (HLinkOKLit E pol hpol pks hks tver d P j hj) := by
  unfold HLinkOKLit; infer_instance

/-- The hashed verifier's link check is the literal one plus the token-time check. -/
lemma hLinkOK_iff_lit (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ) (hpol : Fin m → ℕ)
    (pks : Fin n → PK) (hks : Fin m → K) (tver : ℕ) (d : D) (P : List (HToken n m Dg S)) (j : ℕ)
    (hj : j < P.length) :
    HLinkOK E pol hpol pks hks tver d P j hj ↔
      HLinkOKLit E pol hpol pks hks tver d P j hj ∧ P[j].time < hpol P[j].alg := by
  simp only [HLinkOK, HLinkOKLit, and_assoc]

/-- **The literal verifier** (PST 2016 Construction 1 with the policies `pol` and `hpol`): the
chain's first link carries time `t`, and every link is valid for the literal link check. -/
def HChainOKLit (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ) (hpol : Fin m → ℕ)
    (pks : Fin n → PK) (hks : Fin m → K) (tver : ℕ) (d : D) (t : ℕ)
    (P : List (HToken n m Dg S)) : Prop :=
  P.head?.map HToken.time = some t ∧
    ∀ (j : ℕ) (hj : j < P.length), HLinkOKLit E pol hpol pks hks tver d P j hj

instance [DecidableEq Dg] (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ) (hpol : Fin m → ℕ)
    (pks : Fin n → PK) (hks : Fin m → K) (tver : ℕ) (d : D) (t : ℕ) (P : List (HToken n m Dg S)) :
    Decidable (HChainOKLit E pol hpol pks hks tver d t P) := by
  unfold HChainOKLit; infer_instance

/-- The win condition with the literal verifier (otherwise as `HWins`). -/
def HWinsLit [DecidableEq D] [DecidableEq Dg] [DecidableEq S] (E : HEnv n m D PK SK S K Dg)
    (pol : Fin n → ℕ) (hpol : Fin m → ℕ) (pks : Fin n → PK) (hks : Fin m → K) (tver : ℕ)
    (out : D × ℕ × List (HToken n m Dg S)) (st : HState n m D Dg S) : Prop :=
  st.now ≤ tver ∧ HChainOKLit E pol hpol pks hks tver out.1 out.2.1 out.2.2 ∧
    ∀ e ∈ st.log, ¬ (e.2.1 = out.2.1 ∧ e.2.2.2 = (out.1, []))

instance [DecidableEq D] [DecidableEq Dg] [DecidableEq S] (E : HEnv n m D PK SK S K Dg)
    (pol : Fin n → ℕ) (hpol : Fin m → ℕ) (pks : Fin n → PK) (hks : Fin m → K) (tver : ℕ)
    (out : D × ℕ × List (HToken n m Dg S)) (st : HState n m D Dg S) :
    Decidable (HWinsLit E pol hpol pks hks tver out st) := by
  unfold HWinsLit; infer_instance

/-- The hashed renewal game with the literal verifier (otherwise as `hexperiment`). -/
def hexperimentLit [DecidableEq D] [DecidableEq Dg] [DecidableEq S]
    (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ) (hpol : Fin m → ℕ) (A : HAdversary E)
    (tver : ℕ) : ProbComp Bool := do
  let ks ← skeygen E
  let hks ← hkeygen E
  let z ← (simulateQ (hgameImpl E ks hks) (A.main (pubs ks) hks)).run HState.init
  return decide (HWinsLit E pol hpol (pubs ks) hks tver z.1 z.2)

/-- The advantage in the hashed game with the literal verifier. -/
noncomputable def hadvantageLit [DecidableEq D] [DecidableEq Dg] [DecidableEq S]
    (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ) (hpol : Fin m → ℕ) (A : HAdversary E)
    (tver : ℕ) : ℝ≥0∞ :=
  𝒟[hexperimentLit E pol hpol A tver] {true}

lemma hChainOK_lit {E : HEnv n m D PK SK S K Dg} {pol : Fin n → ℕ} {hpol : Fin m → ℕ}
    {pks : Fin n → PK} {hks : Fin m → K} {tver : ℕ} {d : D} {t : ℕ} {P : List (HToken n m Dg S)}
    (h : HChainOK E pol hpol pks hks tver d t P) : HChainOKLit E pol hpol pks hks tver d t P :=
  ⟨h.1, fun j hj => ((hLinkOK_iff_lit E pol hpol pks hks tver d P j hj).1 (h.2 j hj)).1⟩

lemma hWins_lit [DecidableEq D] [DecidableEq Dg] [DecidableEq S] {E : HEnv n m D PK SK S K Dg}
    {pol : Fin n → ℕ} {hpol : Fin m → ℕ} {pks : Fin n → PK} {hks : Fin m → K} {tver : ℕ}
    {out : D × ℕ × List (HToken n m Dg S)} {st : HState n m D Dg S}
    (h : HWins E pol hpol pks hks tver out st) : HWinsLit E pol hpol pks hks tver out st :=
  ⟨h.1, hChainOK_lit h.2.1, h.2.2⟩

/-- The literal verifier accepts at least as much: every adversary's advantage in the game with
the literal verifier is at least its advantage in the game of `Renewal/HashModel.lean`. -/
theorem hadvantage_le_hadvantageLit [DecidableEq D] [DecidableEq Dg] [DecidableEq S]
    (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ) (hpol : Fin m → ℕ) (A : HAdversary E)
    (tver : ℕ) : hadvantage E pol hpol A tver ≤ hadvantageLit E pol hpol A tver := by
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
  have h1 : hadvantageLit E pol hpol A tver =
      prEvent ((fun x => HWinsLit E pol hpol (pubs x.1) x.2.1 tver x.2.2.1 x.2.2.2) <$> mx) := by
    rw [prEvent_eq_evalDist_decide]
    simp [hadvantageLit, hexperimentLit, mx]
  rw [h0, h1]
  exact prEvent_mono _ _ _ fun x hx => hWins_lit hx

/-! ### The attack -/

/-- The forged token: service `i`, time `t₀`, hash `h`, the digest `H_h(d, [])` and the forged
signature `f pk_i k_h`. -/
def forgedToken (E : HEnv n m D PK SK S K Dg) (pks : Fin n → PK) (hks : Fin m → K) (i : Fin n)
    (h : Fin m) (d : D) (t₀ : ℕ) (f : PK → K → S) : HToken n m Dg S :=
  ⟨i, t₀, h, E.H hks h (d, []), f (pks i) (hks h)⟩

/-- **The renewed-forgery adversary** (paper 2, §5, before `thm:hash-renew`). Given a forgery `f`
of service `i`'s signature on `(t₀, h, H_h(d, []))` (as a function of `pk_i` and of `h`'s key) and
a payload `x` (a function of `h`'s key), it moves the clock to `t₁`, asks service `i'` to renew
the forged token under hash `h'`, moves the clock to `t₀`, asks service `i` to stamp `x` under
`h`, and outputs the two-link chain claiming that `d` existed at `t₀` (the one-link chain of the
forged token if the renewal is refused). -/
def hrenewForge (E : HEnv n m D PK SK S K Dg) (i i' : Fin n) (h h' : Fin m) (d : D) (t₀ t₁ : ℕ)
    (f : PK → K → S) (x : K → HPayload n m D Dg S) : HAdversary E where
  main pks hks := do
    hclockQ t₁
    let r ← hstampQ i' h' (d, [forgedToken E pks hks i h d t₀ f])
    hclockQ t₀
    let _ ← hstampQ i h (x (hks h))
    match r with
    | some (t, σ) => return (d, t₀, [forgedToken E pks hks i h d t₀ f,
        ⟨i', t, h', E.H hks h' (d, [forgedToken E pks hks i h d t₀ f]), σ⟩])
    | none => return (d, t₀, [forgedToken E pks hks i h d t₀ f])

/-- **Paper 2, §5 (the attack before `thm:hash-renew`): the attack wins the literal game.** Let
the forged token (service `i`, hash `h`, time `t₀`)
be valid for the literal verifier at the renewal time `t₁ ≤ t₀` (`start i ≤ t₁ < pol i`,
`t₁ < hpol h`), let service `i'` be able to stamp at `t₁` (`start i' ≤ t₁ < brk i'`) with a
perfectly complete scheme, and let the renewal be valid at `tver ≥ t₀` (`tver < pol i'`,
`tver < hpol h'`). If `f` forges service `i`'s signature on `(t₀, h, H_h(d, []))` under every key
pair and every key of `h` that key generation can output, and `x k ≠ (d, [])` for every such key
`k`, then `hrenewForge` wins the game with the literal verifier at `tver` with probability `1`.
Nothing is assumed of `t₀` relative to `hpol h`, `hbrk h` or `brk i`, nor of `H_h(x k)`: these
matter only for the reductions (`exists_literal_verifier_counterexample`). -/
theorem hadvantageLit_renewForge_eq_one [DecidableEq D] [DecidableEq Dg] [DecidableEq S]
    (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ) (hpol : Fin m → ℕ) (i i' : Fin n)
    (h h' : Fin m) (d : D) (t₀ t₁ tver : ℕ) (f : PK → K → S) (x : K → HPayload n m D Dg S)
    (h10 : t₁ ≤ t₀) (h0v : t₀ ≤ tver)
    (hs1 : E.start i ≤ t₁) (hp1 : t₁ < pol i) (hh1 : t₁ < hpol h)
    (hs' : E.start i' ≤ t₁) (hb' : t₁ < E.brk i') (hpv : tver < pol i') (hhv : tver < hpol h')
    (hcomp : (E.sch i').alg.PerfectlyComplete ProbCompRuntime.probComp)
    (hf : ∀ y ∈ support (E.sch i).alg.keygen, ∀ k ∈ support (E.hash h).keygen,
      (E.sch i).vf y.1 (t₀, h, (E.hash h).hash k (d, [])) (f y.1 k) = true)
    (hx : ∀ k ∈ support (E.hash h).keygen, x k ≠ (d, [])) :
    hadvantageLit E pol hpol (hrenewForge E i i' h h' d t₀ t₁ f x) tver = 1 := by
  rw [perfectlyComplete_iff_forall_mem_support] at hcomp
  rw [hadvantageLit, ← prEvent_eq_evalDist_singleton, prEvent_eq_one_iff]
  intro b hb
  simp only [hexperimentLit, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨ks, hks', hks, hhks, z, hz, rfl⟩ := hb
  have hki := mem_support_sampleAll _ ks hks' i
  have hki' := mem_support_sampleAll _ ks hks' i'
  have hkh := mem_support_sampleAll _ hks hhks h
  have hvf0 := hf _ hki _ hkh
  have hxne := hx _ hkh
  simp only [hrenewForge, simulateQ_bind, StateT.run_bind, run_hclockQ, pure_bind, run_hstampQ,
    HState.init, Nat.zero_max, hs', hb', and_self, ite_true, bind_map_left,
    mem_support_bind_iff, List.nil_append, max_eq_right h10] at hz
  obtain ⟨σ, hσ, hz⟩ := hz
  have hvf1 := hcomp _ _ hki' _ _ hσ
  simp only [(E.sch i').verify_eq, support_pure, Set.mem_singleton_iff, forall_eq] at hvf1
  obtain ⟨y, hy, hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  -- the final state: clock `t₀`, and every logged stamp is the renewal or the stamp of `x`
  have hy2 : y.2.now = t₀ ∧ ∀ e ∈ y.2.log,
      e = (i', t₁, h', d, [forgedToken E (pubs ks) hks i h d t₀ f]) ∨
        e = (i, t₀, h, x (hks h)) := by
    split_ifs at hy
    · simp only [support_map, Set.mem_image] at hy
      obtain ⟨σ', -, rfl⟩ := hy
      refine ⟨rfl, fun e he => ?_⟩
      simpa using he
    · simp only [support_pure, Set.mem_singleton_iff] at hy
      subst hy
      refine ⟨rfl, fun e he => ?_⟩
      simp only [List.mem_singleton] at he
      exact Or.inl he
  obtain ⟨hnow, hlog⟩ := hy2
  simp only [decide_eq_true_eq]
  refine ⟨hnow ▸ h0v, ⟨by simp [forgedToken], fun j hj => ?_⟩, fun e he => ?_⟩
  · simp only [List.length_cons, List.length_nil] at hj
    rcases j with _ | _ | j
    · refine ⟨by simp [forgedToken], ?_, ?_, ?_, ?_⟩
      · simpa [forgedToken, pubs, HEnv.H] using hvf0
      · simpa [hnextTime, forgedToken] using hs1
      · simpa [hnextTime, forgedToken] using hp1
      · simpa [hnextTime, forgedToken] using hh1
    · refine ⟨by simp, ?_, ?_, ?_, ?_⟩
      · simpa [pubs] using hvf1
      · simpa [hnextTime] using hs'.trans (h10.trans h0v)
      · simpa [hnextTime] using hpv
      · simpa [hnextTime] using hhv
    · omega
  · rcases hlog e he with rfl | rfl
    · simp
    · simpa using hxne

/-- Every output of the attack starts with the forged token. -/
lemma hrenewForge_head (E : HEnv n m D PK SK S K Dg) (i i' : Fin n) (h h' : Fin m) (d : D)
    (t₀ t₁ : ℕ) (f : PK → K → S) (x : K → HPayload n m D Dg S) (ks : Fin n → PK × SK)
    (hks : Fin m → K) (z)
    (hz : z ∈ support ((simulateQ (hgameImpl E ks hks)
      ((hrenewForge E i i' h h' d t₀ t₁ f x).main (pubs ks) hks)).run HState.init)) :
    z.1.2.2.head? = some (forgedToken E (pubs ks) hks i h d t₀ f) := by
  simp only [hrenewForge, simulateQ_bind, StateT.run_bind, run_hclockQ, pure_bind, run_hstampQ,
    mem_support_bind_iff] at hz
  obtain ⟨y, -, y', -, hz⟩ := hz
  rcases y with ⟨_ | ⟨t, σ⟩, s⟩ <;>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz <;>
    subst hz <;> rfl

/-- **Paper 2, §5 (the attack before `thm:hash-renew`): the token-time check defeats the
attack.** In the game with the check (`hadvantage`, the
game of `thm:hash-renew`), `hrenewForge` has advantage `0` whenever the forged token's time is no
earlier than the hash policy of its hash (`hpol h ≤ t₀`), for every `tver`: the verifier rejects
its first link. -/
theorem hadvantage_renewForge_eq_zero [DecidableEq D] [DecidableEq Dg] [DecidableEq S]
    (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ) (hpol : Fin m → ℕ) (i i' : Fin n)
    (h h' : Fin m) (d : D) (t₀ t₁ tver : ℕ) (f : PK → K → S) (x : K → HPayload n m D Dg S)
    (hlate : hpol h ≤ t₀) :
    hadvantage E pol hpol (hrenewForge E i i' h h' d t₀ t₁ f x) tver = 0 := by
  rw [hadvantage, ← prEvent_eq_evalDist_singleton]
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun b hb => ?_
  simp only [hexperiment, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨ks, -, hks, -, z, hz, rfl⟩ := hb
  have hhead := hrenewForge_head E i i' h h' d t₀ t₁ f x ks hks z hz
  simp only [decide_eq_true_eq]
  rintro ⟨-, ⟨-, hP⟩, -⟩
  have h0 : 0 < z.1.2.2.length := by
    cases hPe : z.1.2.2 with
    | nil => rw [hPe] at hhead; simp at hhead
    | cons τ rest => simp
  have hz0 : z.1.2.2[0] = forgedToken E (pubs ks) hks i h d t₀ f := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at hhead
    exact Option.some.inj hhead
  have htime := (hP 0 h0).2.2.2.2.2
  rw [hz0] at htime
  simp only [forgedToken] at htime
  omega

/-! ### The bound fails for the literal verifier -/

namespace LitToy

/-- A toy scheme on the messages of a one-service, two-hash game with digests `Bool`: trivial
keys, `sign` returns `true`, and a signature verifies iff it is `true`. It is perfectly complete
(and forgeable by anyone), and the reductions' default signature `false` never verifies. -/
def sig : DetSig (HMsg 2 Bool) Unit Unit Bool where
  alg := { keygen := pure ((), ()), sign := fun _ _ _ => pure true, verify := fun _ _ σ => pure σ }
  vf _ _ σ := σ
  verify_eq _ _ _ := rfl

/-- One service with window `[0, 10)`; data `Bool`, digests `Bool`, trivial hash keys. Hash `0`
is constant (`false`) with break time `2`; hash `1` tells whether the payload's chain is empty,
with break time `10`. -/
def env : HEnv 1 2 Bool Unit Unit Bool Unit Bool where
  sch _ := sig
  start _ := 0
  brk _ := 10
  hash h := { keygen := pure (), hash := fun _ x => decide (h = 1) && x.2.isEmpty }
  hbrk h := if h = 0 then 2 else 10

lemma sig_complete : sig.alg.PerfectlyComplete ProbCompRuntime.probComp :=
  (perfectlyComplete_iff_forall_mem_support _).2 fun _ _ _ _ σ hσ v hv => by
    simp only [sig, support_pure, Set.mem_singleton_iff] at hσ hv
    rw [hv, hσ]

/-- The conservative signature policy `pol = brk`. -/
def pol : Fin 1 → ℕ := fun _ => 10

/-- The conservative hash policy `hpol = hbrk`. -/
def hpol : Fin 2 → ℕ := fun h => if h = 0 then 2 else 10

/-- The attack in the toy: the forged token of service `0` under hash `0` at time `t₀ = 3`
(signature `true`) is renewed by service `0` under hash `1` at time `t₁ = 1 < 2 = hbrk 0`; at time
`3` service `0` stamps `(false, [])` under hash `0`, a second preimage of `(true, [])`. -/
def forge : HAdversary env :=
  hrenewForge env 0 0 0 1 true 3 1 (fun _ _ => true) (fun _ => (false, []))

lemma skeygen_env : skeygen env = pure (fun _ => ((), ())) := by
  simp only [skeygen, sampleAll, env, sig, pure_bind]

lemma hkeygen_env : hkeygen env = pure (fun _ => ()) := by
  simp only [hkeygen, sampleAll, env, pure_bind]

/-- The forged token in the toy. -/
abbrev tok0 : HToken 1 2 Bool Bool := ⟨0, 3, 0, false, true⟩

/-- The attack's run in the toy: the renewal is answered at time `1` and the stamp of
`(false, [])` at time `3`; the output claims that `true` existed at time `3`. -/
lemma run_forge (ks : Fin 1 → Unit × Unit) (hks : Fin 2 → Unit) :
    (simulateQ (hgameImpl env ks hks) (forge.main (pubs ks) hks)).run HState.init =
      pure ((true, 3, [tok0, ⟨0, 1, 1, false, true⟩]),
        ⟨3, [(0, 1, 1, (true, [tok0])), (0, 3, 0, (false, []))]⟩) := by
  simp only [forge, hrenewForge, hstampQ, hclockQ, simulateQ_bind, simulateQ_spec_query,
    StateT.run_bind]
  rfl

lemma run_flat_forge (ks : Fin 1 → Unit × Unit) (hks : Fin 2 → Unit) (pk sk : Unit) :
    (simulateQ (hflatImpl env 0 ks hks pk sk)
      (cutWhen (hstopAt (env.brk 0)) (forge.main (Function.update (pubs ks) 0 pk) hks))).run
      (HState.init, []) = pure (some (true, 3, [tok0, ⟨0, 1, 1, false, true⟩]),
        (⟨3, [(0, 1, 1, (true, [tok0])), (0, 3, 0, (false, []))]⟩,
          [⟨(1, 1, false), true⟩, ⟨(3, 0, false), true⟩])) :=
  rfl

lemma heufOut_forge :
    heufOut env (fun _ => ()) 0 ()
      ⟨3, [(0, 1, 1, (true, [tok0])), (0, 3, 0, (false, []))]⟩
      (some (true, 3, [tok0, ⟨0, 1, 1, false, true⟩])) = default := by
  decide

/-- `B_0`'s EUF-CMA experiment returns `false`: by the end of its (uncut) run, service `0` has
signed both messages of the chain (the forged one through the stamp of `(false, [])` at time `3`),
so it finds no fresh forgery and outputs the default pair, whose signature does not verify. -/
lemma exp_euf_forge : SignatureAlg.unforgeableExperiment (hreduction env 0 forge) = pure false := by
  simp only [SignatureAlg.unforgeableExperiment, hrunWithSigningOracle_reduction, skeygen_env,
    hkeygen_env, pure_bind, run_flat_forge, map_pure]
  simp only [show (env.sch 0).alg.keygen = pure ((), ()) from rfl, pure_bind]
  rw [heufOut_forge]
  simp only [show (env.sch 0).alg.verify = fun _ _ σ => (pure σ : ProbComp Bool) from rfl,
    pure_bind, show (default : HMsg 2 Bool × Bool).2 = false from rfl, Bool.and_false]

/-- `C_0`'s experiment returns `false`: it is cut at `hbrk 0 = 2`, when only the renewal (under
hash `1`) has been stamped, so it has no collision candidate for hash `0`. -/
lemma exp_cr0_forge : keyedCRExperiment (env.hash 0) (hcrReduction env 0 forge) = pure false :=
  rfl

/-- `C_1`'s experiment returns `false`: hash `1` separates the payloads it sees. -/
lemma exp_cr1_forge : keyedCRExperiment (env.hash 1) (hcrReduction env 1 forge) = pure false :=
  rfl

/-- In the toy, `B_0` has EUF-CMA advantage `0`. -/
theorem forge_euf_zero :
    (env.sch 0).alg.unforgeableAdvantage ProbCompRuntime.probComp (hreduction env 0 forge) = 0 := by
  rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.probComp_evalDist, exp_euf_forge]
  simp

/-- In the toy, both collision finders have advantage `0`. -/
theorem forge_cr_zero (h : Fin 2) :
    keyedCRAdvantage (env.hash h) (hcrReduction env h forge) = 0 := by
  fin_cases h
  · rw [keyedCRAdvantage, show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, exp_cr0_forge]
    simp
  · rw [keyedCRAdvantage, show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, exp_cr1_forge]
    simp

/-- With the literal verifier, the attack wins with probability `1` at `tver = 3`. -/
theorem forge_lit_wins : hadvantageLit env pol hpol forge 3 = 1 :=
  hadvantageLit_renewForge_eq_one env pol hpol 0 0 0 1 true 3 1 3 (fun _ _ => true)
    (fun _ => (false, [])) (by decide) le_rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) sig_complete (fun _ _ _ _ => rfl) (fun _ _ => by simp)

/-- With the token-time check (the verifier of `thm:hash-renew`), the attack loses. -/
theorem forge_full_loses : hadvantage env pol hpol forge 3 = 0 :=
  hadvantage_renewForge_eq_zero env pol hpol 0 0 0 1 true 3 1 3 (fun _ _ => true)
    (fun _ => (false, [])) (by decide)

end LitToy

/-- **Paper 2, §5, before Theorem `thm:hash-renew`: the bound fails for the literal verifier.**
Without the check that each token's own time is before its hash policy (`HChainOKLit`, the verifier
of PST 2016), the conclusion of `hadvantage_le` (`thm:hash-renew`) fails for its reductions `B'_i`
(`hreduction`) and `C_h` (`hcrReduction`), even under conservative policies. There are an
environment with one service, whose scheme is perfectly complete, and two hashes, policies with
`pol ≤ brk` and `hpol ≤ hbrk`, an adversary and a time `tver` for which the advantage with the
literal verifier is `1`, the right-hand side of the bound is `0`, and the advantage with the check
is `0`. The witness adversary is `hrenewForge`: it renews a forged service-`0` token for time
`t₀` under hash `1` at a time `t₁ < hbrk 0`, and at `t₀`, with `hbrk 0 ≤ t₀ < brk 0`, has service
`0` stamp a second preimage `x` of `(d, [])` under hash `0`, which signs the forged message. -/
theorem exists_literal_verifier_counterexample :
    ∃ (E : HEnv 1 2 Bool Unit Unit Bool Unit Bool) (pol : Fin 1 → ℕ) (hpol : Fin 2 → ℕ)
      (A : HAdversary E) (tver : ℕ),
      (∀ i, pol i ≤ E.brk i) ∧ (∀ h, hpol h ≤ E.hbrk h) ∧
      (∀ i, (E.sch i).alg.PerfectlyComplete ProbCompRuntime.probComp) ∧
      hadvantageLit E pol hpol A tver = 1 ∧
      (∑ i ∈ Finset.univ.filter (fun i => E.start i ≤ tver),
        (E.sch i).alg.unforgeableAdvantage ProbCompRuntime.probComp (hreduction E i A)) +
        ∑ h, keyedCRAdvantage (E.hash h) (hcrReduction E h A) = 0 ∧
      hadvantage E pol hpol A tver = 0 ∧
      ∃ (d : Bool) (t₀ t₁ : ℕ) (f : Unit → Unit → Bool) (x : Unit → HPayload 1 2 Bool Bool Bool),
        A = hrenewForge E 0 0 0 1 d t₀ t₁ f x ∧ t₁ < E.hbrk 0 ∧ E.hbrk 0 ≤ t₀ ∧ t₀ < E.brk 0 ∧
        ∀ k, x k ≠ (d, []) ∧ (E.hash 0).hash k (x k) = (E.hash 0).hash k (d, []) := by
  refine ⟨LitToy.env, LitToy.pol, LitToy.hpol, LitToy.forge, 3, fun _ => le_rfl,
    fun h => le_rfl, fun _ => LitToy.sig_complete, LitToy.forge_lit_wins, ?_,
    LitToy.forge_full_loses, true, 3, 1, fun _ _ => true, fun _ => (false, []), rfl, by decide,
    by decide, by decide, fun _ => ⟨by simp, rfl⟩⟩
  have h1 : ∀ i : Fin 1, (LitToy.env.sch i).alg.unforgeableAdvantage ProbCompRuntime.probComp
      (hreduction LitToy.env i LitToy.forge) = 0 := fun i => by
    fin_cases i; exact LitToy.forge_euf_zero
  simp [h1, LitToy.forge_cr_zero]

/-- **Paper 2, §5: the literal-verifier version of `thm:hash-renew`, with its reductions `B'_i`, `C_h`,
is false.** (In the toy instance the scheme is forgeable by anyone, so this shows that these
reductions fail without the check, not that the literal verifier is insecure.) The bound of
`hadvantage_le`, with the hashed game's verifier replaced by the literal one (`hadvantageLit`), does
not hold for all environments, conservative policies, adversaries and verification times, already
for one service, two hashes and the types of `exists_literal_verifier_counterexample`. -/
theorem not_hadvantageLit_le :
    ¬ ∀ (E : HEnv 1 2 Bool Unit Unit Bool Unit Bool) (pol : Fin 1 → ℕ) (hpol : Fin 2 → ℕ),
      (∀ i, pol i ≤ E.brk i) → (∀ h, hpol h ≤ E.hbrk h) → ∀ (A : HAdversary E) (tver : ℕ),
        hadvantageLit E pol hpol A tver ≤
          (∑ i ∈ Finset.univ.filter (fun i => E.start i ≤ tver),
            (E.sch i).alg.unforgeableAdvantage ProbCompRuntime.probComp (hreduction E i A)) +
          ∑ h, keyedCRAdvantage (E.hash h) (hcrReduction E h A) := by
  intro hall
  obtain ⟨E, pol, hpol, A, tver, h1, h2, -, hlit, hsum, -⟩ := exists_literal_verifier_counterexample
  have := hall E pol hpol h1 h2 A tver
  rw [hlit, hsum] at this
  exact absurd this (by simp)

end Hashed

end Renewal

end LeanRecords
