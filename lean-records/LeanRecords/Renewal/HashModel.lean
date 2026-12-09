/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import LeanRecords.Renewal.Reduction

/-!
# Renewal chains with hash renewal: the model (paper 2, result 3, part R3b)

The R3a model (`Renewal/Model.lean`) with hashing, as in spec §4.6 and the hash renewal of Geihs,
Demirel and Buchmann (PST 2016, Construction 1: Prolong re-hashes `(d, P)` under a fresh hash), in
the standard model with keyed collision resistance. This is a TS-LTIS / PST-style renewal chain,
**not** RFC 4998 hash-tree renewal over digests (archive timestamp chains and sequences), which is
not mechanised.

* There are `m` hash functions, indexed by `Fin m`. Hash `h` is a keyed family `hash h` on payloads
  with a break time `hbrk h` (`c_h`). All hash keys are sampled at the start and given to the
  adversary (with all public keys).
* A token carries its service, time, hash identifier `alg`, digest and signature. Service `i`
  signs the message `(time, alg, digest)`.
* `stamp (i, h, x)` in service `i`'s window signs `(now, h, H_h(x))` and logs `(i, now, h, x)`.
* **Deviation D8: the stamp request carries the preimage `x`**, and the service computes the
  digest itself, so the requester commits at stamping time to what it hashes. RFC 3161
  time-stamping authorities, and the `Timestamp(i, H, h)` oracle of PST 2016, receive **only a
  digest**. Digest-only requests are **not covered**: nothing here bounds an adversary that has a
  digest stamped and finds a matching preimage later. That needs a random-oracle argument (PST
  2016) or preimage awareness (Buldas, Geihs and Buchmann, ProvSec 2017), not mechanised here.
  "Existence" of `d` at `t` means datedness relative to the services' logs of submitted payloads,
  not the adversary's knowledge of `d`.
* **The verifier** checks, for each link `j`: its digest is `H_alg(d, P.take j)`; its signature
  verifies on `(time, alg, digest)`; the next link's time (or `tver` after the last link) lies in
  its service's trusted window `[start, pol)` and is strictly before the **hash policy**
  `hpol alg` (PST: the hash and the signature were valid when the next link was made); and the
  token's own time is strictly before `hpol alg` (the hash was trusted when the token was made).
  The security theorem assumes `pol ≤ brk` and `hpol ≤ hbrk`.
* **The last check is one more than PST's Verify**, and link times need not be ordered. Without it
  the bound fails for the reductions of `Renewal/HashMain.lean`, which judge a forgery's freshness
  at the end of their run: an adversary able to forge service `i`'s signature on
  `(t₀, h, H_h(d, []))` for a time `t₀ ≥ c_h` could have that token renewed under another hash at
  an earlier time `t₁ < c_h`, and at `t₀` have service `i` sign the same message for a payload
  `x ≠ (d, [])` with `H_h(x) = H_h(d, [])` found after `c_h`. The forgery shown at `t₁` is then no
  longer fresh at the end of `B_i`'s run, and the collision is made after `c_h`, out of `C_h`'s
  sight.
  This attack is mechanised in `Renewal/LiteralPST.lean` (`exists_literal_verifier_counterexample`,
  `not_hadvantageLit_le`).
* No hash-break oracle: in the standard model there is nothing to hand over, and the adversary is
  unbounded anyway; only the cut keeps post-break computation out of the collision finder.
* Classical adversaries, no running times (as in `Renewal/Model.lean`).

All other modelling choices and deviations are those of `Renewal/Model.lean`.

## Main definitions

* `LeanRecords.Renewal.Hashed.HToken`, `HPayload`, `HMsg`, `HEnv`, `HState`, `henvGen`,
  `hgameImpl`, `HChainOK`, `HWins`, `hexperiment`, `hadvantage`: the hashed game.
* `LeanRecords.Renewal.Hashed.EUFVisible`, `CRVisible`: the two bad events.

## Main statements

* `LeanRecords.Renewal.Hashed.exists_bad_of_wins`: a win under conservative policies, with every
  logged stamp no later than the clock, contains a fresh signature forgery of a service that
  started by `tver`, visible before its break time, or a collision of some hash, between a payload
  stamped before the hash's break time and a payload visible before it.
-/

open OracleSpec OracleComp ENNReal CollisionResistance

namespace LeanRecords

namespace Renewal

namespace Hashed

/-! ## Tokens, payloads, messages, services -/

/-- A hashed timestamp token: service, time, hash identifier, digest and signature. -/
structure HToken (n m : ℕ) (Dg S : Type) where
  /-- The issuing service. -/
  svc : Fin n
  /-- The time the token certifies. -/
  time : ℕ
  /-- The hash function used. -/
  alg : Fin m
  /-- The digest of the stamped payload. -/
  digest : Dg
  /-- The service's signature on `(time, alg, digest)`. -/
  sig : S
  deriving DecidableEq

/-- A stamp payload: a datum and the evidence chain so far. -/
abbrev HPayload (n m : ℕ) (D Dg S : Type) : Type := D × List (HToken n m Dg S)

/-- What a service signs: the time, the hash identifier and the digest. -/
abbrev HMsg (m : ℕ) (Dg : Type) : Type := ℕ × Fin m × Dg

/-- The services and hash functions of the environment. -/
structure HEnv (n m : ℕ) (D PK SK S K Dg : Type) where
  /-- The signature scheme of each service. -/
  sch : Fin n → DetSig (HMsg m Dg) PK SK S
  /-- The start time of each service. -/
  start : Fin n → ℕ
  /-- The break time of each service. -/
  brk : Fin n → ℕ
  /-- The keyed hash family of each hash identifier. -/
  hash : Fin m → KeyedHashFamily K (HPayload n m D Dg S) Dg
  /-- The break time `c_h` of each hash function. -/
  hbrk : Fin m → ℕ

variable {n m : ℕ} {D PK SK S K Dg : Type}

/-- `H_h` under the key vector `hks`. -/
def HEnv.H (E : HEnv n m D PK SK S K Dg) (hks : Fin m → K) (h : Fin m) :
    HPayload n m D Dg S → Dg :=
  (E.hash h).hash (hks h)

/-! ## Oracles and the environment -/

/-- The hashed stamp oracle: `stamp (i, h, x)` asks service `i` to stamp `x` under hash `h`. -/
abbrev hstampSpec (n m : ℕ) (D Dg S : Type) : OracleSpec (Fin n × Fin m × HPayload n m D Dg S) :=
  (Fin n × Fin m × HPayload n m D Dg S) →ₒ Option (ℕ × S)

/-- The adversary's oracles in the hashed game: coins, clock, hashed stamps, breaks. -/
abbrev hadvSpec (n m : ℕ) (D Dg SK S : Type) :=
  unifSpec + (clockSpec + hstampSpec n m D Dg S + breakSpec n SK)

/-- The query inputs of the hashed game (independent of the secret-key type). -/
abbrev HAdvDom (n m : ℕ) (D Dg S : Type) : Type :=
  ℕ ⊕ ((ℕ ⊕ (Fin n × Fin m × HPayload n m D Dg S)) ⊕ Fin n)

/-- The game state: the clock and the log of answered stamps `(service, time, hash, payload)`. -/
structure HState (n m : ℕ) (D Dg S : Type) where
  /-- The current time. -/
  now : ℕ
  /-- Every answered stamp request, oldest first. -/
  log : List (Fin n × ℕ × Fin m × HPayload n m D Dg S)

/-- The initial state. -/
def HState.init : HState n m D Dg S := ⟨0, []⟩

/-- The hashed environment's handler, generic in its monad. -/
def henvGen {M : Type → Type} [Monad M] (E : HEnv n m D PK SK S K Dg) (hks : Fin m → K)
    (coin : (k : ℕ) → M (Fin (k + 1))) (signer : Fin n → HMsg m Dg → M S)
    (key : Fin n → Option SK) :
    QueryImpl (hadvSpec n m D Dg SK S) (StateT (HState n m D Dg S) M) where
  toFun
  | .inl k => StateT.mk fun s => (fun u => (u, s)) <$> coin k
  | .inr (.inl (.inl t)) => StateT.mk fun s => pure ((), { s with now := max s.now t })
  | .inr (.inl (.inr (j, h, x))) => StateT.mk fun s =>
      if E.start j ≤ s.now ∧ s.now < E.brk j then
        (fun σ => (some (s.now, σ), { s with log := s.log ++ [(j, s.now, h, x)] })) <$>
          signer j (s.now, h, E.H hks h x)
      else pure (none, s)
  | .inr (.inr j) => StateT.mk fun s => pure (if E.brk j ≤ s.now then key j else none, s)

section henvGen

variable {M : Type → Type} [Monad M] (E : HEnv n m D PK SK S K Dg) (hks : Fin m → K)
  (coin : (k : ℕ) → M (Fin (k + 1))) (signer : Fin n → HMsg m Dg → M S)
  (key : Fin n → Option SK) (s : HState n m D Dg S)

@[simp] lemma henvGen_coin (k : ℕ) :
    (henvGen E hks coin signer key (.inl k)).run s = (fun u => (u, s)) <$> coin k := rfl

@[simp] lemma henvGen_clock (t : ℕ) :
    (henvGen E hks coin signer key (.inr (.inl (.inl t)))).run s =
      pure ((), { s with now := max s.now t }) := rfl

@[simp] lemma henvGen_stamp (j : Fin n) (h : Fin m) (x : HPayload n m D Dg S) :
    (henvGen E hks coin signer key (.inr (.inl (.inr (j, h, x))))).run s =
      if E.start j ≤ s.now ∧ s.now < E.brk j then
        (fun σ => (some (s.now, σ), { s with log := s.log ++ [(j, s.now, h, x)] })) <$>
          signer j (s.now, h, E.H hks h x)
      else pure (none, s) := rfl

@[simp] lemma henvGen_break (j : Fin n) :
    (henvGen E hks coin signer key (.inr (.inr j))).run s =
      pure (if E.brk j ≤ s.now then key j else none, s) := rfl

end henvGen

/-- The honest hashed game environment. -/
def hgameImpl (E : HEnv n m D PK SK S K Dg) (ks : Fin n → PK × SK) (hks : Fin m → K) :
    QueryImpl (hadvSpec n m D Dg SK S) (StateT (HState n m D Dg S) ProbComp) :=
  henvGen E hks (fun k => (liftM (unifSpec.query k) : ProbComp (Fin (k + 1))))
    (fun j msg => (E.sch j).alg.sign (ks j).1 (ks j).2 msg) (fun j => some (ks j).2)

/-- Signature key generation for all services. -/
def skeygen (E : HEnv n m D PK SK S K Dg) : ProbComp (Fin n → PK × SK) :=
  sampleAll n fun j => (E.sch j).alg.keygen

/-- Hash key generation for all hash functions. -/
def hkeygen (E : HEnv n m D PK SK S K Dg) : ProbComp (Fin m → K) :=
  sampleAll m fun h => (E.hash h).keygen

/-! ## The verifier and the game -/

/-- The next link's time, or `tver` after the last link. -/
def hnextTime (P : List (HToken n m Dg S)) (tver : ℕ) (j : ℕ) : ℕ :=
  ((P[j + 1]?).map HToken.time).getD tver

/-- Link `j` is valid: its digest is the hash of `(d, P.take j)` under its hash, its signature
verifies on `(time, alg, digest)`, the next link's time (or `tver`) lies in its service's trusted
window `[start, pol)` and is strictly before the hash policy of its hash, and its own time is
strictly before that hash policy. -/
def HLinkOK (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ) (hpol : Fin m → ℕ)
    (pks : Fin n → PK) (hks : Fin m → K) (tver : ℕ) (d : D) (P : List (HToken n m Dg S)) (j : ℕ)
    (hj : j < P.length) : Prop :=
  P[j].digest = E.H hks P[j].alg (d, P.take j) ∧
    (E.sch P[j].svc).vf (pks P[j].svc) (P[j].time, P[j].alg, P[j].digest) P[j].sig = true ∧
    E.start P[j].svc ≤ hnextTime P tver j ∧ hnextTime P tver j < pol P[j].svc ∧
    hnextTime P tver j < hpol P[j].alg ∧ P[j].time < hpol P[j].alg

instance [DecidableEq Dg] (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ) (hpol : Fin m → ℕ)
    (pks : Fin n → PK) (hks : Fin m → K) (tver : ℕ) (d : D) (P : List (HToken n m Dg S)) (j : ℕ)
    (hj : j < P.length) : Decidable (HLinkOK E pol hpol pks hks tver d P j hj) := by
  unfold HLinkOK; infer_instance

/-- The hashed verifier (PST 2016 Construction 1 with policies `pol` for signatures and `hpol` for
hashes, in place of validity periods). -/
def HChainOK (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ) (hpol : Fin m → ℕ)
    (pks : Fin n → PK) (hks : Fin m → K) (tver : ℕ) (d : D) (t : ℕ)
    (P : List (HToken n m Dg S)) : Prop :=
  P.head?.map HToken.time = some t ∧
    ∀ (j : ℕ) (hj : j < P.length), HLinkOK E pol hpol pks hks tver d P j hj

instance [DecidableEq Dg] (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ) (hpol : Fin m → ℕ)
    (pks : Fin n → PK) (hks : Fin m → K) (tver : ℕ) (d : D) (t : ℕ) (P : List (HToken n m Dg S)) :
    Decidable (HChainOK E pol hpol pks hks tver d t P) := by
  unfold HChainOK; infer_instance

/-- An adversary of the hashed game: given the public keys and the hash keys, it outputs a datum,
a claimed time and a chain. -/
structure HAdversary (_E : HEnv n m D PK SK S K Dg) where
  /-- The adversary's program. -/
  main : (Fin n → PK) → (Fin m → K) →
    OracleComp (hadvSpec n m D Dg SK S) (D × ℕ × List (HToken n m Dg S))

/-- The win condition: as in R3a, with the hashed verifier. -/
def HWins [DecidableEq D] [DecidableEq Dg] [DecidableEq S] (E : HEnv n m D PK SK S K Dg)
    (pol : Fin n → ℕ) (hpol : Fin m → ℕ) (pks : Fin n → PK) (hks : Fin m → K) (tver : ℕ)
    (out : D × ℕ × List (HToken n m Dg S)) (st : HState n m D Dg S) : Prop :=
  st.now ≤ tver ∧ HChainOK E pol hpol pks hks tver out.1 out.2.1 out.2.2 ∧
    ∀ e ∈ st.log, ¬ (e.2.1 = out.2.1 ∧ e.2.2.2 = (out.1, []))

instance [DecidableEq D] [DecidableEq Dg] [DecidableEq S] (E : HEnv n m D PK SK S K Dg)
    (pol : Fin n → ℕ) (hpol : Fin m → ℕ) (pks : Fin n → PK) (hks : Fin m → K) (tver : ℕ)
    (out : D × ℕ × List (HToken n m Dg S)) (st : HState n m D Dg S) :
    Decidable (HWins E pol hpol pks hks tver out st) := by
  unfold HWins; infer_instance

/-- **The hashed renewal game.** -/
def hexperiment [DecidableEq D] [DecidableEq Dg] [DecidableEq S]
    (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ) (hpol : Fin m → ℕ) (A : HAdversary E)
    (tver : ℕ) : ProbComp Bool := do
  let ks ← skeygen E
  let hks ← hkeygen E
  let z ← (simulateQ (hgameImpl E ks hks) (A.main (pubs ks) hks)).run HState.init
  return decide (HWins E pol hpol (pubs ks) hks tver z.1 z.2)

/-- The advantage in the hashed game. -/
noncomputable def hadvantage [DecidableEq D] [DecidableEq Dg] [DecidableEq S]
    (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ) (hpol : Fin m → ℕ) (A : HAdversary E)
    (tver : ℕ) : ℝ≥0∞ :=
  𝒟[hexperiment E pol hpol A tver] {true}

/-! ## The bad events -/

/-- The tokens inside a payload, with the message each must sign. -/
def htokens (x : HPayload n m D Dg S) : List (Fin n × HMsg m Dg × S) :=
  x.2.map fun τ => (τ.svc, (τ.time, τ.alg, τ.digest), τ.sig)

/-- The proper prefixes `(d, P.take j)`, `j < P.length`, of a payload `(d, P)`. -/
def hprefixes (x : HPayload n m D Dg S) : List (HPayload n m D Dg S) :=
  (List.range x.2.length).map fun j => (x.1, x.2.take j)

/-- The payloads visible before time `b`: those stamped at a time `< b`, and the output if the
clock is still before `b`. -/
def hvisPayloads (b : ℕ) (st : HState n m D Dg S) (out? : Option (D × ℕ × List (HToken n m Dg S))) :
    List (HPayload n m D Dg S) :=
  (st.log.filter fun e => decide (e.2.1 < b)).map (fun e => e.2.2.2) ++
    (match out? with
     | some o => if st.now < b then [(o.1, o.2.2)] else []
     | none => [])

/-- Service `i` signed the message `msg` in the run: some logged stamp of service `i` has its time
and hash, and the hash of its payload is the digest. -/
def signedBy [DecidableEq Dg] (E : HEnv n m D PK SK S K Dg) (hks : Fin m → K) (i : Fin n)
    (st : HState n m D Dg S) (msg : HMsg m Dg) : Bool :=
  st.log.any fun e => decide (e.1 = i ∧ e.2.1 = msg.1 ∧ e.2.2.1 = msg.2.1 ∧
    E.H hks msg.2.1 e.2.2.2 = msg.2.2)

/-- `c` is a fresh signature forgery of service `i` under `pk`. -/
def isHFreshForgery [DecidableEq Dg] (E : HEnv n m D PK SK S K Dg) (hks : Fin m → K) (i : Fin n)
    (pk : PK) (st : HState n m D Dg S) (c : Fin n × HMsg m Dg × S) : Bool :=
  decide (c.1 = i) && (E.sch i).vf pk c.2.1 c.2.2 && !signedBy E hks i st c.2.1

/-- A fresh service-`i` signature forgery is visible before `b`. -/
def EUFVisible [DecidableEq Dg] (E : HEnv n m D PK SK S K Dg) (hks : Fin m → K) (i : Fin n)
    (b : ℕ) (pk : PK) (st : HState n m D Dg S) (out? : Option (D × ℕ × List (HToken n m Dg S))) :
    Prop :=
  ∃ x ∈ hvisPayloads b st out?, ∃ c ∈ htokens x, isHFreshForgery E hks i pk st c = true

/-- A collision of hash `h` is visible before `c`: a payload stamped under `h` before `c` and a
different visible prefix have the same `h`-digest. -/
def CRVisible [DecidableEq D] [DecidableEq Dg] [DecidableEq S] (E : HEnv n m D PK SK S K Dg)
    (hks : Fin m → K) (h : Fin m) (c : ℕ) (st : HState n m D Dg S)
    (out? : Option (D × ℕ × List (HToken n m Dg S))) : Prop :=
  ∃ e ∈ st.log, e.2.2.1 = h ∧ e.2.1 < c ∧ ∃ x ∈ hvisPayloads c st out?, ∃ y ∈ hprefixes x,
    e.2.2.2 ≠ y ∧ E.H hks h e.2.2.2 = E.H hks h y

/-! ## Extraction -/

lemma hnextTime_of_lt (P : List (HToken n m Dg S)) (tver j : ℕ) (hj : j + 1 < P.length) :
    hnextTime P tver j = P[j + 1].time := by
  simp [hnextTime, List.getElem?_eq_getElem hj]

lemma hnextTime_of_ge (P : List (HToken n m Dg S)) (tver j : ℕ) (hj : P.length ≤ j + 1) :
    hnextTime P tver j = tver := by
  simp [hnextTime, List.getElem?_eq_none hj]

/-- A "next time" is at most `tver` when the next link, if there is one, carries a time at most
`tver`. -/
lemma hnextTime_le_tver (P : List (HToken n m Dg S)) (tver j : ℕ)
    (h : ∀ hj : j + 1 < P.length, P[j + 1].time ≤ tver) : hnextTime P tver j ≤ tver := by
  by_cases hj : j + 1 < P.length
  · rw [hnextTime_of_lt _ _ _ hj]; exact h hj
  · rw [hnextTime_of_ge _ _ _ (by omega)]

/-- Link `j` of the chain `P` for `d`, seen from a later payload or the output: its token is in
`htokens (d, P.take k)` and `(d, P.take j)` is in `hprefixes (d, P.take k)` for `j < k`. -/
lemma mem_htokens_hprefixes (d : D) (P : List (HToken n m Dg S)) (j k : ℕ) (hj : j < k)
    (hk : k ≤ P.length) :
    (P[j].svc, (P[j].time, P[j].alg, P[j].digest), P[j].sig) ∈ htokens (d, P.take k) ∧
      (d, P.take j) ∈ hprefixes (d, P.take k) := by
  have hjP : j < P.length := lt_of_lt_of_le hj hk
  refine ⟨List.mem_map.2 ⟨P[j], ?_, rfl⟩, List.mem_map.2 ⟨j, ?_, ?_⟩⟩
  · rw [List.mem_iff_getElem]
    exact ⟨j, by simp; omega, List.getElem_take⟩
  · simp; omega
  · simp only [List.take_take, Nat.min_eq_left hj.le]

/-- **Extraction (R3b).** If the adversary wins under conservative policies (`pol ≤ brk`,
`hpol ≤ hbrk`), and every logged stamp carries a time no later than the final clock (true of every
reachable state, `hlogBefore_run`), then either some service `i` with `start i ≤ tver` has a fresh
signature forgery visible before `brk i`, or some hash `h` has a collision visible before
`hbrk h`. The proof takes the last link whose exact `(service, time, hash, payload)` was never
stamped: either its message was never signed (a forgery), or it was signed for a different
payload with the same digest (a collision, stamped at the token's own time, which is before the
hash policy). -/
theorem exists_bad_of_wins [DecidableEq D] [DecidableEq Dg] [DecidableEq S]
    (E : HEnv n m D PK SK S K Dg) (pol : Fin n → ℕ) (hpol : Fin m → ℕ)
    (hpolb : ∀ i, pol i ≤ E.brk i) (hhpol : ∀ h, hpol h ≤ E.hbrk h) (pks : Fin n → PK)
    (hks : Fin m → K) (tver : ℕ) (out : D × ℕ × List (HToken n m Dg S)) (st : HState n m D Dg S)
    (hlog : ∀ e ∈ st.log, e.2.1 ≤ st.now) (hw : HWins E pol hpol pks hks tver out st) :
    (∃ i, E.start i ≤ tver ∧ EUFVisible E hks i (E.brk i) (pks i) st (some out)) ∨
      (∃ h, CRVisible E hks h (E.hbrk h) st (some out)) := by
  obtain ⟨d, t, P⟩ := out
  obtain ⟨hnow, ⟨hhead, hP⟩, hfresh⟩ := hw
  dsimp only at hhead hP hfresh hnow
  -- the payload that shows link `j`: the next link's (if stamped) or the output
  have key : ∀ (k j : ℕ) (hj : j < P.length), j + 1 + k = P.length →
      (P[j].svc, P[j].time, P[j].alg, (d, P.take j)) ∉ st.log →
      (∃ i, E.start i ≤ tver ∧ EUFVisible E hks i (E.brk i) (pks i) st (some (d, t, P))) ∨
        (∃ h, CRVisible E hks h (E.hbrk h) st (some (d, t, P))) := by
    intro k
    induction k with
    | zero =>
        intro j hj hlast hun
        obtain ⟨hdig, hvf, hst, hpolj, hhpolj, htime⟩ := hP j hj
        have hnext : hnextTime P tver j = tver := hnextTime_of_ge _ _ _ (by omega)
        rw [hnext] at hst hpolj hhpolj
        have hPk : P.take P.length = P := List.take_length
        obtain ⟨htok, hpre⟩ := mem_htokens_hprefixes d P j P.length hj le_rfl
        rw [hPk] at htok hpre
        have hvis : ∀ c, st.now < c → (d, P) ∈ hvisPayloads c st (some (d, t, P)) := fun c hc =>
          List.mem_append_right _ (by simp [hc])
        by_cases hsig : signedBy E hks P[j].svc st (P[j].time, P[j].alg, P[j].digest) = true
        · -- signed for a different payload: a collision
          right
          simp only [signedBy, List.any_eq_true, decide_eq_true_eq] at hsig
          obtain ⟨e, he, he1, he2, he3, he4⟩ := hsig
          refine ⟨P[j].alg, e, he, he3, ?_, (d, P), hvis _ ?_, (d, P.take j), hpre, ?_, ?_⟩
          · rw [he2]; exact htime.trans_le (hhpol _)
          · exact lt_of_le_of_lt hnow (hhpolj.trans_le (hhpol _))
          · intro heq
            have heq' : e = (P[j].svc, P[j].time, P[j].alg, (d, P.take j)) :=
              Prod.ext he1 (Prod.ext he2 (Prod.ext he3 heq))
            exact hun (heq' ▸ he)
          · rw [he4, hdig]
        · -- never signed: a forgery
          left
          refine ⟨P[j].svc, hst, (d, P), hvis _ ?_, _, htok, ?_⟩
          · exact lt_of_le_of_lt hnow (hpolj.trans_le (hpolb _))
          · simp [isHFreshForgery, hvf, hsig]
    | succ k ih =>
        intro j hj hlen hun
        by_cases hun' : (P[j + 1].svc, P[j + 1].time, P[j + 1].alg, (d, P.take (j + 1))) ∉ st.log
        · exact ih (j + 1) (by omega) (by omega) hun'
        · rw [not_not] at hun'
          obtain ⟨hdig, hvf, hst, hpolj, hhpolj, htime⟩ := hP j hj
          have hnext : hnextTime P tver j = P[j + 1].time := hnextTime_of_lt _ _ _ (by omega)
          -- the next link was stamped, so its time is at most the final clock, hence `≤ tver`
          have hle : hnextTime P tver j ≤ tver :=
            hnextTime_le_tver P tver j fun _ => (hlog _ hun').trans hnow
          rw [hnext] at hpolj hhpolj
          obtain ⟨htok, hpre⟩ := mem_htokens_hprefixes d P j (j + 1) (Nat.lt_succ_self j) (by omega)
          have hvis : ∀ c, P[j + 1].time < c → (d, P.take (j + 1)) ∈ hvisPayloads c st
              (some (d, t, P)) := fun c hc =>
            List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hun', by simpa using hc⟩,
              rfl⟩)
          by_cases hsig : signedBy E hks P[j].svc st (P[j].time, P[j].alg, P[j].digest) = true
          · right
            simp only [signedBy, List.any_eq_true, decide_eq_true_eq] at hsig
            obtain ⟨e, he, he1, he2, he3, he4⟩ := hsig
            refine ⟨P[j].alg, e, he, he3, ?_, _, hvis _ (hhpolj.trans_le (hhpol _)),
              (d, P.take j), hpre, ?_, ?_⟩
            · rw [he2]; exact htime.trans_le (hhpol _)
            · intro heq
              have heq' : e = (P[j].svc, P[j].time, P[j].alg, (d, P.take j)) :=
                Prod.ext he1 (Prod.ext he2 (Prod.ext he3 heq))
              exact hun (heq' ▸ he)
            · rw [he4, hdig]
          · left
            refine ⟨P[j].svc, hst.trans hle, _, hvis _ (hpolj.trans_le (hpolb _)), _, htok, ?_⟩
            simp [isHFreshForgery, hvf, hsig]
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀, P.head? = some τ₀ := Option.isSome_iff_exists.1
    (by cases hP0 : P.head? <;> simp_all)
  have hpos : 0 < P.length := List.length_pos_of_ne_nil (by rintro rfl; simp at hτ₀)
  have h0 : P[0] = τ₀ := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at hτ₀
    exact Option.some.inj hτ₀
  have ht0 : τ₀.time = t := by simpa [hτ₀] using hhead
  refine key (P.length - 1) 0 hpos (by omega) fun hmem => hfresh _ hmem ?_
  simp [h0, ht0]

end Hashed

end Renewal

end LeanRecords
