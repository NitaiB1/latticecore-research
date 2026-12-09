/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import LeanRecords.Deps
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
import VCVio.OracleComp.SimSemantics.WriterT.Core
import VCVio.EvalDist.ProbabilityBounds

/-!
# Timestamp-renewal chains with per-scheme break times: the model

This file sets up the game of paper 2, result 3, part R3a: the signature-based long-term integrity
scheme TS-LTIS of Geihs's thesis (TU Darmstadt 2018, Construction 4.1, Definition 4.3), with a
forward-only clock, timestamp services that sign only inside their validity window, and a break
oracle that hands out each service's secret key once its break time has passed.

## The model

* **Time** is `ℕ`. The game keeps a clock `now`, starting at `0`. A `clock t` query sets
  `now := max now t`, so time never goes back, jumps are allowed and several stamps may carry the
  same time (thesis §3.2, PST 2016 §4.4).
* **Services.** There are `n` timestamp services, indexed by `Fin n`. Service `i` has a signature
  scheme `sch i` on messages `Msg = ℕ × Payload`, a start time `start i` (`s_i`) and a break time
  `brk i` (`b_i`). It stamps only inside the half-open window `[s_i, b_i)`; the thesis's closed
  validity period `[t1, t2]` is the case `b_i = t2 + 1`.
* **Stamps.** `stamp (i, x)` with `start i ≤ now < brk i` returns `(now, σ)`, where `σ` is a
  signature of service `i` on `(now, x)`, and logs `(i, now, x)`. Outside the window it returns
  `none` and logs nothing. This is the thesis's `Timestamp(i, x)`: the service signs the true
  current time (trusted time) together with the payload.
* **Breaks.** `break i` returns `some sk_i` once `brk i ≤ now`, and `none` before. This is the
  thesis's `CompromiseTSA(i)`. Any weaker break interface can be simulated from `sk_i`.
* **Keys.** All key pairs are sampled independently at the start and all public keys are given to
  the adversary at once. Geihs generates each key at its service's start time; giving them all at
  time `0` only gives the adversary more, so the security theorem only gets stronger.
* **Payloads and chains.** A payload is a datum `d : D` with the evidence `P : List Token` built so
  far; a token is a service index, a time and a signature. Renewal (Prolong) stamps `(d, P)` and
  appends the new token. Link `j` of an evidence chain `P` for `d` is valid when its signature
  verifies on `(P[j].time, (d, P.take j))`.
* **Verification with a policy.** `ChainOK E pol pks tver d t P` is thesis Construction 4.1's
  `Verify`, with validity judged by a break-time **policy** `pol : Fin n → ℕ` that the verifier
  takes as input: the chain is non-empty, its first link has time `t`, and every link `j` verifies
  and is valid *at the next link's time* `t_{j+1}` (or at `tver` for the last link), i.e.
  `start ≤ t_{j+1} < pol` for its service. This is exactly Geihs's check ("`τ_j` is valid at time
  `t_{j+1}`"): nothing is required of a token's own time beyond its being signed, and link times
  need not be ordered. The thesis is the case `pol = brk` (renewal strictly before break). The
  security theorem assumes `pol ≤ brk`.
* **The game** (thesis Definition 4.3). The adversary gets the public keys, uniform coins and the
  three oracles, and outputs `(d, t, P)`. It wins if the clock never passed `tver`, the chain
  verifies at `tver` under the policy, and no service was asked to stamp exactly the payload
  `(d, [])` at exactly time `t`.
* **Deterministic verification.** Each scheme comes with a Boolean verifier `vf` and a proof that
  its `SignatureAlg.verify` returns `vf`. This is needed for the reductions to recognise a forgery
  (gap G1 of the spec).

## Scope

This is the signature-based TS-LTIS of Geihs's thesis (and, in `Renewal/HashModel.lean`, the
hash renewal of Geihs, Demirel and Buchmann, PST 2016, Construction 1): a TS-LTIS / PST-style
renewal chain. It is **not** a model of RFC 4998 evidence records (archive timestamp chains and
sequences, hash-tree renewal over digests), which is not mechanised here.

## Deviations from Geihs's model (documented here and in the report)

* No machine classes, no step bounds and no running times: as everywhere in VCVio, adversaries
  carry no resource bound, and no statement here is time-bounded. The per-scheme assumption is
  used through named reductions that run only the part of the adversary before the scheme's break
  time (`Renewal/Reduction.lean`); reading their work as "the adversary's pre-break work plus
  simulation" is a meta-level remark, not a theorem.
* Classical adversaries only (`OracleComp` with uniform coins); no quantum adversary, and no
  post-quantum claim.
* Stamp payloads are structured values `D × List Token` and services sign pairs
  `Msg = ℕ × Payload`; a byte-level instantiation needs an injective encoding of these.
* All keys at time `0`; uniform key and signature types across services.
* Deterministic verification.
* No certificates, CAs or revocation; the verifier's trust anchor is the public keys, the start
  times and the policy.
* Break times and the policy are fixed parameters.
* The log records only *answered* stamps. A request outside the service's window returns `none`
  and is not logged, so it does not count against the adversary in the freshness condition
  (the thesis's "queried with `d` at time `t`" may count it). This only enlarges the win event.
* The adversary wins if the clock is *at most* `tver` when it stops, not exactly `tver`; this too
  only enlarges the win event.
* "Available until `t_ver`" (thesis Theorem 4.2) is read as `start i ≤ tver`.
* The security theorem needs `[Inhabited D] [Inhabited S]` (the reductions' default output when
  they find no forgery) and `[DecidableEq D] [DecidableEq S]` (the game's Boolean checks).

## Main definitions

* `LeanRecords.Renewal.Token`, `Payload`, `Msg`: tokens, stamp payloads and signed messages.
* `LeanRecords.Renewal.DetSig`: a `ProbComp` signature scheme with deterministic verification.
* `LeanRecords.Renewal.Env`: the services: schemes, start times and break times.
* `LeanRecords.Renewal.renewSpec`: the clock, stamp and break oracles.
* `LeanRecords.Renewal.GState`: the game state (the clock and the log of answered stamps).
* `LeanRecords.Renewal.envGen`: the environment's oracle handler, generic in how service
  signatures, coins and broken keys are produced. `gameImpl` is the honest game environment.
* `LeanRecords.Renewal.sampleAll`, `keygenAll`: independent key generation for all services.
* `LeanRecords.Renewal.ChainOK`: the verifier (Construction 4.1 with a policy).
* `LeanRecords.Renewal.Wins`, `experiment`, `advantage`: the security game.
-/

open OracleSpec OracleComp ENNReal

namespace LeanRecords

namespace Renewal

/-! ## Tokens, payloads, messages -/

/-- A timestamp token: the service that issued it, the time it carries and the signature. -/
structure Token (n : ℕ) (S : Type) where
  /-- The issuing service. -/
  svc : Fin n
  /-- The time the token certifies. -/
  time : ℕ
  /-- The service's signature on `(time, payload)`. -/
  sig : S
  deriving DecidableEq

/-- The payload of a stamp request: a datum and the evidence chain so far (Prolong stamps the
datum together with the earlier tokens, thesis Construction 4.1). -/
abbrev Payload (n : ℕ) (D S : Type) : Type := D × List (Token n S)

/-- What a service signs: the current time and the payload (thesis: `Sign(t_cur ‖ x)`). The pair
type models an injective encoding of `t ‖ x`. -/
abbrev Msg (n : ℕ) (D S : Type) : Type := ℕ × Payload n D S

/-- A signature scheme in `ProbComp` whose verification is deterministic: `verify` returns the
Boolean `vf`. -/
structure DetSig (M PK SK S : Type) where
  /-- The underlying scheme. -/
  alg : SignatureAlg ProbComp M PK SK S
  /-- The deterministic verifier. -/
  vf : PK → M → S → Bool
  /-- `alg.verify` is `vf`. -/
  verify_eq : ∀ pk m σ, alg.verify pk m σ = pure (vf pk m σ)

/-- The services of the environment: a signature scheme, a start time `s_i` and a break time `b_i`
for each of the `n` services. Service `i` stamps in the window `[start i, brk i)`, and its secret
key is handed out from `brk i` on. -/
structure Env (n : ℕ) (D PK SK S : Type) where
  /-- The scheme of each service. -/
  sch : Fin n → DetSig (Msg n D S) PK SK S
  /-- The start time `s_i` of each service. -/
  start : Fin n → ℕ
  /-- The break time `b_i` of each service. -/
  brk : Fin n → ℕ

variable {n : ℕ} {D PK SK S : Type}

/-! ## Oracles and the environment -/

/-- The clock oracle: `clock t` moves the clock forward to `t` (if `t` is later). -/
abbrev clockSpec : OracleSpec ℕ := ℕ →ₒ Unit

/-- The stamp oracle: `stamp (i, x)` asks service `i` to stamp payload `x` now. -/
abbrev stampSpec (n : ℕ) (D S : Type) : OracleSpec (Fin n × Payload n D S) :=
  (Fin n × Payload n D S) →ₒ Option (ℕ × S)

/-- The break oracle: `break i` asks for service `i`'s secret key. -/
abbrev breakSpec (n : ℕ) (SK : Type) : OracleSpec (Fin n) := Fin n →ₒ Option SK

/-- The three oracles of the renewal game. -/
abbrev renewSpec (n : ℕ) (D SK S : Type) := clockSpec + stampSpec n D S + breakSpec n SK

/-- The adversary's oracles: uniform coins and the renewal oracles. -/
abbrev advSpec (n : ℕ) (D SK S : Type) := unifSpec + renewSpec n D SK S

/-- The game state: the clock and the log of every answered stamp, as `(service, time, payload)`,
oldest first. -/
structure GState (n : ℕ) (D S : Type) where
  /-- The current time. -/
  now : ℕ
  /-- Every answered stamp request, oldest first. -/
  log : List (Fin n × ℕ × Payload n D S)

/-- The initial state: time `0`, empty log. -/
def GState.init : GState n D S := ⟨0, []⟩

/-- The environment's handler, generic in its monad `m`: coins are answered by `coin`, service
`j` signs with `signer j`, and `break j` (once `brk j ≤ now`) returns `key j`. The honest game
(`gameImpl`) takes the real signing algorithms and secret keys; the reductions take a signing
oracle for one service. -/
def envGen {m : Type → Type} [Monad m] (E : Env n D PK SK S) (coin : (k : ℕ) → m (Fin (k + 1)))
    (signer : Fin n → Msg n D S → m S) (key : Fin n → Option SK) :
    QueryImpl (advSpec n D SK S) (StateT (GState n D S) m) where
  toFun
  | .inl k => StateT.mk fun s => (fun u => (u, s)) <$> coin k
  | .inr (.inl (.inl t)) => StateT.mk fun s => pure ((), { s with now := max s.now t })
  | .inr (.inl (.inr (j, x))) => StateT.mk fun s =>
      if E.start j ≤ s.now ∧ s.now < E.brk j then
        (fun σ => (some (s.now, σ), { s with log := s.log ++ [(j, s.now, x)] })) <$>
          signer j (s.now, x)
      else pure (none, s)
  | .inr (.inr j) => StateT.mk fun s => pure (if E.brk j ≤ s.now then key j else none, s)

section envGen

variable {m : Type → Type} [Monad m] (E : Env n D PK SK S) (coin : (k : ℕ) → m (Fin (k + 1)))
    (signer : Fin n → Msg n D S → m S) (key : Fin n → Option SK) (s : GState n D S)

@[simp] lemma envGen_coin (k : ℕ) :
    (envGen E coin signer key (.inl k)).run s = (fun u => (u, s)) <$> coin k := rfl

@[simp] lemma envGen_clock (t : ℕ) :
    (envGen E coin signer key (.inr (.inl (.inl t)))).run s =
      pure ((), { s with now := max s.now t }) := rfl

@[simp] lemma envGen_stamp (j : Fin n) (x : Payload n D S) :
    (envGen E coin signer key (.inr (.inl (.inr (j, x))))).run s =
      if E.start j ≤ s.now ∧ s.now < E.brk j then
        (fun σ => (some (s.now, σ), { s with log := s.log ++ [(j, s.now, x)] })) <$>
          signer j (s.now, x)
      else pure (none, s) := rfl

@[simp] lemma envGen_break (j : Fin n) :
    (envGen E coin signer key (.inr (.inr j))).run s =
      pure (if E.brk j ≤ s.now then key j else none, s) := rfl

end envGen

/-- The honest game environment for the key vector `ks`: coins are uniform, each service signs
with its own key, and `break j` returns service `j`'s secret key from `brk j` on. -/
def gameImpl (E : Env n D PK SK S) (ks : Fin n → PK × SK) :
    QueryImpl (advSpec n D SK S) (StateT (GState n D S) ProbComp) :=
  envGen E (fun k => (liftM (unifSpec.query k) : ProbComp (Fin (k + 1))))
    (fun j msg => (E.sch j).alg.sign (ks j).1 (ks j).2 msg) (fun j => some (ks j).2)

/-! ## Key generation -/

/-- Sample one value from each `g j`, independently, in index order. -/
def sampleAll {α : Type} : (n : ℕ) → (Fin n → ProbComp α) → ProbComp (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n + 1, g => do
      let x ← g 0
      let xs ← sampleAll n (fun j => g j.succ)
      pure (Fin.cons x xs : Fin (n + 1) → α)

/-- Every possible output of `sampleAll n g` takes each coordinate `j` in the support of `g j`. -/
theorem mem_support_sampleAll {α : Type} :
    ∀ {n : ℕ} (g : Fin n → ProbComp α) (xs : Fin n → α), xs ∈ support (sampleAll n g) →
      ∀ j, xs j ∈ support (g j)
  | 0, _, _, _, j => j.elim0
  | n + 1, g, xs, h, j => by
      simp only [sampleAll, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
      obtain ⟨x, hx, ys, hys, rfl⟩ := h
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hx
      · simpa using mem_support_sampleAll (fun j => g j.succ) ys hys j

/-- Key generation for all services, independently. -/
def keygenAll (E : Env n D PK SK S) : ProbComp (Fin n → PK × SK) :=
  sampleAll n fun j => (E.sch j).alg.keygen

/-- The public keys of a key vector. -/
def pubs (ks : Fin n → PK × SK) : Fin n → PK := fun j => (ks j).1

/-! ## The verifier -/

/-- The time against which link `j` must still be valid: the next link's time, or `tver` after
the last link. -/
def nextTime (P : List (Token n S)) (tver : ℕ) (j : ℕ) : ℕ :=
  ((P[j + 1]?).map Token.time).getD tver

/-- The message that link `j` of the chain `P` for `d` must sign: its own time, the datum and the
earlier links (thesis Construction 4.1: `τ_j` is a timestamp on `d ‖ τ_1 ‖ … ‖ τ_{j−1}`). -/
def linkMsg (d : D) (P : List (Token n S)) (j : ℕ) (τ : Token n S) : Msg n D S :=
  (τ.time, (d, P.take j))

/-- Link `j < P.length` of a chain for `d` is valid at verification time `tver` under the policy
`pol` (thesis Construction 4.1: `τ_j` is valid for `d ‖ τ_1 ‖ … ‖ τ_{j−1}` and its time `t_j`
*at time `t_{j+1}`*): its signature verifies on its link message, and the next link's time (or
`tver` after the last link) lies in its service's trusted window `[start, pol)`. Nothing is
required of the token's own time beyond its being signed. -/
def LinkOK (E : Env n D PK SK S) (pol : Fin n → ℕ) (pks : Fin n → PK) (tver : ℕ) (d : D)
    (P : List (Token n S)) (j : ℕ) (hj : j < P.length) : Prop :=
  (E.sch P[j].svc).vf (pks P[j].svc) (linkMsg d P j P[j]) P[j].sig = true ∧
    E.start P[j].svc ≤ nextTime P tver j ∧ nextTime P tver j < pol P[j].svc

instance (E : Env n D PK SK S) (pol : Fin n → ℕ) (pks : Fin n → PK) (tver : ℕ) (d : D)
    (P : List (Token n S)) (j : ℕ) (hj : j < P.length) :
    Decidable (LinkOK E pol pks tver d P j hj) := by
  unfold LinkOK; infer_instance

/-- **The verifier** `Verify(pol, tver; d, t, P)` (thesis Construction 4.1, with the policy `pol`
in place of the trust anchor's validity periods): the chain is non-empty, its first link carries
time `t`, and every link is valid (`LinkOK`). -/
def ChainOK (E : Env n D PK SK S) (pol : Fin n → ℕ) (pks : Fin n → PK) (tver : ℕ) (d : D) (t : ℕ)
    (P : List (Token n S)) : Prop :=
  P.head?.map Token.time = some t ∧ ∀ (j : ℕ) (hj : j < P.length), LinkOK E pol pks tver d P j hj

instance (E : Env n D PK SK S) (pol : Fin n → ℕ) (pks : Fin n → PK) (tver : ℕ) (d : D) (t : ℕ)
    (P : List (Token n S)) : Decidable (ChainOK E pol pks tver d t P) := by
  unfold ChainOK; infer_instance

/-! ## The game -/

/-- An adversary: given all public keys, with uniform coins and the clock, stamp and break oracles,
it outputs a datum `d`, a claimed time `t` and an evidence chain `P`. -/
structure Adversary (_E : Env n D PK SK S) where
  /-- The adversary's program. -/
  main : (Fin n → PK) → OracleComp (advSpec n D SK S) (D × ℕ × List (Token n S))

/-- The win condition (thesis Definition 4.3): the clock never passed `tver`, the chain verifies at
`tver` under the policy, and no service was asked to stamp the payload `(d, [])` at time `t`. -/
def Wins [DecidableEq D] [DecidableEq S] (E : Env n D PK SK S) (pol : Fin n → ℕ)
    (pks : Fin n → PK) (tver : ℕ) (out : D × ℕ × List (Token n S)) (st : GState n D S) : Prop :=
  st.now ≤ tver ∧ ChainOK E pol pks tver out.1 out.2.1 out.2.2 ∧
    ∀ e ∈ st.log, ¬ (e.2.1 = out.2.1 ∧ e.2.2 = (out.1, []))

instance [DecidableEq D] [DecidableEq S] (E : Env n D PK SK S) (pol : Fin n → ℕ)
    (pks : Fin n → PK) (tver : ℕ) (out : D × ℕ × List (Token n S)) (st : GState n D S) :
    Decidable (Wins E pol pks tver out st) := by
  unfold Wins; infer_instance

/-- **The renewal-chain game** for policy `pol` and verification time `tver`: sample all keys, run
the adversary against the honest environment from time `0`, and accept when it wins. -/
def experiment [DecidableEq D] [DecidableEq S] (E : Env n D PK SK S) (pol : Fin n → ℕ)
    (A : Adversary E) (tver : ℕ) : ProbComp Bool := do
  let ks ← keygenAll E
  let z ← (simulateQ (gameImpl E ks) (A.main (pubs ks))).run GState.init
  return decide (Wins E pol (pubs ks) tver z.1 z.2)

/-- The advantage of `A`: the probability that the game accepts. -/
noncomputable def advantage [DecidableEq D] [DecidableEq S] (E : Env n D PK SK S)
    (pol : Fin n → ℕ) (A : Adversary E) (tver : ℕ) : ℝ≥0∞ :=
  𝒟[experiment E pol A tver] {true}

end Renewal

end LeanRecords
