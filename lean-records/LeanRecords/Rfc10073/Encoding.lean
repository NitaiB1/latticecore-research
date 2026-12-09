/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import LeanRecords.Composite

/-!
# RFC 10073 `id-MLDSA65-Ed25519-SHA512`: the message representative `M'`

Paper 2, result 2. This file fixes the exact bytes of the RFC 10073 composite
`MLDSA65-Ed25519-SHA512` (OID 1.3.6.1.5.5.7.6.48) that sit outside the component algorithms:

* `rfcPrefix`, the 32 ASCII bytes of `"CompositeAlgorithmSignatures2025"` (RFC 10073 §2.2, which
  prints them in hex), and `rfcLabel`, the 30 ASCII bytes of `"COMPSIG-MLDSA65-Ed25519-SHA512"`
  (RFC 10073 §6). Both are written as hex literals and checked against their ASCII strings.
* The message representative (RFC 10073 §§2.1–2.2)
  `M' = Prefix ‖ Label ‖ len₈(ctx) ‖ ctx ‖ PH(M)` with `PH = SHA-512` (`mPrime`), where the
  application context `ctx` has at most 255 bytes (`Ctx`; the RFC's error branch for longer
  contexts is modelled by typing) and the digest has 64 bytes (`Composite.Digest`).
* Injectivity of `(ctx, digest) ↦ M'` (`mPrime_injective`), the fact that every `M'` starts with
  the Prefix (`isPrefixOf_mPrime`, used by the recognizer of weak non-separability and by the
  RFC 10073 §9.4 verifier guard), the length `|M'| = 127 + |ctx|`, and a self-computed byte-level
  regression vector (see "Test vectors" below).
* The wire format of signatures (`mldsaSig ‖ tradSig`, 3309 + 64 bytes) and public keys
  (`mldsaPK ‖ tradPK`, 1952 + 32 bytes) of RFC 10073 §4, with round-trip lemmas.

SHA-512 itself is not computed in Lean: in the security files it is an abstract function
`Bytes → Digest` (hypothesis H3 of the spec), and the test vector below uses the digest
`SHA-512(00 01 … 09)` as a literal (recomputed with Python's `hashlib`; the spec quotes it from
RFC 10073 Appendix D, `0f89ee1f…2f903533`).

**Test vectors.** `mPrime_example` compares `mPrime` with a 127-byte `M'` for the Ed25519 Label
that was computed with Python from the same formula (RFC 10073 Appendix D has no
`MLDSA65-Ed25519-SHA512` example), so it tests the transcription of the formula. The two Appendix D
message representatives (ECDSA-P256 Label) are checked here for length (`length_appendixD`) and, in
`Rfc10073/AppendixD.lean`, byte for byte against the values printed in the RFC. "Byte-exact"
for this file means: the Prefix and Label constants (checked against their ASCII strings in the
kernel), the field order, the one-byte length and the 64-byte digest of RFC 10073 §§2.1–2.2.
-/

namespace LeanRecords

namespace Rfc10073

/-- Byte strings. -/
abbrev Bytes : Type := List UInt8

/-- Application contexts of RFC 10073 (and ML-DSA contexts of FIPS 204): at most 255 bytes.
RFC 10073 §§3.2–3.3 step 1 return an error for longer contexts; here such inputs cannot be
written down. -/
abbrev Ctx : Type := {c : Bytes // c.length ≤ 255}

/-- 64-byte digests (SHA-512 outputs); the same type as paper 1's `Composite.Digest`. -/
abbrev Digest : Type := Composite.Digest

/-- RFC 10073 §2.2, the Prefix: the 32 bytes
`436F6D706F73697465416C676F726974686D5369676E61747572657332303235`. -/
def rfcPrefix : Bytes := [
  0x43, 0x6F, 0x6D, 0x70, 0x6F, 0x73, 0x69, 0x74, 0x65, 0x41, 0x6C, 0x67,
  0x6F, 0x72, 0x69, 0x74, 0x68, 0x6D, 0x53, 0x69, 0x67, 0x6E, 0x61, 0x74,
  0x75, 0x72, 0x65, 0x73, 0x32, 0x30, 0x32, 0x35]

/-- RFC 10073 §6, the Label of `id-MLDSA65-Ed25519-SHA512`: the 30 ASCII bytes of
`"COMPSIG-MLDSA65-Ed25519-SHA512"`. -/
def rfcLabel : Bytes := [
  0x43, 0x4F, 0x4D, 0x50, 0x53, 0x49, 0x47, 0x2D, 0x4D, 0x4C, 0x44, 0x53,
  0x41, 0x36, 0x35, 0x2D, 0x45, 0x64, 0x32, 0x35, 0x35, 0x31, 0x39, 0x2D,
  0x53, 0x48, 0x41, 0x35, 0x31, 0x32]

/-- The byte encoding of an ASCII string: each character as one byte. -/
def asciiBytes (s : String) : Bytes := s.toList.map fun c => c.toNat.toUInt8

/-- The Prefix has 32 bytes. -/
theorem length_rfcPrefix : rfcPrefix.length = 32 := rfl

/-- The Label has 30 bytes. -/
theorem length_rfcLabel : rfcLabel.length = 30 := rfl

set_option maxRecDepth 20000 in
/-- The Prefix is the ASCII string `"CompositeAlgorithmSignatures2025"`, every character of which is
ASCII (so its UTF-8 encoding is one byte per character). -/
theorem rfcPrefix_eq_ascii : rfcPrefix = asciiBytes "CompositeAlgorithmSignatures2025" ∧
    ("CompositeAlgorithmSignatures2025".toList.all fun c => decide (c.toNat < 128)) = true := by
  constructor <;> decide

set_option maxRecDepth 20000 in
/-- The Label is the ASCII string `"COMPSIG-MLDSA65-Ed25519-SHA512"`, every character of which is
ASCII. -/
theorem rfcLabel_eq_ascii : rfcLabel = asciiBytes "COMPSIG-MLDSA65-Ed25519-SHA512" ∧
    ("COMPSIG-MLDSA65-Ed25519-SHA512".toList.all fun c => decide (c.toNat < 128)) = true := by
  constructor <;> decide

/-- The Label as an ML-DSA context string (RFC 10073 §3.2 step 4: ML-DSA is called with
`ctx = Label`). -/
def labelCtx : Ctx := ⟨rfcLabel, by decide⟩

/-- The empty context, FIPS 204's default ML-DSA context and the RFC's default application
context. -/
def emptyCtx : Ctx := ⟨[], by decide⟩

/-- The Label is not the empty context. -/
theorem labelCtx_ne_emptyCtx : labelCtx ≠ emptyCtx := by decide

/-! ## The message representative -/

/-- `M' = Prefix ‖ label ‖ len₈(ctx) ‖ ctx ‖ digest` (RFC 10073 §§2.1–2.2), for any label. The
label is a parameter only so that other RFC 10073 algorithms (for example the ECDSA-P256 label of
Appendix D) can be written down; `mPrime` is the `MLDSA65-Ed25519-SHA512` instance. `len₈` is
paper 1's one-byte length (`Composite.len8`). -/
def mPrimeWith (label : Bytes) (ctx : Ctx) (h : Digest) : Bytes :=
  rfcPrefix ++ label ++ Composite.len8 ctx.1 ++ ctx.1 ++ h.1

/-- **The RFC 10073 `MLDSA65-Ed25519-SHA512` message representative**
`M' = Prefix ‖ Label ‖ len₈(ctx) ‖ ctx ‖ SHA-512(M)`, as a function of `ctx` and the digest. -/
def mPrime (ctx : Ctx) (h : Digest) : Bytes := mPrimeWith rfcLabel ctx h

/-- `|M'| = 32 + |label| + 1 + |ctx| + 64`. -/
theorem length_mPrimeWith (label : Bytes) (ctx : Ctx) (h : Digest) :
    (mPrimeWith label ctx h).length = 32 + label.length + 1 + ctx.1.length + 64 := by
  simp [mPrimeWith, Composite.len8, length_rfcPrefix, h.2]
  omega

/-- `|M'| = 127 + |ctx|` (RFC 10073 §2.1 with the 30-byte Label and the 64-byte digest). -/
theorem length_mPrime (ctx : Ctx) (h : Digest) : (mPrime ctx h).length = 127 + ctx.1.length := by
  rw [mPrime, length_mPrimeWith, length_rfcLabel]
  omega

/-- Every message representative starts with the Prefix. -/
theorem rfcPrefix_prefix_mPrimeWith (label : Bytes) (ctx : Ctx) (h : Digest) :
    rfcPrefix <+: mPrimeWith label ctx h := by
  simp only [mPrimeWith, List.append_assoc]
  exact List.prefix_append _ _

/-- Every message representative starts with the Prefix, as a Boolean test. This is what the
recognizer `Rprefix` of weak non-separability and the RFC 10073 §9.4 guard look at. -/
theorem isPrefixOf_mPrimeWith (label : Bytes) (ctx : Ctx) (h : Digest) :
    rfcPrefix.isPrefixOf (mPrimeWith label ctx h) = true :=
  List.isPrefixOf_iff_prefix.mpr (rfcPrefix_prefix_mPrimeWith label ctx h)

/-- `M'` starts with the Prefix. -/
theorem isPrefixOf_mPrime (ctx : Ctx) (h : Digest) : rfcPrefix.isPrefixOf (mPrime ctx h) = true :=
  isPrefixOf_mPrimeWith rfcLabel ctx h

/-- Injectivity of the raw layout `Prefix ‖ label ‖ len₈(c) ‖ c ‖ h` for digests of equal length.
No bound on `|c|` is needed: the fixed digest length makes `|M'|` determine `|c|`. -/
theorem mPrimeBytes_inj (label : Bytes) {c c' h h' : Bytes} (hh : h.length = h'.length)
    (heq : rfcPrefix ++ label ++ Composite.len8 c ++ c ++ h =
      rfcPrefix ++ label ++ Composite.len8 c' ++ c' ++ h') : c = c' ∧ h = h' := by
  simp only [List.append_assoc] at heq
  have h₁ := List.append_cancel_left (List.append_cancel_left heq)
  have hlen := congrArg List.length h₁
  simp only [Composite.len8, List.length_append, List.length_cons, List.length_nil] at hlen
  have hc : c.length = c'.length := by omega
  obtain ⟨-, h₂⟩ := List.append_inj h₁ (by simp [Composite.len8])
  exact List.append_inj h₂ hc

/-- **Injectivity of the message representative** for every label: `M'` determines the context
and the digest. -/
theorem mPrimeWith_inj (label : Bytes) {c c' : Ctx} {h h' : Digest}
    (heq : mPrimeWith label c h = mPrimeWith label c' h') : c = c' ∧ h = h' := by
  obtain ⟨h₁, h₂⟩ := mPrimeBytes_inj label (by rw [h.2, h'.2]) heq
  exact ⟨Subtype.ext h₁, Subtype.ext h₂⟩

/-- **Paper 2, result 2, encoding: `(ctx, digest) ↦ M'` is injective** (RFC 10073
`MLDSA65-Ed25519-SHA512`), in the curried form taken by `Composite.unforgeableAdvantage_le`. -/
theorem mPrime_injective : ∀ c h c' h', mPrime c h = mPrime c' h' → c = c' ∧ h = h' :=
  fun _ _ _ _ heq => mPrimeWith_inj rfcLabel heq

/-- The context bound is what makes the length byte exact: without it, a 256-byte context would
get the same length byte as the empty one (`UInt8.ofNat` wraps). Injectivity of `M'` itself
survives because the digest length is fixed (`mPrimeBytes_inj`), but the byte would then no
longer be `len(ctx)` as RFC 10073 §2.1 requires. -/
theorem len8_wraps : Composite.len8 (List.replicate 256 0) = Composite.len8 [] := by
  simp only [Composite.len8, List.length_replicate, List.length_nil]
  decide

/-! ## Test vector -/

/-- `SHA-512(00 01 02 … 09)`, the pre-hash of the message of RFC 10073 Appendix D (recomputed with
Python's `hashlib`; RFC 10073 Appendix D prints it as `0f89ee1f…2f903533`). -/
def sha512Example : Digest := ⟨[
      0x0F, 0x89, 0xEE, 0x1F, 0xCB, 0x7B, 0x0A, 0x4F, 0x78, 0x09, 0xD1, 0x26,
      0x7A, 0x02, 0x97, 0x19, 0x00, 0x4C, 0x5A, 0x5E, 0x5E, 0xC3, 0x23, 0xA7,
      0xC3, 0x52, 0x3A, 0x20, 0x97, 0x4F, 0x9A, 0x3F, 0x20, 0x2F, 0x56, 0xFA,
      0xDB, 0xA4, 0xCD, 0x9E, 0x8D, 0x65, 0x4A, 0xB9, 0xF2, 0xE9, 0x6D, 0xC5,
      0xC7, 0x95, 0xEA, 0x17, 0x6F, 0xA2, 0x0E, 0xDE, 0x8D, 0x85, 0x4C, 0x34,
      0x2F, 0x90, 0x35, 0x33], rfl⟩

/-- The 127-byte `M'` of `MLDSA65-Ed25519-SHA512` for `M = 00 01 … 09` and the empty context, as
transcribed from the result 2 spec, §1.3 (computed there with Python from the formula; RFC 10073
Appendix D has no Ed25519 example). This is a self-computed vector, not one printed in the RFC. -/
def mPrimeExample : Bytes := [
  0x43, 0x6F, 0x6D, 0x70, 0x6F, 0x73, 0x69, 0x74, 0x65, 0x41, 0x6C, 0x67,
  0x6F, 0x72, 0x69, 0x74, 0x68, 0x6D, 0x53, 0x69, 0x67, 0x6E, 0x61, 0x74,
  0x75, 0x72, 0x65, 0x73, 0x32, 0x30, 0x32, 0x35, 0x43, 0x4F, 0x4D, 0x50,
  0x53, 0x49, 0x47, 0x2D, 0x4D, 0x4C, 0x44, 0x53, 0x41, 0x36, 0x35, 0x2D,
  0x45, 0x64, 0x32, 0x35, 0x35, 0x31, 0x39, 0x2D, 0x53, 0x48, 0x41, 0x35,
  0x31, 0x32, 0x00, 0x0F, 0x89, 0xEE, 0x1F, 0xCB, 0x7B, 0x0A, 0x4F, 0x78,
  0x09, 0xD1, 0x26, 0x7A, 0x02, 0x97, 0x19, 0x00, 0x4C, 0x5A, 0x5E, 0x5E,
  0xC3, 0x23, 0xA7, 0xC3, 0x52, 0x3A, 0x20, 0x97, 0x4F, 0x9A, 0x3F, 0x20,
  0x2F, 0x56, 0xFA, 0xDB, 0xA4, 0xCD, 0x9E, 0x8D, 0x65, 0x4A, 0xB9, 0xF2,
  0xE9, 0x6D, 0xC5, 0xC7, 0x95, 0xEA, 0x17, 0x6F, 0xA2, 0x0E, 0xDE, 0x8D,
  0x85, 0x4C, 0x34, 0x2F, 0x90, 0x35, 0x33]

set_option maxRecDepth 20000 in
/-- **Byte-level regression test of the encoder**: field order, the length byte `00` and the total
length 127 agree with a vector computed with Python from the same formula (`mPrimeExample`). It
is not an RFC-printed test vector; the RFC's Appendix D vectors are checked in
`Rfc10073/AppendixD.lean`. -/
theorem mPrime_example : mPrime emptyCtx sha512Example = mPrimeExample := by decide

/-- The Label of `id-MLDSA65-ECDSA-P256-SHA512` (RFC 10073 §6), used by the RFC's Appendix D
examples: the 33 ASCII bytes of `"COMPSIG-MLDSA65-ECDSA-P256-SHA512"`. -/
def labelP256 : Bytes := asciiBytes "COMPSIG-MLDSA65-ECDSA-P256-SHA512"

/-- The non-empty application context `08 13 06 12 05 16 26 23` of RFC 10073 Appendix D. -/
def ctxAppendixD : Ctx := ⟨[0x08, 0x13, 0x06, 0x12, 0x05, 0x16, 0x26, 0x23], by decide⟩

set_option maxRecDepth 20000 in
/-- The two Appendix D message representatives (ECDSA-P256 Label) have the lengths reported in
the spec, 130 and 138 bytes. Their bytes are compared with the values printed in the RFC in
`Rfc10073/AppendixD.lean` (`appendixD_bytes`). -/
theorem length_appendixD :
    (mPrimeWith labelP256 emptyCtx sha512Example).length = 130 ∧
      (mPrimeWith labelP256 ctxAppendixD sha512Example).length = 138 := by
  constructor <;> decide

/-! ## Wire format (RFC 10073 §4) -/

/-- ML-DSA-65 signature length (FIPS 204, Table 2). -/
def mldsa65SigLen : ℕ := 3309
/-- Ed25519 signature length (RFC 8032). -/
def ed25519SigLen : ℕ := 64
/-- ML-DSA-65 public-key length (FIPS 204, Table 2). -/
def mldsa65PkLen : ℕ := 1952
/-- Ed25519 public-key length (RFC 8032). -/
def ed25519PkLen : ℕ := 32

/-- Concatenation `a ‖ b` of two fixed-length fields (RFC 10073 §4: ML-DSA first). -/
def serialize {n k : ℕ} (a : {b : Bytes // b.length = n}) (b : {b : Bytes // b.length = k}) :
    Bytes := a.1 ++ b.1

/-- Split at the fixed ML-DSA offset `n`, refusing any input whose length is not `n + k`. -/
def deserialize (n k : ℕ) (x : Bytes) : Option (Bytes × Bytes) :=
  if x.length = n + k then some (x.take n, x.drop n) else none

/-- Deserialization inverts serialization. -/
theorem deserialize_serialize {n k : ℕ} (a : {b : Bytes // b.length = n})
    (b : {b : Bytes // b.length = k}) : deserialize n k (serialize a b) = some (a.1, b.1) := by
  have ha := a.2
  have hb := b.2
  simp [deserialize, serialize, ha, hb, List.take_left', List.drop_left']

/-- Serialization inverts deserialization, and both fields have their fixed lengths. -/
theorem serialize_of_deserialize {n k : ℕ} {x y z : Bytes}
    (h : deserialize n k x = some (y, z)) : y.length = n ∧ z.length = k ∧ y ++ z = x := by
  unfold deserialize at h
  split_ifs at h with hx
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨?_, ?_, List.take_append_drop n x⟩ <;> simp [hx]

/-- A composite signature `mldsaSig ‖ tradSig` (3309 + 64 = 3373 bytes). -/
abbrev serializeSig := @serialize mldsa65SigLen ed25519SigLen
/-- Parse a composite signature: exactly 3373 bytes, split at 3309. -/
abbrev deserializeSig := deserialize mldsa65SigLen ed25519SigLen
/-- A composite public key `mldsaPK ‖ tradPK` (1952 + 32 = 1984 bytes). -/
abbrev serializePk := @serialize mldsa65PkLen ed25519PkLen
/-- Parse a composite public key: exactly 1984 bytes, split at 1952. -/
abbrev deserializePk := deserialize mldsa65PkLen ed25519PkLen

/-- The composite signature length is 3373 bytes. -/
theorem length_serializeSig (a : {b : Bytes // b.length = mldsa65SigLen})
    (b : {b : Bytes // b.length = ed25519SigLen}) : (serializeSig a b).length = 3373 := by
  simp [serialize, a.2, b.2, mldsa65SigLen, ed25519SigLen]

/-- The composite public-key length is 1984 bytes. -/
theorem length_serializePk (a : {b : Bytes // b.length = mldsa65PkLen})
    (b : {b : Bytes // b.length = ed25519PkLen}) : (serializePk a b).length = 1984 := by
  simp [serialize, a.2, b.2, mldsa65PkLen, ed25519PkLen]

end Rfc10073

end LeanRecords
