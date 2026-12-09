/-
Copyright (c) 2026 Nitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nitai
-/
import VCVio.Schemes.HashAndSign
import VCVio.CryptoFoundations.MerkleTree.Addressed.NatIndexed

/-!
# Dependencies

The narrowest VCVio modules the library needs: the hash-and-sign module (which brings
`SignatureAlg`, keyed collision resistance, query-log relabelling and the measure-valued `evalDist`
lemmas) and the heap-addressed perfect Merkle tree with its collision extractor.
-/
