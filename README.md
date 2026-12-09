# LatticeCore research

Research by Nitai Baboolal on post-quantum authentication for payment systems: two papers, their Lean 4 formalisations, a Go prototype with the benchmark run that paper 1 uses, and AI-agent referee reports on the papers and the Lean statements.

## Papers

- **Paper 1** (`paper/`): *Amortising Lattice Authentication in Retail Payment Systems: A Cost Model, Exact Batching Optima, Hybrid Security, and Algorithm Diversity* (version of 9 December 2026). A cost model for authentication overhead in payment pipelines; the exact optimal batch size for padded Merkle trees, and results for unpadded trees, latency constraints and timer-closed batches; the security of the Ed25519 + ML-DSA-65 composite signature; and the cost of anchoring each batch root additionally with a hash-based signature. Every result proved in the paper is machine-checked in Lean 4 within the scope the paper states (Mathlib, and VCVio for the security results, against classical adversaries), using only Lean's standard axioms; one cited theorem and one numerical observation are not.
- **Paper 2** (`paper2/`): *Mechanised security for long-lived signed records: batch signatures, hybrid non-separability and renewal chains in Lean 4* (version of 9 December 2026). Machine-checked versions, in Lean 4 on VCVio, against classical adversaries and with explicit reductions, of security results that have on-paper proofs: Merkle batch signatures and dual anchoring; the RFC 10073 composite `MLDSA65-Ed25519-SHA512` with abstract component schemes (EUF-CMA and non-separability); and renewal chains with per-scheme break times (TS-LTIS/PST style, not the RFC 4998 format).

## Repository layout

| Path | Contents |
|---|---|
| `paper/` | Paper 1: LaTeX source, PDF, bibliography, and the Python scripts that check its numerical claims and generate its tables and figures from the committed benchmark run. `make all` (Python 3 with the pinned packages in `paper/requirements.txt`; LaTeX with latexmk). See `paper/README.md`. |
| `paper2/` | Paper 2: LaTeX source, PDF and bibliography. `make` (LaTeX only). |
| `lean-batching/` | Lean 4 + Mathlib formalisation of paper 1's cost model, batching, delay and timer results: 12 modules, 441 theorems in the axiom check. See `lean-batching/README.md`. |
| `lean-records/` | Lean 4 + VCVio formalisation of the security results: paper 1's composite-signature and dual-anchoring results, and paper 2's results 1–3. 24 modules; 496 declarations in the axiom check (492 of this project and 4 VCVio theorems it relies on). See `lean-records/README.md`. |
| `pq-core/` | LatticeCore, a Go prototype: cryptographic suites, hybrid KEM (X-Wing), composite signatures, padded Merkle batch signing with dual anchoring, envelope encryption, signed webhooks and an audit log. `results-xeon2-20261208/` is the benchmark run paper 1 uses. Module path `github.com/NitaiB1/latticecore-research/pq-core`. `make test`, `make demo`, `make results` (Go 1.26+). See `pq-core/README.md`. |
| `research/reviews/` | Referee reports on the Lean formalisations (clause by clause against the papers) and on each paper as a whole, written by separate AI agents, not by human reviewers. |
| `.github/workflows/lean.yml` | CI: for each Lean project, `lake build --wfail` and the axiom check (`scripts/check_axioms.py`), on every push or pull request that changes either Lean project or the workflow. |
| `.github/workflows/checks.yml` | CI on every push or pull request: `go vet`, `go test`, `go test -race` and `govulncheck` in `pq-core/`; `paper/scripts/verify_math.py`, then regenerating `paper/generated/` and checking it matches the committed copy. |
| `SECURITY.md` | How to report a vulnerability. |
| `LICENSE`, `paper/LICENSE`, `paper2/LICENSE`, `CITATION.cff` | Licences and citation metadata (see below). |

The Go prototype is unaudited research software. Do not use it to protect real payments.

AI tools (large-language-model agents) wrote the Lean formalisations, the scripts and the Go prototype, drafted the text of both papers and assisted with deriving and checking paper 1's proofs, as each paper's AI-assistance disclosure states. Lean's kernel checks the Lean proofs.

## Licence

Copyright 2026 Nitai Baboolal.

- Code: Apache License, Version 2.0 (`LICENSE`). This covers the Go prototype, both Lean projects, the Python and shell scripts (including `paper/scripts/`) and the Makefiles.
- Paper text, figures and generated tables in `paper/` and `paper2/` (see `paper/LICENSE` and `paper2/LICENSE`), and the prose of the referee reports in `research/reviews/`: Creative Commons Attribution 4.0 International (CC BY 4.0).

How to cite: see `CITATION.cff`.
