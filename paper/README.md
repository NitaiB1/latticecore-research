# Amortising Lattice Authentication in Retail Payment Systems

Paper 1 (LaTeX, version of 9 December 2026) with the scripts that check its numerical claims and generate its tables and figures. Author: Nitai Baboolal.

## Build

```
make all        # verify maths -> tables -> figures -> main.pdf
```

The steps can also be run one at a time: `make verify` (`scripts/verify_math.py`), `make tables`, `make figures`, `make pdf`; `make clean` removes the generated files.

Requirements: Python 3 with `numpy`, `scipy`, `matplotlib`, `qrcode` at the exact versions in
`requirements.txt` (`python3 -m pip install -r requirements.txt`; verified with Python 3.15.2),
and a TeX distribution with `latexmk`.

All paths are relative to the script files, so the build runs unchanged on Linux and macOS.
Benchmark numbers are read from `../pq-core/results-xeon2-20261208/{bench,sizes,env}.json`, the committed benchmark run, so keep the
`pq-core` prototype folder next to this `paper` folder. To use another run, set `PQCORE_RESULTS`:
`PQCORE_RESULTS=/path/to/results make all`. If the files are missing, the paper still compiles and
shows clearly marked PLACEHOLDER tables.

## Layout

| Path | Contents |
|---|---|
| `main.tex`, `refs.bib`, `main.pdf` | the paper, its bibliography and the compiled PDF |
| `scripts/params.py` | object sizes from the standards and the batching functions |
| `scripts/verify_math.py` | brute-force and Monte-Carlo checks of every closed-form result (writes `generated/verify_report.txt`) |
| `scripts/case_study.py` | size, batching, storage and QR tables, plus the numbers quoted in the text |
| `scripts/dual_anchor.py` | dual-anchoring cost table and macros (Section 6, Corollary 2, `cor:dual`) |
| `scripts/timer_vs_count.py` | grid comparison of count-triggered and timer-closed batching (Observation 1) |
| `scripts/make_figures.py` | figures and the benchmark table, built from the prototype's JSON |
| `generated/` | `.tex` tables and macros produced by the scripts (do not edit by hand) |
| `figures/` | generated PDF figures |
| `LICENSE` | CC BY 4.0 for the paper text, figures and generated tables; Apache-2.0 for the scripts and the Makefile |

## Verification

- **Numerical claims.** `make verify` runs `scripts/verify_math.py`, which brute-forces or simulates every closed-form result and writes its report to `generated/verify_report.txt`. Observation 1 (`obs:timer`) is numerical; `scripts/timer_vs_count.py` computes its grid.
- **Machine-checked results.** The paper's "Machine-checked results" paragraph (Conclusion) and Appendix A (`tab:lean`) state the scope: every theorem, proposition, lemma and corollary except the cited Theorem `thm:xwing` is machine-checked in Lean 4, and Observation `obs:timer` is numerical and not checked. The cost model, batching, delay and timer results and Corollary `cor:dual` are in `../lean-batching/` (Lean 4 + Mathlib); the composite-signature results (`thm:composite`, `prop:suf`, `prop:strip`) and `prop:dual` are in `../lean-records/` (Lean 4 + VCVio; files `Composite.lean`, `CompositeSanity.lean`, `DualAnchorP1.lean`). Each project builds with `lake build --wfail` and checks its axioms with `python3 scripts/check_axioms.py`; see their READMEs for versions, build steps and the per-file scope.
- **Prototype.** The benchmark inputs come from the Go prototype in `../pq-core/`. Its X-Wing implementation is tested against the test vectors of draft-connolly-cfrg-xwing-kem-11 (`pq-core/hybridkem/xwing_vectors_test.go`); run `go test ./...` in `pq-core/`.
- **Referee report.** `../research/reviews/paper1-full-referee.md` is a review of the whole paper, including its bibliography, written by a separate AI agent (not a human referee); the reports on the Lean statements against this paper are in the same folder.
