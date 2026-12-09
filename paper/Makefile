# Build everything from the paper folder:  make all
# Benchmarks are read from ../pq-core/results-xeon2-20261208, the committed run
# (override: PQCORE_RESULTS=/path make all, e.g. ../pq-core/results after `make results`)
PY ?= python3

all: verify tables figures pdf

verify:
	$(PY) scripts/verify_math.py

tables:
	$(PY) scripts/case_study.py
	$(PY) scripts/dual_anchor.py
	$(PY) scripts/timer_vs_count.py

figures: tables
	$(PY) scripts/make_figures.py

pdf: figures
	latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex

clean:
	latexmk -C
	rm -f generated/*.tex generated/*.json generated/*.txt figures/*.pdf

.PHONY: all verify tables figures pdf clean
