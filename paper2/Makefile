# Build the paper from this folder:  make
# LaTeX only: paper 2 has no generated tables, figures or benchmark inputs.
# The Lean development it describes is built and checked in ../lean-records
# (lake build --wfail && python3 scripts/check_axioms.py), not here.

all: pdf

pdf:
	latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex

clean:
	latexmk -C

.PHONY: all pdf clean
