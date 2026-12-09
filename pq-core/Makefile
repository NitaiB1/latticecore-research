# LatticeCore prototype. On Windows without make, use scripts/run.ps1.
GO ?= go

.PHONY: all test vet bench results results-quick demo clean

all: vet test demo

vet:
	$(GO) vet ./...

test:
	$(GO) test ./...

# Go-native benchmarks (prints to stdout).
bench:
	$(GO) test -run '^$$' -bench . -benchmem ./...

# Programmatic benchmarks -> results/bench.json, sizes.json, env.json
results:
	$(GO) run ./cmd/lcbench -out results

results-quick:
	$(GO) run ./cmd/lcbench -out results -quick

demo:
	$(GO) run ./cmd/lcdemo -out results

clean:
	rm -rf results
