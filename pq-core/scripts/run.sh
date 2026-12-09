#!/usr/bin/env sh
# LatticeCore helper for macOS / Linux.
#   ./scripts/run.sh test | bench | results | results-quick | demo | all
set -eu
cd "$(dirname "$0")/.."

cmd="${1:-all}"
case "$cmd" in
  test)          go vet ./... && go test ./... ;;
  bench)         go test -run '^$' -bench . -benchmem ./... ;;
  results)       go run ./cmd/lcbench -out results ;;
  results-quick) go run ./cmd/lcbench -out results -quick ;;
  demo)          go run ./cmd/lcdemo -out results ;;
  all)           go vet ./... && go test ./... && go run ./cmd/lcdemo -out results && go run ./cmd/lcbench -out results ;;
  *) echo "usage: $0 {test|bench|results|results-quick|demo|all}" >&2; exit 2 ;;
esac
