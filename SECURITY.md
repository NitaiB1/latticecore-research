# Security policy

## Scope

This repository holds research: two papers, their Lean 4 formalisations, the Python scripts behind paper 1's numbers, and `pq-core/`, a Go prototype. The prototype is unaudited research software. Do not use it to protect real payments or other production data.

Reports are welcome for:

- `pq-core/`: flaws in the cryptographic constructions or their implementation (composite signatures, hybrid KEM, batch signatures and anchoring, envelope encryption, webhook signing, audit log), and vulnerable dependencies.
- The papers and Lean formalisations: a proof gap, a Lean statement that does not match the paper, or a security claim that does not hold.

## Supported versions

Only the latest commit on `main` is maintained. Fixes are not backported to tags such as `v1.0`.

## Reporting a vulnerability

Report privately through GitHub: open the repository's **Security** tab and choose **Report a vulnerability** (private vulnerability reporting). Do not open a public issue for an exploitable flaw in `pq-core/`.

Include what is affected (package, file, or paper and theorem), how to reproduce it, and its impact. You should get a first reply within 14 days. Accepted reports are fixed on `main` and credited in the fix unless you ask otherwise.

Errors in the papers or Lean proofs that do not affect software can also be raised as ordinary GitHub issues.

## Dependencies

The Go module's dependencies are pinned in `pq-core/go.mod` and `pq-core/go.sum`, and CI runs `govulncheck` on every push. The Python dependencies of `paper/scripts/` are pinned in `paper/requirements.txt`.
