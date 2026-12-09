#!/usr/bin/env python3
"""Fail unless every theorem in scripts/PrintAxioms.lean uses only the standard axioms.

Runs `lake env lean scripts/PrintAxioms.lean` from the lean-batching folder and checks
that each `#print axioms` line produced a report whose axioms are a subset of
{propext, Classical.choice, Quot.sound}. `sorryAx` or any new axiom fails the check,
and so does a missing report (for example a theorem name that no longer exists).

Paths are relative to this file, so it runs the same in CI, in the cloud workspace
and on a Mac:  python3 scripts/check_axioms.py
"""
import re
import subprocess
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROOT = Path(__file__).resolve().parent.parent
SCRIPT = Path("scripts") / "PrintAxioms.lean"


FORBIDDEN_TOKENS = re.compile(r"\b(sorry|admit|native_decide)\b")
AXIOM_DECL = re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\s", flags=re.M)


def strip_comments(text: str) -> str:
    """Remove Lean line comments (--) and nested block comments (/- -/), keeping newlines."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j == -1 else j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def scan_sources() -> bool:
    """Return True if no sorry/admit/native_decide or axiom declaration appears outside comments."""
    files = sorted((ROOT / "LeanBatching").rglob("*.lean")) + [ROOT / "LeanBatching.lean"]
    clean = True
    for path in files:
        code = strip_comments(path.read_text())
        for lineno, line in enumerate(code.splitlines(), 1):
            if FORBIDDEN_TOKENS.search(line) or AXIOM_DECL.match(line):
                print(f"check_axioms: {path.relative_to(ROOT)}:{lineno}: {line.strip()}",
                      file=sys.stderr)
                clean = False
    return clean


def main() -> int:
    if not scan_sources():
        print("check_axioms: forbidden token or axiom declaration in sources", file=sys.stderr)
        return 1
    source = (ROOT / SCRIPT).read_text()
    names = re.findall(r"^#print axioms\s+(\S+)", source, flags=re.M)
    if not names:
        print("check_axioms: no `#print axioms` lines found", file=sys.stderr)
        return 1

    proc = subprocess.run(
        ["lake", "env", "lean", str(SCRIPT)],
        cwd=ROOT, capture_output=True, text=True,
    )
    out = proc.stdout + proc.stderr
    print(out)
    if proc.returncode != 0:
        print("check_axioms: lean exited with an error", file=sys.stderr)
        return 1

    reports = {}
    # Names may themselves contain primes (e.g. foo'), so anchor on the line ends.
    for m in re.finditer(r"^'(.*)' depends on axioms: \[([^\]]*)\]\s*$", out, flags=re.M):
        reports[m.group(1)] = {a.strip() for a in m.group(2).split(",") if a.strip()}
    for m in re.finditer(r"^'(.*)' does not depend on any axioms\s*$", out, flags=re.M):
        reports[m.group(1)] = set()

    failed = False
    for name in names:
        if name not in reports:
            print(f"check_axioms: no axiom report for {name}", file=sys.stderr)
            failed = True
            continue
        extra = reports[name] - ALLOWED
        if extra:
            print(f"check_axioms: {name} uses {sorted(extra)}", file=sys.stderr)
            failed = True
    if failed:
        return 1
    print(f"check_axioms: OK, {len(names)} theorems use only {sorted(ALLOWED)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
