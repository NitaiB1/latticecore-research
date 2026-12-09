# Referee reports

These reports were written on 8–9 December 2026 by separate AI agents, each reviewing work it had not written: the Lean formalisations against the papers (clause by clause), and each paper as a whole. They are not human peer reviews. Both papers' AI-assistance disclosures describe how they were used.

Every finding marked blocker or should-fix in the reports written before the two final pre-release reports was fixed, or is stated as a limitation in the paper concerned; the later reports record what changed. The final reports (`paper1-final-referee.md`, `paper2-final-referee.md`) also list items that belong to the author or to the release (the author's statement in each paper and the release tag `v1.0`); the section "Fixes applied (9 Dec)" at the end of `paper1-final-referee.md` records how each of its findings was resolved or why it is still open. The reports are kept as they were written, apart from shortened tool paths and that appended section. They sometimes name working notes, scratch files (`drafts/`) and planning documents that are not part of this repository. Commit hashes and CI run numbers in the reports refer to the development repository, which is not public.

| Report | Scope |
|---|---|
| `lean-batching-referee.md` | `prop:smooth`, `thm:batch`, `cor:bounds` (natural-number files) |
| `lean-batching-wave1-referee.md` | `RealOptimum`, `DualCost`, `CostModel`, `Trees` |
| `unpadded-latency-referee.md` | `Unpadded` (`thm:unpadded` (b)–(d), `thm:latency`) |
| `delay-timer-referee.md` | `Delay`, `Timer` |
| `poissonprocess-referee.md` | `PoissonProcess` |
| `failrange-referee.md` | exact failure range of `thm:batch` (`nopt_not_mem_floor_ceil_iff`) |
| `gaps-referee.md` | RFC 10073 Appendix D bytes, `prop:dual` second sentence, `thm:beuf` query count, literal-PST attack |
| `composite-referee.md` | `thm:composite`, `prop:suf`, `prop:strip` |
| `dualanchorp1-referee.md` | `prop:dual` |
| `paper1-full-referee.md` | paper 1 as a whole |
| `paper1-final-referee.md` | paper 1 before posting: changes since the full report, then the whole paper again |
| `lean-records-referee.md` | paper 2, result 1 (Merkle batch signatures, dual anchoring) |
| `rfc10073-referee.md` | paper 2, result 2 (RFC 10073 composite) |
| `renewal-referee.md` | paper 2, result 3 (renewal chains) |
| `paper2-full-referee.md` | paper 2 as a whole |
| `paper2-ref10-status.md` | how each finding of the paper 2 report was resolved |
| `paper2-reref-20261209.md` | re-review of those fixes |
| `paper2-final-referee.md` | paper 2 before posting |
