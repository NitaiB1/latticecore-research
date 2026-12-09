"""Dual anchoring of Merkle batch roots (Section 6 of the paper).

Each batch root is signed by a primary (lattice) scheme with per-signature
overhead S1 and by an independent anchor scheme with overhead S2. In regime R2
with padded trees the per-record cost is c_{S1+S2}(n); the extra cost of the
anchor at the respective optima is Delta = F(S1+S2) - F(S1), F(S) = min_n c_S(n).

Corollary (dual anchoring): for S1/h > 1,
    | Delta - h*log2(1 + S2/S1) | <= (1 - log2(e ln 2)) h  (< 0.0861 h).

Outputs (relative to the paper folder):
  generated/tab_dual.tex, generated/dual_macros.tex, generated/dual.json

Sizes (bytes; public keys cached, so S = |sigma|):
  * SLH-DSA: FIPS 205, Table 2 (signature sizes of the "s" and "f" sets).
  * LMS: RFC 8554 / NIST SP 800-208. LMS signature = 4 + LM-OTS sig + 4 + m*h_tree,
    LM-OTS sig = 4 + n*(p+1). For LMS_SHA256_M32_H20 with LMOTS_SHA256_N32_W8
    (n = m = 32, p = 34): 4 + 1124 + 4 + 640 = 1772. A single-level HSS
    signature adds a 4-byte level count (not included). A two-level HSS signature
    (RFC 8554, Section 6) is 4 + (LMS sig + LMS public key) + LMS sig = 3604 bytes
    for H20/H20 with W8, with an LMS public key of 4 + 4 + 16 + 32 = 56 bytes.
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from params import GENERATED, cost_ceiling, n_opt  # noqa: E402

EPS = 1 - math.log2(math.e * math.log(2))  # 0.08607...


def lms_sig(n: int, p: int, h_tree: int, m: int | None = None) -> int:
    m = n if m is None else m
    return 4 + (4 + n * (p + 1)) + 4 + m * h_tree


PRIMARY = {
    "LC-H1 composite": 64 + 3309,   # Ed25519 + ML-DSA-65
    "ML-DSA-87 (LC-P1)": 4627,
}
ANCHORS = {
    "SLH-DSA-128s": 7856,
    "SLH-DSA-128f": 17088,
    "SLH-DSA-192s": 16224,
    "SLH-DSA-256s": 29792,
    "LMS H20/W8": lms_sig(32, 34, 20),
    "LMS H20/W4": lms_sig(32, 67, 20),
    "HSS L2 H20/W8": 4 + (lms_sig(32, 34, 20) + 56) + lms_sig(32, 34, 20),
}
assert ANCHORS["LMS H20/W8"] == 1772 and ANCHORS["LMS H20/W4"] == 2828
assert ANCHORS["HSS L2 H20/W8"] == 3604


def F(S: int, h: int) -> tuple[int, float]:
    n = n_opt(S, h)
    return n, float(cost_ceiling(n, S, h))


def rows(h: int):
    out = []
    for pname, S1 in PRIMARY.items():
        n1, c1 = F(S1, h)
        for aname, S2 in ANCHORS.items():
            n12, c12 = F(S1 + S2, h)
            delta = c12 - c1
            pred = h * math.log2(1 + S2 / S1)
            assert abs(delta - pred) <= EPS * h + 1e-9, (pname, aname, h)
            out.append(dict(primary=pname, anchor=aname, h=h, S1=S1, S2=S2,
                            n1=n1, c1=c1, n12=n12, c12=c12, delta=delta,
                            pred=pred, rel=delta / c1, r0_extra=S2))
    return out


def tex_table(rs) -> str:
    lines = [
        r"\begin{table}[t]\centering\footnotesize\setlength{\tabcolsep}{4pt}",
        r"\caption{Dual anchoring in regime R2 with padded trees: each batch root is signed by the primary scheme and by a hash-based anchor (public keys cached). $n$ and $c^\star$ are the optima of Theorem~\ref{thm:batch} for $S_1$ alone and for $S_1+S_2$; $\Delta$ is the extra cost per record and $h\log_2(1+S_2/S_1)$ the prediction of Corollary~\ref{cor:dual}, which bounds the difference by $0.0861h$. The last column is the extra cost without batching (R0). Bytes per record.}\label{tab:dual}",
        r"\begin{tabular}{llrrrrrrrr}\toprule",
        r"Primary & Anchor & $h$ & $S_2$ & $n_1$ & $c^\star_1$ & $n_{12}$ & $c^\star_{12}$ & $\Delta$ ($h\log_2(1{+}\rho)$) & R0 extra \\ \midrule",
    ]
    last = None
    for r in rs:
        if last is not None and (r["primary"], r["h"]) != last:
            lines.append(r"\midrule")
        last = (r["primary"], r["h"])
        lines.append(
            f"{r['primary']} & {r['anchor']} & {r['h']} & {r['S2']:,} & {r['n1']} & {r['c1']:.1f} & "
            f"{r['n12']:,} & {r['c12']:.1f} & {r['delta']:.1f} ({r['pred']:.1f}) & {r['r0_extra']:,} \\\\"
            .replace(",", "\\,"))
    lines += [r"\bottomrule\end{tabular}\end{table}", ""]
    return "\n".join(lines)


def macros(rs) -> str:
    def get(p, a, h):
        return next(r for r in rs if r["primary"] == p and r["anchor"] == a and r["h"] == h)
    a = get("LC-H1 composite", "SLH-DSA-128s", 32)
    b = get("ML-DSA-87 (LC-P1)", "LMS H20/W8", 32)
    c = get("ML-DSA-87 (LC-P1)", "LMS H20/W8", 48)
    d = get("LC-H1 composite", "SLH-DSA-256s", 32)
    e = get("ML-DSA-87 (LC-P1)", "HSS L2 H20/W8", 32)
    m = {
        "DualPoneHssDelta": f"{e['delta']:.1f}", "DualPoneHssRel": f"{100 * e['rel']:.0f}",
        "DualEps": f"{EPS:.4f}",
        "DualHoneSlhNone": str(a["n1"]), "DualHoneSlhCone": f"{a['c1']:.1f}",
        "DualHoneSlhN": str(a["n12"]), "DualHoneSlhC": f"{a['c12']:.1f}",
        "DualHoneSlhDelta": f"{a['delta']:.1f}", "DualHoneSlhPred": f"{a['pred']:.1f}",
        "DualHoneSlhRel": f"{100 * a['rel']:.0f}",
        "DualHoneSlhBigDelta": f"{d['delta']:.1f}", "DualHoneSlhBigRel": f"{100 * d['rel']:.0f}",
        "DualPoneLmsDelta": f"{b['delta']:.1f}", "DualPoneLmsRel": f"{100 * b['rel']:.0f}",
        "DualPoneLmsHDelta": f"{c['delta']:.1f}", "DualPoneLmsHC": f"{c['c12']:.1f}",
        "DualPoneLmsHN": f"{c['n12']:,}".replace(",", "\\,"),
    }
    return "".join(f"\\newcommand{{\\{k}}}{{{v}}}\n" for k, v in m.items())


def main() -> None:
    rs = rows(32) + [r for r in rows(48) if r["primary"].startswith("ML-DSA-87")
                          and r["anchor"] in ("SLH-DSA-128s", "LMS H20/W8", "HSS L2 H20/W8")]
    GENERATED.mkdir(exist_ok=True)
    (GENERATED / "tab_dual.tex").write_text(tex_table(rs))
    (GENERATED / "dual_macros.tex").write_text(macros(rs))
    (GENERATED / "dual.json").write_text(json.dumps(rs, indent=1))
    for r in rs:
        print(f"{r['primary']:18s} + {r['anchor']:13s} h={r['h']}: n {r['n1']}->{r['n12']}, "
              f"c* {r['c1']:.1f}->{r['c12']:.1f}, Delta={r['delta']:.1f} (pred {r['pred']:.1f}, +{100*r['rel']:.0f}%)")


if __name__ == "__main__":
    main()
