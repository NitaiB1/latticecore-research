"""Generate the parameter, batching and South African case-study tables.

Outputs (relative to the paper folder):
  generated/tab_sizes.tex, generated/tab_batching.tex, generated/tab_storage.tex,
  generated/tab_qr.tex, generated/case_study.json, generated/case_macros.tex

Volume inputs (see Section 6 of the paper for provenance): calendar-year 2025
volumes stated by the SARB Governor, speech of 20 October 2026, footnotes 6-7:
  * PayShap: 507 million transactions (R485.6 bn);
  * EFT credit: 1.36 billion transactions;
  * cards: 8.47 billion transactions.
Results scale linearly in the annual volume Lambda.
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from params import (GENERATED, H_BYTES, KEMS, SIGS, COMPOSITE_H1, HYBRID_H1,  # noqa: E402
                    SUITE_SIGS, clog2, constrained_opt, cost_ceiling,
                    max_batch_for_delay, n_opt, n_opt_set, x_star)

SECONDS_PER_YEAR = 365.25 * 86400
RETENTION_YEARS = 5  # FIC Act s23 minimum record-keeping period
VOLUMES = {          # calendar year 2025, SARB Governor's speech, 20 Oct 2026
    "PayShap": 507e6,
    "EFT credit": 1.36e9,
    "Cards": 8.47e9,
}
QR_PAYLOAD = 128  # illustrative payment-request payload (bytes)
DELAY_BUDGET_S = 1.0


def fmt_int(x: int) -> str:
    return f"{x:,}".replace(",", "\\,")


def tab_sizes() -> str:
    rows = []
    for s in SIGS + [COMPOSITE_H1]:
        sk = fmt_int(s.sk) if s.sk is not None else "--"
        rows.append(f"{s.name} & {s.nist_level} & {fmt_int(s.pk)} & {sk} & {fmt_int(s.sig)} \\\\")
    krows = [f"{k.name} & & {fmt_int(k.pk)} & {fmt_int(k.sk)} & {fmt_int(k.ct)} / {k.ss} \\\\" for k in KEMS]
    krows.append(f"X-Wing (X25519+ML-KEM-768) & & {fmt_int(HYBRID_H1.pk)} & 32$^\\dagger$ & "
                 f"{fmt_int(HYBRID_H1.ct)} / {HYBRID_H1.ss} \\\\")
    return (
        "\\begin{table}[t]\\centering\\small\n"
        "\\caption{Object sizes in bytes. Signature schemes: FIPS~204 (ML-DSA), Falcon specification v1.2 "
        "(FN-DSA, to be specified in FIPS~206, not yet published), RFC~8032 (Ed25519). KEMs: FIPS~203 (ML-KEM), RFC~7748 (X25519), "
        "X-Wing (Internet-Draft -11). The composite row is a component sum and excludes implementation framing. "
        f"$^\\dagger$X-Wing stores a 32-byte seed; the expanded decapsulation key is {fmt_int(HYBRID_H1.sk)}\\,B.}}"
        "\\label{tab:sizes}\n"
        "\\begin{tabular}{lrrrr}\\toprule\n"
        "Signature scheme & NIST cat. & $|pk|$ & $|sk|$ & $|\\sigma|$ \\\\ \\midrule\n"
        + "\n".join(rows) + "\n\\midrule\n"
        "KEM & & $|ek|$ & $|dk|$ & $|ct|$ / $|ss|$ \\\\ \\midrule\n"
        + "\n".join(krows)
        + "\n\\bottomrule\\end{tabular}\\end{table}\n"
    )


def batching_rows():
    out = []
    for s in SIGS + [COMPOSITE_H1]:
        for label, S in (("$|\\sigma|$", s.sig), ("$|\\sigma|+|pk|$", s.sig + s.pk)):
            n = n_opt(S, H_BYTES)
            ties = sorted(n_opt_set(S, H_BYTES))
            c = float(cost_ceiling(n, S, H_BYTES))
            out.append(dict(scheme=s.name, S_kind=label, S=S, ratio=S / H_BYTES, xstar=x_star(S, H_BYTES),
                            nopt=n, ties=ties, copt=c, c1=S, gain=S / c))
    return out


def tab_batching(rows) -> str:
    body = []
    for r in rows:
        nstr = ",\\,".join(str(t) for t in r["ties"])
        body.append(f"{r['scheme']} & {r['S_kind']} & {fmt_int(r['S'])} & {r['xstar']:.1f} & {nstr} & "
                    f"{r['copt']:.1f} & {r['gain']:.1f}$\\times$ \\\\")
    return (
        "\\begin{table}[t]\\centering\\small\n"
        "\\caption{Optimal Merkle batch sizes in regime R2 (individually verifiable records, padded trees) with $h=32$. "
        "$x^\\star=S\\ln 2/h$ is the continuous optimum; $n_{\\mathrm{opt}}$ is the exact discrete optimum "
        "from Theorem~\\ref{thm:batch} (two values indicate a tie); $c^\\star=c(n_{\\mathrm{opt}})$ in bytes per record; "
        "gain $=c(1)/c^\\star$. Unpadded trees have the same optimum value (Theorem~\\ref{thm:unpadded}).}\\label{tab:batching}\n"
        "\\begin{tabular}{llrrrrr}\\toprule\n"
        "Scheme & $S$ counts & $S$ & $x^\\star$ & $n_{\\mathrm{opt}}$ & $c^\\star$ & gain \\\\ \\midrule\n"
        + "\n".join(body) + "\n\\bottomrule\\end{tabular}\\end{table}\n"
    )


def storage_rows():
    out = []
    for suite, s in SUITE_SIGS.items():
        S = s.sig  # verification key stored once per signer: amortised to ~0
        for vlabel, V in VOLUMES.items():
            lam = V / SECONDS_PER_YEAR
            recs = V * RETENTION_YEARS
            n2 = n_opt(S, H_BYTES)
            c2 = float(cost_ceiling(n2, S, H_BYTES))
            N = max_batch_for_delay(lam, DELAY_BUDGET_S)
            c1 = S / N
            out.append(dict(suite=suite, volume=vlabel, V=V, lam=lam, S=S,
                            unbatched_TB=recs * S / 1e12, unbatched_TB_per_year=V * S / 1e12,
                            r2_n=n2, r2_c=c2, r2_TB=recs * c2 / 1e12,
                            r1_N=N, r1_c=c1, r1_TB=recs * c1 / 1e12,
                            bw_per_1000tps_MBps=1000 * S / 1e6))
    return out


def tab_storage(rows) -> str:
    vols = list(VOLUMES)

    def cell(suite, v, key):
        return next(r for r in rows if r["suite"] == suite and r["volume"] == v)[key]
    lines = []
    for suite in SUITE_SIGS:
        s = SUITE_SIGS[suite]
        lines.append(f"\\multicolumn{{5}}{{l}}{{\\textit{{{suite}}}: $S=|\\sigma|={fmt_int(s.sig)}$\\,B}} \\\\")
        lines.append("\\quad R0 (one signature per record) & "
                     + " & ".join(f"{cell(suite, v, 'unbatched_TB'):.2f}" for v in vols) + f" & {s.sig:.0f} \\\\")
        lines.append("\\quad R1 (whole batches kept), $D\\le 1$\\,s & "
                     + " & ".join(f"{cell(suite, v, 'r1_TB'):.3f}" for v in vols)
                     + " & " + "/".join(f"{cell(suite, v, 'r1_c'):.1f}" for v in vols) + " \\\\")
        r2c = cell(suite, vols[0], 'r2_c')
        r2n = cell(suite, vols[0], 'r2_n')
        lines.append(f"\\quad R2 (per-record proofs), $n={r2n}$ & "
                     + " & ".join(f"{cell(suite, v, 'r2_TB'):.2f}" for v in vols) + f" & {r2c:.1f} \\\\")
    head = " & ".join(vols)
    return (
        "\\begin{table}[t]\\centering\\small\n"
        f"\\caption{{Authentication-tag storage (decimal terabytes) over a {RETENTION_YEARS}-year retention horizon "
        "(FIC Act s23 minimum), one signature per record, at 2025 annual volumes: PayShap 507\\,m, "
        "EFT credit 1.36\\,bn and cards 8.47\\,bn transactions~\\cite{kganyago2026}. "
        "R1: batches are retained whole and records are re-proved from them, count-triggered with mean "
        "batching delay at most 1\\,s at the average arrival rate (Lemma~\\ref{lem:delay}). "
        "R2: each record keeps its own authentication path (padded tree, Theorem~\\ref{thm:batch}). "
        "Last column: bytes per record (for R1, per volume). Payloads are excluded.}\\label{tab:storage}\n"
        "\\setlength{\\tabcolsep}{4pt}\n"
        "\\begin{tabular}{lrrrr}\\toprule\n"
        f"Suite / regime & {head} & B/record \\\\ \\midrule\n"
        + "\n".join(lines) + "\n\\bottomrule\\end{tabular}\\end{table}\n"
    )


def _qr_fits(nbytes: int, version: int, ecc: str) -> bool:
    import qrcode
    from qrcode.constants import ERROR_CORRECT_L, ERROR_CORRECT_M
    level = {"L": ERROR_CORRECT_L, "M": ERROR_CORRECT_M}[ecc]
    data = bytes((i * 131 + 7) % 256 | 0x80 for i in range(nbytes))  # force byte mode
    q = qrcode.QRCode(version=version, error_correction=level, border=0)
    q.add_data(qrcode.util.QRData(data, mode=qrcode.util.MODE_8BIT_BYTE))
    try:
        q.make(fit=False)
        return True
    except Exception:
        return False


def qr_min_version(nbytes: int, ecc: str) -> int | None:
    for v in range(1, 41):
        if _qr_fits(nbytes, v, ecc):
            return v
    return None


def qr_capacity(version: int, ecc: str) -> int:
    lo, hi = 0, 4000
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if _qr_fits(mid, version, ecc):
            lo = mid
        else:
            hi = mid - 1
    return lo


def qr_rows():
    rows = []
    cap40 = qr_capacity(40, "L")
    for s in SIGS + [COMPOSITE_H1]:
        total = s.sig + QR_PAYLOAD
        # Structured Append: 20-bit header per symbol (ISO/IEC 18004), so each
        # 40-L symbol carries at most cap40 - 3 bytes of the split message.
        nsym = math.ceil(total / (cap40 - 3))
        rows.append(dict(scheme=s.name, sig=s.sig, total=total,
                         vL_sig=qr_min_version(s.sig, "L"),
                         vL=qr_min_version(total, "L"), vM=qr_min_version(total, "M"),
                         symbols_40L=nsym))
    return rows


def tab_qr(rows) -> str:
    def v(x):
        return str(x) if x is not None else "none"
    body = "\n".join(
        f"{r['scheme']} & {fmt_int(r['sig'])} & {v(r['vL_sig'])} & {fmt_int(r['total'])} & {v(r['vL'])} & "
        f"{v(r['vM'])} & {r['symbols_40L']} \\\\" for r in rows)
    return (
        "\\begin{table}[t]\\centering\\small\n"
        "\\caption{Smallest single QR Code symbol version (byte mode) that holds the signature alone, and the signature "
        f"plus an illustrative {QR_PAYLOAD}-byte payment-request payload, at error-correction levels L and M; "
        "``none'' means no single symbol suffices. Last column: version-40-L symbols needed with Structured Append "
        "(which allows up to 16). Computed by encoding with an ISO/IEC~18004 implementation (Python \\texttt{qrcode}).}"
        "\\label{tab:qr}\n"
        "\\setlength{\\tabcolsep}{4pt}\n"
        "\\begin{tabular}{lrrrrrr}\\toprule\n"
        " & & $\\sigma$ only & \\multicolumn{3}{c}{$\\sigma$ + payload} & \\\\ \\cmidrule(lr){3-3}\\cmidrule(lr){4-6}\n"
        "Scheme & $|\\sigma|$ & min.\\ ver.\\ (L) & bytes & min.\\ ver.\\ (L) & min.\\ ver.\\ (M) & 40-L symbols \\\\ \\midrule\n"
        + body + "\n\\bottomrule\\end{tabular}\\end{table}\n"
    )


def independent_recheck(storage, batching) -> None:
    """Recompute key numbers with a different code path (plain loops)."""
    for r in batching:
        S = r["S"]
        best = min(range(1, 4 * math.ceil(S / H_BYTES) + 8),
                   key=lambda n: (S / n + H_BYTES * math.ceil(math.log2(n)) if n > 1 else S, n))
        assert abs((S / best + H_BYTES * clog2(best)) - r["copt"]) < 1e-9, (r, best)
    for r in storage:
        recs = r["V"] * RETENTION_YEARS
        assert abs(recs * r["S"] / 1e12 - r["unbatched_TB"]) < 1e-9
        assert abs(r["lam"] - r["V"] / (365.25 * 24 * 3600)) < 1e-9
        assert r["r1_N"] == int(math.floor(1 + 2 * r["lam"] * DELAY_BUDGET_S + 1e-12))


def case_macros(storage, qr) -> str:
    """Numbers quoted in the running text, generated so text and tables agree."""
    from verify_math import time_triggered_formula
    S = SUITE_SIGS["LC-H1"].sig
    lam = VOLUMES["PayShap"] / SECONDS_PER_YEAR
    D = 2.0
    n_ct = max_batch_for_delay(lam, D)
    best = min(constrained_opt(S, H_BYTES, n_ct))
    c_tt = time_triggered_formula(S, H_BYTES, lam, 2 * D)
    c_ct = float(cost_ceiling(best, S, H_BYTES))
    st = {(r["suite"], r["volume"]): r for r in storage}
    qrd = {r["scheme"]: r for r in qr}
    m = {
        "LamPayShap": f"{lam:.1f}",
        "LamEFT": f"{VOLUMES['EFT credit'] / SECONDS_PER_YEAR:.0f}",
        "LamCard": f"{VOLUMES['Cards'] / SECONDS_PER_YEAR:.0f}",
        "ExDelay": f"{D:.0f}",
        "ExNct": str(n_ct),
        "ExNbest": str(best),
        "ExCct": f"{c_ct:.1f}",
        "ExCtt": f"{c_tt:.1f}",
        "HoneCardRzero": f"{st[('LC-H1', 'Cards')]['unbatched_TB']:.0f}",
        "HoneCardRzeroYr": f"{st[('LC-H1', 'Cards')]['unbatched_TB_per_year']:.1f}",
        "HoneCardRtwo": f"{st[('LC-H1', 'Cards')]['r2_TB']:.1f}",
        "HoneCardRone": f"{st[('LC-H1', 'Cards')]['r1_TB']:.2f}",
        "HoneCardRoneB": f"{st[('LC-H1', 'Cards')]['r1_c']:.1f}",
        "HoneCardN": str(st[('LC-H1', 'Cards')]['r1_N']),
        "CzeroCardRzero": f"{st[('LC-C0', 'Cards')]['unbatched_TB']:.1f}",
        "HoneRtwoGain": f"{SUITE_SIGS['LC-H1'].sig / st[('LC-H1', 'Cards')]['r2_c']:.1f}",
        "HoneRoneGainCard": f"{SUITE_SIGS['LC-H1'].sig / st[('LC-H1', 'Cards')]['r1_c']:.0f}",
        "HoneRoneGainPS": f"{SUITE_SIGS['LC-H1'].sig / st[('LC-H1', 'PayShap')]['r1_c']:.0f}",
        "BWHone": f"{1000 * SUITE_SIGS['LC-H1'].sig / 1e6:.2f}",
        "BWPone": f"{1000 * SUITE_SIGS['LC-P1'].sig / 1e6:.2f}",
        "BWHoneCard": f"{VOLUMES['Cards'] / SECONDS_PER_YEAR * SUITE_SIGS['LC-H1'].sig / 1e6:.2f}",
        "QRcapThirtySix": fmt_int(qr_capacity(36, "L")),
        "QRcapThirtySeven": fmt_int(qr_capacity(37, "L")),
        "QRcapForty": fmt_int(qr_capacity(40, "L")),
        "QRmldsaFourFourSig": str(qrd["ML-DSA-44"]["vL_sig"]),
        "QRmldsaFourFourPay": str(qrd["ML-DSA-44"]["vL"]),
        "QRcompositeSymbols": str(qrd["Ed25519+ML-DSA-65"]["symbols_40L"]),
    }
    return "\n".join(f"\\newcommand{{\\{k}}}{{{v}}}" for k, v in m.items()) + "\n"


def main() -> None:
    GENERATED.mkdir(parents=True, exist_ok=True)
    batching = batching_rows()
    storage = storage_rows()
    qr = qr_rows()
    independent_recheck(storage, batching)
    (GENERATED / "tab_sizes.tex").write_text(tab_sizes())
    (GENERATED / "tab_batching.tex").write_text(tab_batching(batching))
    (GENERATED / "tab_storage.tex").write_text(tab_storage(storage))
    (GENERATED / "tab_qr.tex").write_text(tab_qr(qr))
    (GENERATED / "case_study.json").write_text(json.dumps(
        dict(batching=batching, storage=storage, qr=qr, retention_years=RETENTION_YEARS,
             delay_budget_s=DELAY_BUDGET_S, qr_payload=QR_PAYLOAD, volumes=VOLUMES), indent=2))
    (GENERATED / "case_macros.tex").write_text(case_macros(storage, qr))
    for r in storage:
        print(f"{r['suite']:6s} {r['volume']:12s} lam={r['lam']:8.2f}/s  R0={r['unbatched_TB']:8.2f}TB "
              f"R1(N={r['r1_N']})={r['r1_TB']:7.3f}TB  R2(n={r['r2_n']})={r['r2_TB']:7.2f}TB")
    for r in qr:
        print("QR", r)
    print((GENERATED / "case_macros.tex").read_text())


if __name__ == "__main__":
    main()
