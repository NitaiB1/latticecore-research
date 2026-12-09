"""Figures and benchmark tables.

Reads the prototype's measurements from  ../pq-core/results-xeon2-20261208/{bench,sizes,env}.json
(relative to the paper folder; override with the environment variable
PQCORE_RESULTS=/path/to/results). If they are absent, clearly marked
placeholders are written instead so the paper still compiles.

Outputs: figures/fig_batching.pdf, figures/fig_storage.pdf, figures/fig_bench.pdf,
         generated/tab_bench.tex, generated/bench_macros.tex
"""
from __future__ import annotations

import json
import math
import os
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

sys.path.insert(0, str(Path(__file__).resolve().parent))
from params import (FIGURES, GENERATED, H_BYTES, PAPER, SIG, COMPOSITE_H1,  # noqa: E402
                    SUITE_SIGS, clog2, n_opt, x_star)

# Default: the committed benchmark run (2-vCPU Xeon, 8 Dec 2026). Override with PQCORE_RESULTS.
RESULTS = Path(os.environ.get("PQCORE_RESULTS", PAPER.parent / "pq-core" / "results-xeon2-20261208"))
plt.rcParams.update({"font.size": 8, "font.family": "serif", "axes.grid": True, "grid.alpha": 0.3,
                     "figure.dpi": 150})


def fig_batching() -> None:
    fig, ax = plt.subplots(figsize=(3.4, 2.3))
    ns = range(1, 1025)
    for s, style in ((COMPOSITE_H1, "-"), (SIG["ML-DSA-87"], "--"), (SIG["Falcon-512"], ":")):
        S = s.sig
        c = [S / n + H_BYTES * clog2(n) for n in ns]
        ax.step(list(ns), c, where="post", linestyle=style, linewidth=1, label=f"{s.name} (S={S})")
        xs = [1 + i * 0.25 for i in range(4093)]
        ax.plot(xs, [S / x + H_BYTES * math.log2(x) for x in xs], linestyle=style, linewidth=0.5, color="grey")
        n = n_opt(S, H_BYTES)
        ax.plot([n], [S / n + H_BYTES * clog2(n)], "o", markersize=3, color="black")
        ax.axvline(x_star(S, H_BYTES), linewidth=0.4, color="grey", linestyle=style)
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.set_xlabel("batch size $n$")
    ax.set_ylabel("bytes per record $c(n)$")
    ax.legend(fontsize=6, loc="upper right")
    fig.tight_layout()
    fig.savefig(FIGURES / "fig_batching.pdf")
    plt.close(fig)


def fig_storage() -> None:
    cs = json.loads((GENERATED / "case_study.json").read_text())
    years = cs["retention_years"]
    fig, ax = plt.subplots(figsize=(3.4, 2.3))
    Vs = [10 ** (8 + i / 20) for i in range(41)]  # 1e8 .. 1e10 per year
    colours = {"LC-C0": "tab:blue", "LC-H1": "tab:red", "LC-P1": "tab:green"}
    for suite, s in SUITE_SIGS.items():
        S = s.sig
        n2 = n_opt(S, H_BYTES)
        c2 = S / n2 + H_BYTES * clog2(n2)
        ax.plot(Vs, [V * years * S / 1e12 for V in Vs], color=colours[suite], linewidth=1, label=f"{suite} R0")
        ax.plot(Vs, [V * years * c2 / 1e12 for V in Vs], color=colours[suite], linewidth=1, linestyle="--",
                label=f"{suite} R2")
    for V, lab in ((507e6, "PayShap"), (1.36e9, "EFT credit"), (8.47e9, "Cards")):
        ax.axvline(V, color="grey", linewidth=0.5)
        ax.text(V * 1.05, 0.02, lab, fontsize=6, rotation=90, va="bottom")
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlabel("annual volume $\\Lambda$ (transactions/yr)")
    ax.set_ylabel(f"TB over {years} years")
    ax.legend(fontsize=5.5, ncol=2, loc="upper left")
    fig.tight_layout()
    fig.savefig(FIGURES / "fig_storage.pdf")
    plt.close(fig)


def load_results():
    try:
        bench = json.loads((RESULTS / "bench.json").read_text())
        sizes = json.loads((RESULTS / "sizes.json").read_text())
        env = json.loads((RESULTS / "env.json").read_text())
        return bench, sizes, env
    except FileNotFoundError:
        return None


def lookup(bench, scheme, op, group=None):
    for r in bench["results"]:
        name = r.get("scheme")
        if name == scheme and r.get("op") == op and (group is None or r.get("group") == group):
            return r
    return None


def tex_escape(s: str) -> str:
    return s.replace("_", "\\_").replace("%", "\\%")


def bench_outputs(res) -> None:
    if res is None:
        (GENERATED / "tab_bench.tex").write_text(
            "\\begin{table}[t]\\centering\\small\\caption{\\textbf{PLACEHOLDER} -- prototype benchmark results "
            "(../pq-core/results/bench.json) were not available when this PDF was built.}\\label{tab:bench}"
            "\\fbox{PLACEHOLDER: run scripts/make\\_figures.py after the prototype benchmarks}\\end{table}\n")
        (GENERATED / "bench_macros.tex").write_text(
            "\n".join(f"\\newcommand{{\\{m}}}{{\\textbf{{[pending]}}}}" for m in
                      ["BenchGo", "BenchCPU", "BenchCores", "BenchCircl", "BenchDate", "VerC", "VerH", "VerP",
                       "SignC", "SignH", "SignP", "VerRatioCH", "TxPerCoreHThree", "SignHamort", "VerMLDSA",
                       "VerEd", "VerCiqr", "VerEdiqr", "VerHiqr", "BenchCount", "BenchRunTime"]) + "\n")
        fig, ax = plt.subplots(figsize=(3.4, 1.0))
        ax.text(0.5, 0.5, "PLACEHOLDER: benchmark data pending", ha="center", va="center")
        ax.axis("off")
        fig.savefig(FIGURES / "fig_bench.pdf")
        plt.close(fig)
        print("benchmarks: PLACEHOLDERS written")
        return

    bench, sizes, env = res
    rows = []
    prims = [("X25519", "ECDH"), ("ML-KEM-768", "Encaps"), ("ML-KEM-768", "Decaps"), ("ML-KEM-1024", "Encaps"),
             ("ML-KEM-1024", "Decaps"), ("Ed25519", "Sign"), ("Ed25519", "Verify"), ("ML-DSA-65", "Sign"),
             ("ML-DSA-65", "Verify"), ("ML-DSA-87", "Sign"), ("ML-DSA-87", "Verify"),
             ("SLH-DSA-SHAKE-128s", "Sign"), ("SLH-DSA-SHAKE-128s", "Verify")]
    for sch, op in prims:
        r = lookup(bench, sch, op, "primitive")
        if r:
            rows.append((sch, op, r["us_per_op"], r.get("us_per_op_iqr", float("nan")), r["ops_per_sec"]))
    suite_rows = []
    for suite in ("LC-C0", "LC-H1", "LC-P1"):
        for kind in ("KEM", "SIG"):
            for op in (("Encaps", "Decaps") if kind == "KEM" else ("Sign", "Verify")):
                r = lookup(bench, f"{suite} {kind}", op, "suite")
                if r:
                    suite_rows.append((f"{suite} {kind}", op, r["us_per_op"], r.get("us_per_op_iqr", float("nan")),
                                       r["ops_per_sec"]))
    comp_rows = []
    for r in bench["results"]:
        if r.get("group") == "component":
            lab = str(r.get("scheme"))
            op = str(r.get("op")) + (f" ({r['msg_bytes']}\\,B)" if r.get("msg_bytes") else "")
            comp_rows.append((lab, op, r["us_per_op"], r.get("us_per_op_iqr", float("nan")), r["ops_per_sec"]))

    def thousands(x: float) -> str:
        return f"{x:,.0f}".replace(",", "\\,")

    def block(rs):
        return "\n".join(f"{tex_escape(a)} & {b} & {c:.1f} & {q:.1f} & {thousands(d)} \\\\" for a, b, c, q, d in rs)
    go = env.get("go_version", "unknown")
    cpu = env.get("cpu_model", "unknown")
    circl = next((d["version"] for d in env.get("dependencies", []) if "circl" in d.get("module", "")), "unknown")
    tab = (
        "\\begin{table}[!htb]\\centering\\small\n"
        f"\\caption{{Single-core latency of the prototype: median over {bench.get('count', '?')} runs "
        f"(each run {tex_escape(str(bench.get('benchtime', '?')))}) of the mean time per operation from Go's benchmark harness, "
        f"with the interquartile range (IQR) across runs; ops/s $=10^6/$median. Platform: {tex_escape(cpu)}, "
        f"{env.get('num_cpu', '?')} vCPU, {tex_escape(go)}, CIRCL {tex_escape(circl)}, "
        f"{tex_escape(env.get('goos', '?'))}/{tex_escape(env.get('goarch', '?'))}. Messages are 256\\,B unless noted. "
        "Shared cloud VM: treat as indicative, not as a cross-platform benchmark.}\\label{tab:bench}\n"
        "\\begin{tabular}{llrrr}\\toprule\nPrimitive / suite & operation & median $\\mu$s & IQR & ops/s \\\\ \\midrule\n"
        + block(rows) + "\n\\midrule\n" + block(suite_rows) + "\n\\midrule\n" + block(comp_rows)
        + "\n\\bottomrule\\end{tabular}\\end{table}\n")
    (GENERATED / "tab_bench.tex").write_text(tab)

    def us(scheme, op, group):
        r = lookup(bench, scheme, op, group)
        return r["us_per_op"] if r else float("nan")
    def iqr(scheme, op, group):
        r = lookup(bench, scheme, op, group)
        return r.get("us_per_op_iqr", float("nan")) if r else float("nan")
    verC, verH, verP = us("LC-C0 SIG", "Verify", "suite"), us("LC-H1 SIG", "Verify", "suite"), us("LC-P1 SIG", "Verify", "suite")
    sigC, sigH, sigP = us("LC-C0 SIG", "Sign", "suite"), us("LC-H1 SIG", "Sign", "suite"), us("LC-P1 SIG", "Sign", "suite")
    n_h1 = n_opt(SUITE_SIGS["LC-H1"].sig, H_BYTES)
    macros = {
        "BenchGo": tex_escape(go), "BenchCPU": tex_escape(cpu), "BenchCores": str(env.get("num_cpu", "?")),
        "BenchCircl": tex_escape(circl), "BenchDate": tex_escape(env.get("generated_at", "?")[:10]),
        "VerC": f"{verC:.1f}", "VerH": f"{verH:.1f}", "VerP": f"{verP:.1f}",
        "SignC": f"{sigC:.1f}", "SignH": f"{sigH:.1f}", "SignP": f"{sigP:.1f}",
        "VerRatioCH": f"{verC / verH:.2f}",
        "TxPerCoreHThree": f"{1e6 / (3 * verH):,.0f}".replace(",", "\\,"),
        "SignHamort": f"{sigH / n_h1:.1f}",
        "VerMLDSA": f"{us('ML-DSA-65', 'Verify', 'primitive'):.1f}",
        "VerEd": f"{us('Ed25519', 'Verify', 'primitive'):.1f}",
        "VerCiqr": f"{iqr('LC-C0 SIG', 'Verify', 'suite'):.1f}",
        "VerEdiqr": f"{iqr('Ed25519', 'Verify', 'primitive'):.1f}",
        "VerHiqr": f"{iqr('LC-H1 SIG', 'Verify', 'suite'):.1f}",
        "BenchCount": str(bench.get("count", "?")),
        "BenchRunTime": tex_escape(str(bench.get("benchtime", "?"))),
    }
    # SLH-DSA anchor signer (measured) and its capacity at card volume
    slh_sign = us("SLH-DSA-SHAKE-128s", "Sign", "primitive")
    slh_ver = us("SLH-DSA-SHAKE-128s", "Verify", "primitive")
    cs = json.loads((GENERATED / "case_study.json").read_text())
    lam_card = cs["volumes"]["Cards"] / (365.25 * 86400)  # same convention as case_study.py
    roots_per_core = 1e6 / slh_sign
    root_rate = lam_card / 256
    vz_no = us("ML-DSA-65 Verify + 2047xSHA-256", "no VZEROUPPER", "primitive")
    vz_yes = us("ML-DSA-65 Verify + 2047xSHA-256", "with VZEROUPPER", "primitive")
    macros.update({
        "SlhSignMs": f"{slh_sign / 1000:.0f}",
        "SlhSignIqrMs": f"{iqr('SLH-DSA-SHAKE-128s', 'Sign', 'primitive') / 1000:.0f}",
        "SlhVerUs": f"{slh_ver:.0f}",
        "SlhTwoFiveSixSignMs": f"{us('SLH-DSA-SHAKE-256s', 'Sign', 'primitive') / 1000:.0f}",
        "SlhRootsPerCore": f"{roots_per_core:.2f}",
        "CardRootRate": f"{root_rate:.2f}",
        "CardSignerUtil": f"{100 * root_rate / roots_per_core:.0f}",
        "VzNoMs": f"{vz_no / 1000:.1f}",
        "VzYesMs": f"{vz_yes / 1000:.2f}",
        "VzRatio": f"{vz_no / vz_yes:.0f}",
    })
    batches = sizes.get("batches", [])
    def per_rec(suite, n):
        for b in batches:
            if b["suite"] == suite and b["n"] == n:
                return b["per_record_encoded"]
        return float("nan")
    macros.update({
        "MeasHoneOneTwoEight": f"{per_rec('LC-H1', 128):.1f}",
        "MeasDoneTwoFiveSix": f"{per_rec('LC-D1', 256):.1f}",
        "MeasPoneOneTwoEight": f"{per_rec('LC-P1', 128):.1f}",
        "MeasDualRel": f"{100 * (per_rec('LC-D1', 256) / per_rec('LC-H1', 128) - 1):.0f}",
    })
    (GENERATED / "bench_macros.tex").write_text("\n".join(f"\\newcommand{{\\{k}}}{{{v}}}" for k, v in macros.items()) + "\n")

    # figure
    fig, axes = plt.subplots(1, 2, figsize=(6.8, 2.1))
    sig_items = [("Ed25519", "primitive"), ("ML-DSA-65", "primitive"), ("ML-DSA-87", "primitive"),
                 ("LC-H1 SIG", "suite")]
    labels = ["Ed25519", "ML-DSA-65", "ML-DSA-87", "LC-H1\ncomposite"]
    xs = range(len(sig_items))
    axes[0].bar([x - 0.2 for x in xs], [us(s, "Sign", g) for s, g in sig_items], width=0.4, label="sign",
                yerr=[iqr(s, "Sign", g) / 2 for s, g in sig_items], capsize=2)
    axes[0].bar([x + 0.2 for x in xs], [us(s, "Verify", g) for s, g in sig_items], width=0.4, label="verify",
                yerr=[iqr(s, "Verify", g) / 2 for s, g in sig_items], capsize=2)
    axes[0].set_xticks(list(xs)); axes[0].set_xticklabels(labels, fontsize=6)
    axes[0].set_ylabel("$\\mu$s / op"); axes[0].legend(fontsize=6); axes[0].set_title("signatures", fontsize=7)
    kem_items = [("X25519", "primitive"), ("ML-KEM-768", "primitive"), ("ML-KEM-1024", "primitive"), ("LC-H1 KEM", "suite")]
    klabels = ["X25519\n(ECDH)", "ML-KEM-768", "ML-KEM-1024", "LC-H1\nhybrid"]
    enc = [us("X25519", "ECDH", "primitive"), us("ML-KEM-768", "Encaps", "primitive"),
           us("ML-KEM-1024", "Encaps", "primitive"), us("LC-H1 KEM", "Encaps", "suite")]
    dec = [us("X25519", "ECDH", "primitive"), us("ML-KEM-768", "Decaps", "primitive"),
           us("ML-KEM-1024", "Decaps", "primitive"), us("LC-H1 KEM", "Decaps", "suite")]
    axes[1].bar([x - 0.2 for x in xs], enc, width=0.4, label="encaps")
    axes[1].bar([x + 0.2 for x in xs], dec, width=0.4, label="decaps")
    axes[1].set_xticks(list(xs)); axes[1].set_xticklabels(klabels, fontsize=6)
    axes[1].legend(fontsize=6); axes[1].set_title("key encapsulation", fontsize=7)
    fig.tight_layout()
    fig.savefig(FIGURES / "fig_bench.pdf")
    plt.close(fig)
    print("benchmarks: tables/figures from", RESULTS, "go:", go)


def main() -> None:
    FIGURES.mkdir(parents=True, exist_ok=True)
    GENERATED.mkdir(parents=True, exist_ok=True)
    fig_batching()
    fig_storage()
    bench_outputs(load_results())


if __name__ == "__main__":
    main()
