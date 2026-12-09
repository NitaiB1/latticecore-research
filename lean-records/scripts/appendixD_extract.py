#!/usr/bin/env python3
"""Extract the RFC 10073 Appendix D message-representative examples from the RFC plain text
and emit Lean byte literals for `LeanRecords/Rfc10073/AppendixD.lean`.

Usage: python3 -I appendixD_extract.py <rfc10073.txt> <Encoding.lean> <out_literals.lean>
(rfc10073.txt is the RFC's plain text, https://www.rfc-editor.org/rfc/rfc10073.txt;
Encoding.lean is LeanRecords/Rfc10073/Encoding.lean.)

Nothing is typed by hand: every byte comes from parsing the RFC text (hex dumps are wrapped
across lines; a dump continues on following lines that consist only of hex digits). The script
also checks, in Python:
  * SHA-512(00 01 ... 09) == printed PH(M) == the digest literal `sha512Example` of Encoding.lean;
  * the printed Prefix == the `rfcPrefix` literal of Encoding.lean == ASCII "CompositeAlgorithmSignatures2025";
  * printed M' == Prefix || Label || len(ctx) || ctx || PH(M) for both examples (130 and 138 bytes).
"""
import hashlib
import re
import sys
import textwrap

HEX_LINE = re.compile(r"^\s*([0-9a-fA-F]+)\s*$")


def appendix_d_lines(text):
    lines = text.split("\n")
    start = next(i for i, l in enumerate(lines) if l.startswith("Appendix D.  Message Representative Examples"))
    end = next(i for i, l in enumerate(lines) if i > start and l.startswith("Appendix E."))
    return start, lines[start:end]


def read_field(lines, i, key):
    """Value of `key:` at line i, with hex continuation lines appended (value may start on the
    next line, as for `Prefix:`)."""
    m = re.match(r"^\s*" + re.escape(key) + r":\s*(.*?)\s*$", lines[i])
    assert m, (key, lines[i])
    val = m.group(1)
    j = i + 1
    while j < len(lines) and HEX_LINE.match(lines[j]):
        val += HEX_LINE.match(lines[j]).group(1)
        j += 1
    return val


def parse_examples(lines):
    keys = ["M", "ctx", "Prefix", "Label", "len(ctx)", "ctx", "PH(M)", "M'"]
    examples = []
    i = 0
    while i < len(lines):
        if lines[i].strip() == "# Inputs:":
            ex = {}
            k = 0
            names = ["M", "ctx_in", "Prefix", "Label", "len", "ctx", "PH", "Mp"]
            j = i + 1
            while k < len(keys):
                if re.match(r"^\s*" + re.escape(keys[k]) + r":", lines[j]):
                    ex[names[k]] = (read_field(lines, j, keys[k]), j)
                    k += 1
                j += 1
            examples.append(ex)
            i = j
        else:
            i += 1
    return examples


def hexbytes(s):
    if s == "<empty>":
        return b""
    assert re.fullmatch(r"[0-9a-fA-F]*", s) and len(s) % 2 == 0, s
    return bytes.fromhex(s)


def lean_literal(name, doc, b):
    rows = [", ".join("0x%02X" % x for x in b[k:k + 12]) for k in range(0, len(b), 12)]
    body = ",\n  ".join(rows)
    doc = "\n".join(textwrap.wrap("/-- " + doc + " -/", width=100))
    return "%s\ndef %s : Bytes := [\n  %s]\n" % (doc, name, body)


def lean_list_from(src, name):
    m = re.search(r"def " + re.escape(name) + r"\b[^\[]*\[(.*?)\]", src, re.S)
    assert m, name
    return bytes(int(t, 16) for t in re.findall(r"0x([0-9A-Fa-f]{2})", m.group(1)))


def main():
    rfc_path, enc_path, out_path = sys.argv[1:4]
    text = open(rfc_path, encoding="utf-8-sig").read()
    assert "\f" not in text
    start, lines = appendix_d_lines(text)
    assert all(l.isascii() for l in lines), "non-ASCII character in Appendix D"
    exs = parse_examples(lines)
    assert len(exs) == 2, len(exs)
    enc = open(enc_path, encoding="utf-8").read()
    lib_prefix = lean_list_from(enc, "rfcPrefix")
    lib_delta0 = lean_list_from(enc, "sha512Example")
    lib_ctx = lean_list_from(enc, "ctxAppendixD")

    parsed = []
    for n, ex in enumerate(exs, 1):
        M = hexbytes(ex["M"][0])
        ctx_in = hexbytes(ex["ctx_in"][0])
        prefix = hexbytes(ex["Prefix"][0])
        label_str = ex["Label"][0]
        label = label_str.encode("ascii")
        ln = hexbytes(ex["len"][0])
        ctx = hexbytes(ex["ctx"][0])
        ph = hexbytes(ex["PH"][0])
        mp = hexbytes(ex["Mp"][0])
        print("Example %d (RFC lines: M' starts at %d)" % (n, start + 1 + ex["Mp"][1]))
        print("  M        =", M.hex(), " ctx =", ctx.hex() or "<empty>", " len(ctx) =", ln.hex())
        print("  Label    = %r (%d bytes)" % (label_str, len(label)))
        print("  |Prefix| = %d, |PH(M)| = %d, |M'| = %d" % (len(prefix), len(ph), len(mp)))
        sha = hashlib.sha512(M).digest()
        checks = {
            "M == 00 01 ... 09": M == bytes(range(10)),
            "ctx (inputs) == ctx (components)": ctx_in == ctx,
            "len(ctx) == [|ctx|]": ln == bytes([len(ctx)]),
            "SHA-512(M) == printed PH(M)": sha == ph,
            "printed PH(M) == Encoding.lean sha512Example (delta0)": ph == lib_delta0,
            "printed Prefix == Encoding.lean rfcPrefix": prefix == lib_prefix,
            "printed Prefix == ASCII 'CompositeAlgorithmSignatures2025'": prefix == b"CompositeAlgorithmSignatures2025",
            "printed M' == Prefix||Label||len(ctx)||ctx||PH(M)": mp == prefix + label + ln + ctx + ph,
        }
        if ctx:
            checks["printed ctx == Encoding.lean ctxAppendixD"] = ctx == lib_ctx
        for k, v in checks.items():
            print("  [%s] %s" % ("OK" if v else "FAIL", k))
            assert v, k
        parsed.append(dict(prefix=prefix, label=label, ctx=ctx, ph=ph, mp=mp, label_str=label_str))

    a, b = parsed
    assert a["prefix"] == b["prefix"] and a["label"] == b["label"] and a["ph"] == b["ph"]
    assert len(a["mp"]) == 130 and len(b["mp"]) == 138
    out = [
        lean_literal("prefixD", "RFC 10073 Appendix D, the printed Prefix (32 bytes; identical in both examples).",
                     a["prefix"]),
        lean_literal("labelD", "RFC 10073 Appendix D, the printed Label `%s` as its %d ASCII bytes "
                     "(identical in both examples)." % (a["label_str"], len(a["label"])), a["label"]),
        lean_literal("ctxD", "RFC 10073 Appendix D, the context string of the second example (8 bytes).",
                     b["ctx"]),
        lean_literal("phD", "RFC 10073 Appendix D, the printed `PH(M)` for `M = 00 01 … 09` (64 bytes; "
                     "identical in both examples).", a["ph"]),
        lean_literal("mPrimeDEmpty", "RFC 10073 Appendix D, first example (empty `ctx`): the printed `M'` "
                     "(130 bytes).", a["mp"]),
        lean_literal("mPrimeDCtx", "RFC 10073 Appendix D, second example (8-byte `ctx`): the "
                     "printed `M'` (138 bytes).", b["mp"]),
    ]
    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(out))
    print("All checks passed; wrote", out_path)


if __name__ == "__main__":
    main()
