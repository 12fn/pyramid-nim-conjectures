#!/usr/bin/env python3
"""Read out/n<N>.txt (method A output) and test the paper's Theorems 3-5, Proposition 1,
Lemma 4, Conjectures 1-3 and the conclusion of Theorem 6."""
import os, re, sys, glob
HERE = os.path.dirname(os.path.abspath(__file__))

data = {}
for f in glob.glob(os.path.join(HERE, "out", "n*.txt")):
    m = re.match(r"n(\d+)\.txt", os.path.basename(f))
    if not m:
        continue
    n = int(m.group(1))
    d = {"T": {}, "M": {}, "B": [], "GrT": None}
    with open(f) as fh:
        for line in fh:
            if line.startswith("GrT"):
                d["GrT"] = int(line.split()[2])
            elif line.startswith("Ttrunc"):
                kv = dict(x.split("=") for x in line.split()[1:])
                d["T"][int(kv["j"])] = int(kv["gr"])
            elif line.startswith("M "):
                kv = dict(x.split("=") for x in line.split()[1:])
                d["M"][(int(kv["k"]), int(kv["l"]))] = int(kv["gr"])
            elif line.startswith("B "):
                kv = dict(x.split("=") for x in line.split()[1:])
                d["B"].append((int(kv["k"]), int(kv["gr"])))
    if d["GrT"] is not None:
        data[n] = d

ns = sorted(data)
fails = []
def rec(ok, msg):
    if not ok:
        fails.append(msg)

out = []
P = out.append
P("## Paper theorems (method A)\n")
P("| n | Gr(T_n) | Thm6 pred | Thm3 T_n^{n-1} | Thm4 T_n^{n-2} | Thm5 T_n^{n-3} | Prop1 (all subsets) |")
P("|---|---|---|---|---|---|---|")
for n in ns:
    d = data[n]
    g = d["GrT"]
    pred6 = 1 if n % 2 else n
    rec(1 <= g <= n, f"Lemma 4 n={n}")
    t3 = d["T"][n - 1]; rec(t3 == (1 if n % 2 else 0), f"Thm3 n={n}")
    t4 = d["T"].get(n - 2) if n >= 2 else None
    if t4 is not None: rec(t4 == (0 if n % 2 else 2), f"Thm4 n={n}")
    t5 = d["T"].get(n - 3) if n >= 3 else None
    if t5 is not None: rec(t5 == (1 if n % 2 else 2), f"Thm5 n={n}")
    sig = lambda k: 2 * ((n + 1) % 2) + (k % 2)
    pb = all(gg == sig(k) for k, gg in d["B"]) if d["B"] else None
    if pb is not None: rec(pb, f"Prop1 n={n}")
    P(f"| {n} | {g} | {pred6} {'ok' if g == pred6 else 'FAILS'} | {t3} | {t4 if t4 is not None else '-'} | {t5 if t5 is not None else '-'} | {('ok (%d subsets)' % len(d['B'])) if pb else ('-' if pb is None else 'FAIL')} |")

P("\n## Conjecture 1: Gr(T_n^{n-m}) for the truncated pyramid with m rows (m = n - j)\n")
P("Conjectured: m = 2k even -> 0 (n odd) / 2k (n even); m = 2k+1 odd -> 1 (n odd) / 2k (n even).\n")
P("| n | m=0 | " + " | ".join(f"m={m}" for m in range(1, max(ns) + 1)) + " |")
P("|---|" + "---|" * (max(ns) + 1))
c1fail = []
for n in ns:
    d = data[n]
    cells = []
    for m in range(0, max(ns) + 1):
        if m > n:
            cells.append("")
            continue
        g = d["T"][n - m]
        if m % 2 == 0:
            want = 0 if n % 2 else m
        else:
            want = 1 if n % 2 else m - 1
        if g == want:
            cells.append(f"{g}")
        else:
            cells.append(f"**{g}** (conj {want})")
            c1fail.append((n, m, g, want))
    P(f"| {n} | " + " | ".join(cells) + " |")

P("\n## Conjecture 2 (n odd >= 3): Gr(M_n(k,k)) = 1 for 0<=k<=n-2, Gr(M_n(n-1,n-1)) = 0\n")
P("| n | " + " | ".join(f"k={k}" for k in range(0, max(ns))) + " |")
P("|---|" + "---|" * max(ns))
c2fail = []
for n in ns:
    if n % 2 == 0 or n < 3:
        continue
    d = data[n]
    cells = []
    for k in range(0, max(ns)):
        if k > n - 1:
            cells.append(""); continue
        g = d["M"][(k, k)]
        want = 0 if k == n - 1 else 1
        if g == want: cells.append(f"{g}")
        else:
            cells.append(f"**{g}** (conj {want})"); c2fail.append((n, k, g, want))
    P(f"| {n} | " + " | ".join(cells) + " |")

P("\n## Conjecture 3 (n even >= 2): Gr(M_n(n-1,k)) = k-1 (k odd), k+1 (k even), 0<=k<=n-1\n")
P("| n | " + " | ".join(f"k={k}" for k in range(0, max(ns))) + " |")
P("|---|" + "---|" * max(ns))
c3fail = []
for n in ns:
    if n % 2 == 1:
        continue
    d = data[n]
    cells = []
    for k in range(0, max(ns)):
        if k > n - 1:
            cells.append(""); continue
        g = d["M"][(n - 1, k)]
        want = k - 1 if k % 2 else k + 1
        if g == want: cells.append(f"{g}")
        else:
            cells.append(f"**{g}** (conj {want})"); c3fail.append((n, k, g, want))
    P(f"| {n} | " + " | ".join(cells) + " |")

P("\n## Summary\n")
P(f"n range: {ns[0]}..{ns[-1]}")
P(f"Paper theorem checks failing: {fails if fails else 'none'}")
P(f"Conjecture 1 failures (n, m rows, got, conjectured): {c1fail if c1fail else 'none'}")
P(f"Conjecture 2 failures (n, k, got, conjectured): {c2fail if c2fail else 'none'}")
P(f"Conjecture 3 failures (n, k, got, conjectured): {c3fail if c3fail else 'none'}")
print("\n".join(out))
