#!/usr/bin/env python3
"""Validation of method A (pyr.cpp) against method B (brute.py, literal rules) and against every
value the paper states.  Usage: python3 validate.py [max_n_brute]"""
import os, subprocess, sys, random, itertools
from math import comb
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import brute

HERE = os.path.dirname(os.path.abspath(__file__))
PYR = os.path.join(HERE, "pyr")
fails = []


def check(cond, msg):
    print(("ok   " if cond else "FAIL ") + msg)
    if not cond:
        fails.append(msg)


def mex(s):
    g = 0
    while g in s:
        g += 1
    return g


def pyr_query(n, parts):
    inp = "".join(" ".join(map(str, p)) + "\n" for p in parts)
    out = subprocess.run([PYR, str(n), "query"], input=inp, capture_output=True, text=True, check=True).stdout
    return list(map(int, out.split()))


def catalan(m):
    return comb(2 * m, m) // (m + 1)


# ---- Example 1 / sums: XOR rule is used by both methods only implicitly (brute never uses it)
# ---- Observation 1: disjoint paths = Nim
for lens in [(1,), (3,), (1, 2), (2, 3), (1, 2, 3), (4, 4), (2, 5, 6)]:
    arcs, nv = [], 0
    for L in lens:
        for t in range(L - 1):
            arcs.append((nv + t, nv + t + 1))
        nv += L
    d = brute.Dag(nv, arcs)
    x = 0
    for L in lens:
        x ^= L
    check(d.grundy(brute.full(d)) == x, f"Observation 1 (paths {lens}) Gr = XOR of lengths = {x}")

# ---- Theorem 1: single source, other vertices outdegree <= 1 (spiders)
random.seed(1)
cases = [(1,), (2,), (1, 1), (1, 2), (2, 2), (1, 2, 3), (3, 3, 1), (4, 1), (2, 2, 2, 2)]
for _ in range(15):
    cases.append(tuple(random.randint(1, 4) for _ in range(random.randint(1, 4))))
for legs in cases:
    d = brute.spider(legs)
    s = 0
    for a in legs:
        s ^= a
    S = {s} | {s ^ a ^ i for a in legs for i in range(a)}
    check(d.grundy(brute.full(d)) == mex(S), f"Theorem 1 spider legs={legs}: Gr = mex(S) = {mex(S)}")

# ---- Theorem 2: Gr(B_k) = highest power of 2 dividing k+1
for k in range(0, 4):
    d = brute.binary_tree(k)
    want = (k + 1) & -(k + 1)
    check(d.grundy(brute.full(d)) == want, f"Theorem 2 Gr(B_{k}) = {want}")

# ---- Example 2: T_3 has three moves up to isomorphism (left-right reflection)
d3, idx3 = brute.pyramid(3)
opts = d3.options(brute.full(d3))
inv = {v: k for k, v in idx3.items()}
def refl(m, n=3):
    out = 0
    for (r, i), u in idx3.items():
        if m >> u & 1:
            out |= 1 << idx3[(r, n - 1 - r - i)]
    return out
classes = {min(o, refl(o)) for o in opts}
check(len(classes) == 3, f"Example 2: T_3 has 3 moves up to isomorphism (found {len(classes)}, {len(opts)} raw)")

# ---- Method A vs method B on every position reachable from T_n
maxb = int(sys.argv[1]) if len(sys.argv) > 1 else 8
for n in range(1, maxb + 1):
    d, idx = brute.pyramid(n)
    d.grundy(brute.full(d))
    states = list(d.memo.items())
    parts, vals, okpart = [], [], True
    for rem, g in states:
        removed = [(r, i) for (r, i), u in idx.items() if not (rem >> u & 1)]
        ab = {(i, n - 1 - r - i) for (r, i) in removed}
        lam = [sum(1 for (a, b) in ab if a == aa) for aa in range(n)]
        if ab != {(a, b) for a in range(n) for b in range(lam[a])} or any(lam[a] < lam[a + 1] for a in range(n - 1)):
            okpart = False
        parts.append(lam)
        vals.append(g)
    check(okpart, f"n={n}: every reachable removed set is a Young diagram in the staircase")
    check(len(states) == catalan(n + 1), f"n={n}: reachable positions = {len(states)} = Catalan({n+1}) = {catalan(n+1)}")
    got = pyr_query(n, parts)
    bad = sum(1 for a, b in zip(got, vals) if a != b)
    check(bad == 0, f"n={n}: method A == method B on all {len(states)} positions (mismatches {bad})")
    # Paper statements checked directly with method B
    def rem_of(pred):
        m = 0
        for (r, i), u in idx.items():
            if pred(r, i):
                m |= 1 << u
        return m
    if n >= 1:
        g = d.grundy(rem_of(lambda r, i: r == 0))
        check(g == (1 if n % 2 else 0), f"[B] Theorem 3 Gr(T_{n}^{n-1}) = {g}")
    if n >= 2:
        g = d.grundy(rem_of(lambda r, i: r <= 1))
        check(g == (0 if n % 2 else 2), f"[B] Theorem 4 Gr(T_{n}^{n-2}) = {g}")
    if n >= 3:
        g = d.grundy(rem_of(lambda r, i: r <= 2))
        check(g == (1 if n % 2 else 2), f"[B] Theorem 5 Gr(T_{n}^{n-3}) = {g}")
        sig = lambda nn, k: 2 * ((nn + 1) % 2) + (k % 2)
        allok = True
        for sub in itertools.product([0, 1], repeat=n - 2):
            g = d.grundy(rem_of(lambda r, i: r <= 1 or (r == 2 and sub[i])))
            if g != sig(n, sum(sub)):
                allok = False
        check(allok, f"[B] Proposition 1 Gr(B_{n}^k) = sigma(n,k) for all 2^{n-2} third-row subsets")
    g = d.grundy(brute.full(d))
    check(1 <= g <= n, f"[B] Lemma 3/4: 1 <= Gr(T_{n}) = {g} <= {n}")

print("\nFAILURES:", len(fails))
for f in fails:
    print("  ", f)
