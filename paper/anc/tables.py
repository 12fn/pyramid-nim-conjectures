#!/usr/bin/env python3
"""Re-derive every number quoted in the note from the solver logs (no solving).
Usage (from the repository root): python3 paper/anc/tables.py conjecture2/run22.out"""
import re, sys
path = sys.argv[1]
D = {}
for line in open(path):
    m = re.match(r'n=(\d+) Gr\(T_n\)=(\d+)', line)
    if not m: continue
    n = int(m[1]); d = {'T': int(m[2])}
    d['rows'] = list(map(int, re.search(r'bottom m rows: ([\d ]+)\|', line)[1].split()))
    d['opt'] = list(map(int, re.search(r'options M\(n-1,k\) k=0..n-1: ([\d ]+)\|', line)[1].split()))
    mat = re.search(r'matrix M\(k,l\) rows k=0..n-1: (.*?) \|', line)[1]
    d['M'] = [list(map(int, r.split(','))) for r in re.findall(r'\[([\d,]+)\]', mat)]
    D[n] = d
for n, d in sorted(D.items()):
    M = d['M']; assert len(M) == n and all(len(r) == n for r in M)
    assert all(M[k][l] == M[l][k] for k in range(n) for l in range(n)), n
    assert [M[n-1][k] for k in range(n)] == d['opt'], n
    # Conjecture 1: bottom m rows = T_n^{n-m}
    c1 = [(m, d['rows'][m-1], (m % 2) if n % 2 else 2*(m//2)) for m in range(1, n+1)]
    f1 = [(m, g, c) for m, g, c in c1 if g != c]
    line = f"n={n:2d} Gr(T_n)={d['T']:2d}"
    line += f" | C1 fails (m,got,conj): {f1[:4]}{'...' if len(f1)>4 else ''}"
    if n % 2 == 0:
        f3 = [(k, d['opt'][k], k-1 if k % 2 else k+1) for k in range(n) if d['opt'][k] != (k-1 if k % 2 else k+1)]
        line += f" | C3 first fail: {f3[:1]} (#{len(f3)})"
        line += f" | opts perm of 0..n-1: {sorted(d['opt']) == list(range(n))}"
    else:
        if n >= 3:
            diag = [M[k][k] for k in range(n-1)]
            f2 = [(k, g) for k, g in enumerate(diag) if g != 1] + ([('n-1', M[n-1][n-1])] if M[n-1][n-1] != 0 else [])
            line += f" | C2 fails (k,got): {f2}"
            gt = D[n-2]['T'] if n-2 in D else None
            if gt is not None:
                bad = sum(1 for k in range(n-1) for l in range(k, n-1) if M[k][l] != gt ^ k ^ l)
                small = all(M[k][l] == gt ^ k ^ l for k in range(min(8, n-1)) for l in range(min(8, n-1)))
                line += f" | xor-law fails (k<=l<=n-2): {bad}, ok for k,l<=7: {small}"
    print(line)

print("\nTwo-heap law: Gr(M_n(k,l)) = Gr(T_{n-2})^k^l for k,l<=n-2 and Gr(M_n(n-1,l)) = (n-1)^l; failing pairs k<=l")
for n, d in sorted(D.items()):
    if n < 3: continue
    M = d['M']; gt = D[n-2]['T'] if n-2 in D else (1 if n == 3 else None)
    pred = lambda k, l: (gt ^ k ^ l) if max(k, l) <= n-2 else ((n-1) ^ min(k, l))
    bad = [(k, l) for k in range(n) for l in range(k, n) if M[k][l] != pred(k, l)]
    print(f"n={n:2d} failing pairs: {len(bad):4d}  first: {bad[:3]}")
