# Hypothesis H for odd n: a mirror-symmetric position has value 1 if a central square is a source, else 0.
# Count failures, and failures inside the "nested flaps + full core" subfamily (symmetric, columns 0..j-1 arbitrary, core T_{n-2j} full).
import sys
from pt import *
from collections import Counter
def symideals(n):
    # generate left half heights and complete by mirror; brute force over ideals is too slow for n>=15, so build from the set description:
    # a symmetric ideal is determined by h[0..(n-1)//2]; enumerate those and test mirror(h)==h after completing greedily.
    half=(n+1)//2
    def rec(i,prev,cur):
        if i==half:
            # complete: right part determined by symmetry: cell (r,i) present iff (r,n-r-i) present
            cells=set()
            for a in range(half):
                for r in range(1,cur[a]+1): cells.add((r,a)); cells.add((r,n-r-a))
            # down-close
            g=[0]*n
            for (r,a) in cells: g[a]=max(g[a],r)
            for a in range(n-1): g[a+1]=max(g[a+1],g[a]-1)
            g=tuple(g)
            if g[:half]==tuple(cur) and mirror(g)==g: yield g
            return
        lo=max(0,prev-1) if i>0 else 0
        for v in range(lo,n-i+1):
            cur.append(v); yield from rec(i+1,v,cur); cur.pop()
    yield from rec(0,0,[])
def cs(h):
    n=len(h)
    for i in range(n):
        r=h[i]
        if r>=1 and 2*i+r==n and not (i>0 and h[i-1]>=r+1): return 1
    return 0
for n in map(int,sys.argv[1:]):
    res=Counter(); nest=Counter(); bad=[]
    for h in symideals(n):
        c=cs(h); g=gr(h); res[(c,g)]+=1
        if c==1:
            # nested family: find j = column of central source, core full iff h[i]==n-2j-(i-j) for i in j..n-1-j
            j=[i for i in range(n) if h[i]>=1 and 2*i+h[i]==n and not (i>0 and h[i-1]>=h[i]+1)][0]
            if all(h[i]>=n-j-i for i in range(j,n-j)):
                nest[(j,g==1)]+=1
                if g!=1 and len(bad)<6: bad.append((h,g))
    tot=sum(res.values()); fail=sum(v for (c,g),v in res.items() if c!=g)
    print("n=%d symmetric=%d H-failures=%d | nested-flaps+core by (levels j, value==1): %s | examples %s"%(n,tot,fail,dict(sorted(nest.items())),bad),flush=True)
