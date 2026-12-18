# Python access to the dense Grundy table written by pyrbig (same ranking as pyrtab.h).
import numpy as np, os
MAXW=22
cnt=[[0]*(MAXW+3) for _ in range(MAXW+2)]; S=[[0]*(MAXW+4) for _ in range(MAXW+2)]
cnt[0][0]=1; cnt[1][1]=1
for d in range(2,MAXW+1):
    for v in range(1,d+1): cnt[d][v]=sum(cnt[d-1][w] for w in range(max(v-1,1),d))
for d in range(MAXW+1):
    for v in range(MAXW+2): S[d][v+1]=S[d][v]+cnt[d][v]
tot=[0]*(MAXW+3); tot[1]=1
for w in range(2,MAXW+2): tot[w]=S[w-1][w]
base=[0]*(MAXW+4)
for w in range(1,MAXW+2): base[w+1]=base[w]+tot[w]
TAB=np.memmap(os.path.join(os.path.dirname(os.path.abspath(__file__)),os.environ.get("PYRTAB","tab19.bin")),dtype=np.uint8,mode="r")
def rankc(h):
    w=len(h); r=base[w]; lo=1
    for j in range(w-1):
        d=w-1-j; g=h[j]-1; r+=S[d][g]-S[d][lo]; lo=max(g-1,1)
    return r
def comps(h):
    out=[]; s=0
    for i,x in enumerate(h):
        if x==0: s=i+1
        elif x==1: out.append(tuple(h[s:i+1])); s=i+1
    return out
def gr(h):
    g=0
    for c in comps(h): g^=int(TAB[rankc(c)])
    return g
def moves(h):
    """yield (resulting height tuple, path as list of (r,i))"""
    H=list(h); m=len(H); out=[]
    def rec(r,i,path):
        old=H[i]; H[i]=r-1; path.append((r,i)); out.append((tuple(H),list(path)))
        if r>1:
            if not (i>0 and H[i-1]>=r): rec(r-1,i,path)
            if i+1<m and H[i+1]==r-1: rec(r-1,i+1,path)
        path.pop(); H[i]=old
    for i in range(m):
        r=H[i]
        if r>=1 and not (i>0 and H[i-1]>=r+1): rec(r,i,[])
    return out
def T(n,rows=None):
    rows=n if rows is None else rows
    return tuple(min(rows,n-i) for i in range(n))
def M(n,k,l):
    H=list(T(n)); H[0]=k
    for r in range(n-1,l,-1):
        i=n-r; H[i]=min(H[i],r-1)
    return tuple(H)
def mirror(h):
    n=len(h); g=[0]*n
    for i in range(n):
        for r in range(1,h[i]+1):
            j=n-r-i
            if g[j]<r: g[j]=r
    return tuple(g)
def ideals(n,maxh=None):
    def rec(i,prev,cur):
        if i==n: yield tuple(cur); return
        lo=max(0,prev-1) if i>0 else 0
        hi=n-i if maxh is None else min(n-i,maxh)
        for v in range(lo,hi+1):
            cur.append(v); yield from rec(i+1,v,cur); cur.pop()
    yield from rec(0,0,[])
