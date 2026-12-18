# Checks the hypotheses (a),(b),(c) of the Reduction Proposition (notes.md) and its conclusions, odd n, from the table.
# Also re-derives the option lists claimed in the proof by brute-force move generation.
import sys
from pt import *
def X(n,k,a): return tuple([k,a]+[(n-i-1 if n-i>k else n-i) for i in range(2,n)])
def W(n,k): return X(n,k,n-3)
def Y(n): return tuple([n-3,n-4]+[min(n-2,n-i) for i in range(2,n)])
for n in range(5,int(sys.argv[1])+1,2):
    ok=True; xs=[]
    for k in range(0,n-2):
        A=range(max(k,1)-1,n-3)
        # option structure of M(k,k) and W(k)
        if n<=13:
            om=set(h for h,p in moves(M(n,k,k)))
            exp=set(M(n,kk,k) for kk in range(k))|set(M(n,k,kk) for kk in range(k))|{W(n,k)}|set(X(n,k,a) for a in A)|set(mirror(X(n,k,a)) for a in A)
            assert om==exp,(n,k)
            ow=set(h for h,p in moves(W(n,k)))
            Wkl=lambda kk,ll: tuple([kk,n-3]+[(n-i-1 if n-i>ll else n-i) for i in range(2,n)])
            exp=set(Wkl(kk,k) for kk in range(k))|set(Wkl(k,kk) for kk in range(k))|set(X(n,k,a) for a in A)|set(mirror(X(n,k,a)) for a in A)
            assert ow==exp,(n,k,"W")
        v=[gr(X(n,k,a)) for a in A]; xs+=v
        if any(x<2 for x in v): ok=False
        assert gr(W(n,k))==0 or not ok
    b=gr(Y(n)); c=[gr(M(n,n-1,k)) for k in range(n-1)]
    print("n=%d (a) min Gr X=%d over %d positions: %s | (b) Gr(Y)=%d: %s | (c) min Gr M(n-1,k)=%d: %s | W(k) all 0: %s | Gr(W(n-2))=%d"%(n,min(xs),len(xs),"ok" if ok else "FAIL",b,"ok" if b else "FAIL",min(c),"ok" if min(c)>0 else "FAIL",all(gr(W(n,k))==0 for k in range(n-2)), gr(tuple([n-2,n-3]+[min(n-2,n-i) for i in range(2,n)]))),flush=True)
