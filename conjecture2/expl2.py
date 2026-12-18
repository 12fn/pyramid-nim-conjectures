import sys
from pt import *
for n in (5,7,9,11):
    print("n",n)
    for k in range(n-1):
        h=M(n,n-1,k); z=[(p,hh) for hh,p in moves(h) if gr(hh)==0]
        print("  M(n-1,%d) val %d: zero-moves:"%(k,gr(h)), [p for p,hh in z])
    for k in range(n-1):
        h=M(n,k,k); mv=moves(h); z=[p for hh,p in mv if gr(hh)==0]; o=[p for hh,p in mv if gr(hh)==1]
        print("  M(%d,%d) val %d: zero-moves:"%(k,k,gr(h)), z, "one-moves", len(o), "nmoves",len(mv))
