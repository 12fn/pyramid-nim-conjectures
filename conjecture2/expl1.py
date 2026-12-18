# Which positions in the bottom m rows with full bottom two rows have a value depending only on row counts?
import sys
from pt import *
from collections import defaultdict
m=int(sys.argv[1])
for n in range(m+1,int(sys.argv[2])+1):
    d=defaultdict(set)
    for h in ideals(n,m):
        if any(h[i]<min(2,n-i) for i in range(n)): continue   # bottom two rows full
        cntr=tuple(sum(1 for x in h if x>=r)%2 for r in range(3,m+1))
        d[cntr].add(gr(h))
    print(n,{k:sorted(v) for k,v in sorted(d.items())})
