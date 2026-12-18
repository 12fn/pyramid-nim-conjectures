import sys
from pt import *
def MM(n,k,l):
    # general: left column height k, right-edge cells (r, n-r) removed for r>l, top removed. Valid ideal for any 0<=k,l<=n-1
    return M(n,k,l)
for n in map(int,sys.argv[1:]):
    print("n",n)
    for k in range(n):
        print("  k=%2d:"%k," ".join("%2d"%gr(MM(n,k,l)) for l in range(n)))
