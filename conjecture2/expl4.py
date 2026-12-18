# Deviations of Gr(M_n(k,l)) from the "two Nim heaps" formula c_n ^ k ^ l (c_n = Gr(T_{n-2}) = value at (0,0)).
import sys
from pt import *
for n in range(3,20):
    c=gr(M(n,0,0)); dev=[]; ones=[]; zeros=[]
    for k in range(n):
        for l in range(k,n):
            g=gr(M(n,k,l))
            if n%2 and (k==n-1 or l==n-1): pred=k^l
            else: pred=c^k^l
            if g!=pred: dev.append((k,l,g,pred))
    print("n=%d c=%d deviations(k<=l): %d %s"%(n,c,len(dev),dev[:40]))
