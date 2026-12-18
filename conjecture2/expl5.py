from pt import *
for n in range(3,20,2):
    mn=99; cntlow=0; tot=0; mnk=None
    for k in range(n):
        for l in range(k,n):
            g=gr(M(n,k,l)); pred=(k^l) if (k==n-1 or l==n-1) else 1^k^l
            if g!=pred:
                tot+=1; 
                if min(g,pred)<mn: mn=min(g,pred); mnk=(k,l,g,pred)
    print("n=%d deviations=%d smallest value involved=%s"%(n,tot,mnk))
