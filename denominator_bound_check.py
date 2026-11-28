"""Per-denominator weight bound (Proposition on weight and denominators): exact maxima of T_d over dilation-separated sets of
elements m/d (gcd(m,d)=1, 2 <= m/d <= N) versus the bound d(2*C0 + (1+ln J)/ln 2), J = ceil(log2 d), C0 = 1.64."""
import numpy as np, math
from math import gcd, log, ceil, log2
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
C0=1.64
def best_Td(d,N):
    ms=[m for m in range(2*d,N*d+1) if gcd(m,d)==1]
    n=len(ms); idx={m:i for i,m in enumerate(ms)}; edges=[]
    for i,m in enumerate(ms):
        k=2
        while k*m<=N*d:
            j=idx.get(k*m)
            if j is not None: edges.append((i,j))
            k+=1
    if not edges: return sum(d/(m*log(m/d)) for m in ms), ms
    A=lil_matrix((len(edges),n))
    for e,(i,j) in enumerate(edges): A[e,i]=1;A[e,j]=1
    c=-np.array([d/(m*log(m/d)) for m in ms])
    res=milp(c,constraints=LinearConstraint(A.tocsr(),-np.inf,1),integrality=np.ones(n),bounds=Bounds(0,1),options={"time_limit":60})
    return -res.fun,[ms[i] for i in range(n) if res.x[i]>0.5]
def bound(d):
    if d==1: return C0
    J=max(1,ceil(log2(d))); return d*(2*C0+(1+log(J))/log(2))
print(" d | max of T_d (N=40) | bound | ratio")
for d in (1,2,3,4,5,6,7,8,9,10,12):
    v,sel=best_Td(d,40); print("%2d | %.4f | %.2f | %.3f"%(d,v,bound(d),v/bound(d)))
v,sel=best_Td(6,40)
print("d=6 optimal numerators primitive:",all(not(y%x==0) for i,x in enumerate(sel) for y in sel[i+1:]),"(%d numerators)"%len(sel))
