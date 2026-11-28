"""Exact comparison (integer programming, HiGHS) of the maximum weight of dilation-separated sets contained in the rational grid (1/q)Z,
for q = 1 (integers), 2, 3, (4).  Conflict: x<y with |k x - y| < 1 for some integer k >= 1; for points m/q this is |k m - m'| < q.
usage:  python3 ilp_integers_vs_rationals.py windows     # windows [10,40],[20,60],[30,80], q=1..4, both weights
        python3 ilp_integers_vs_rationals.py bigN        # [2,N], N=100,140,180,220, q=1..3, both weights"""
import numpy as np, math, time, sys
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import coo_matrix
def best(N0,N,q,weight,tl=60):
    nums=list(range(N0*q,N*q+1)); n=len(nums); xs=np.array(nums,dtype=float)/q
    idx={m:i for i,m in enumerate(nums)}; rows=[];cols=[];e=0
    for i,mx in enumerate(nums):
        conf=set()
        for k in range(1,int(nums[-1]/mx)+2):
            c=k*mx
            for my in range(max(c-q+1,mx+1),min(c+q-1,nums[-1])+1): conf.add(my)
        for my in conf:
            rows+=[e,e];cols+=[i,idx[my]];e+=1
    A=coo_matrix((np.ones(len(rows)),(rows,cols)),shape=(e,n)).tocsr()
    c=-(1.0/(xs*np.log(xs))) if weight=="xlogx" else -(1.0/xs)
    res=milp(c,constraints=LinearConstraint(A,-np.inf,1),integrality=np.ones(n),bounds=Bounds(0,1),options={"time_limit":tl,"mip_rel_gap":1e-9})
    sel=[nums[i]/q for i in range(n) if res.x[i]>0.5]
    return -res.fun,res.status,sel
mode=sys.argv[1] if len(sys.argv)>1 else "windows"
t0=time.time()
if mode=="windows":
    for (N0,N) in ((10,40),(20,60),(30,80)):
        for w in ("xlogx","x"):
            out=[];npts=None;rng=None
            for q in (1,2,3,4):
                v,st,sel=best(N0,N,q,w); out.append("q=%d: %.6f (status %d)"%(q,v,st))
                if q==1: npts=len(sel); rng=(min(sel),max(sel))
            print("window [%d,%d] w=%s :  %s  | q=1 optimum has %d points, from %g to %g"%(N0,N,w,"  ".join(out),npts,rng[0],rng[1]),flush=True)
else:
    for N in (100,140,180,220):
        for w in ("xlogx","x"):
            out=[]
            for q in (1,2,3):
                v,st,sel=best(2,N,q,w,tl=80); out.append("q=%d: %.6f (st %d)"%(q,v,st))
            P=[p for p in range(2,N+1) if all(p%r for r in range(2,int(p**0.5)+1))]
            ps=sum(1/(p*math.log(p)) for p in P) if w=="xlogx" else sum(1/p for p in P)
            print("N=%d w=%s :  %s   | sum over primes <= N: %.6f"%(N,w,"   ".join(out),ps),flush=True)
print("total time %.0fs"%(time.time()-t0))
