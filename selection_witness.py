"""Witnesses for the selection lemma: for periodic sets E of density > 2/3 and thresholds N, find a finite primitive set
(a level set {n in E, N <= n <= X, Omega(n) = r}) of weight sum 1/(n log n) above 1/6.   usage: python3 selection_witness.py 2e7"""
import numpy as np, math, time, sys
X=int(float(sys.argv[1] if len(sys.argv)>1 else "2e7"))
t0=time.time()
om=np.zeros(X+1,dtype=np.int8)
sieve=np.ones(X+1,dtype=bool); sieve[:2]=False
for i in range(2,int(X**0.5)+1):
    if sieve[i]: sieve[i*i::i]=False
primes=np.nonzero(sieve)[0]
for p in primes:
    p=int(p); q=p
    while q<=X:
        om[q::q]+=1
        q*=p
print("sieve done in %.0fs, max Omega = %d"%(time.time()-t0,om.max()))
n=np.arange(X+1,dtype=np.float64)
w=np.zeros(X+1); w[2:]=1.0/(n[2:]*np.log(n[2:]))
def filt(spec):
    kind,data=spec; idx=np.arange(X+1)
    if kind=="avoid_multiples":
        m=np.ones(X+1,dtype=bool)
        for q in data: m&=(idx%q!=0)
        return m
    L,bad=data; r=idx%L; m=np.ones(X+1,dtype=bool)
    for b in bad: m&=(r!=b)
    return m
Es={
 "E1: avoid multiples of 7,11,13 (density %.3f)"%((6/7)*(10/11)*(12/13)): ("avoid_multiples",[7,11,13]),
 "E2: avoid multiples of 5 and of 7 (density %.3f)"%((4/5)*(6/7)): ("avoid_multiples",[5,7]),
 "E3: avoid residues 0,+-1,+-2,+-3 mod 101 (density %.3f)"%(94/101): ("residues",(101,[0,1,2,3,98,99,100])),
}
print("witness search: need weight > 1/6 = 0.1667")
for name,spec in Es.items():
    mask=filt(spec); print("\n"+name)
    for N in (2,50,1000,10000,100000):
        best=(0,None)
        for r in range(1,int(om.max())+1):
            sel=mask&(om==r); sel[:N]=False
            val=float(w[sel].sum())
            if val>best[0]: best=(val,r)
        print("   N=%-7d best level r=%-2d weight=%.4f  %s"%(N,best[1],best[0],"> 1/6  WITNESS FOUND" if best[0]>1/6 else "(not above 1/6 up to X=%d)"%X))
