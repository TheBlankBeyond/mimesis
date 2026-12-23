"""The extremal law F(x,w) = r min(C w, min_q [m_q w_q + C |w-U_q(x)|]) on finite grids, R=3, eps=0.1.
A finite grid of speeds contains no interval, so a gain over the value I appears on every grid; it must vanish under
refinement when the speeds fill a ratio of at least sqrt(R) and persist otherwise.
Usage: impact_threshold.py N  (N = 0..5)"""
import numpy as np
from math import log,exp,e
def worst(R,A,eps=.1,nm=60,nx=1200,r=None):
    m=np.exp(np.linspace(0,log(R),nm)); M,W=np.meshgrid(m,A,indexing='ij'); M=M.ravel();W=W.ravel();U=W.copy(); I=1+log(R)/e-eps; r=r or I; C=1.02*R/eps
    lim=M*W; dx=1/nx
    def F(U):
        o=np.argsort(U); u=U[o]; g=lim[o]
        a=np.minimum.accumulate(g-C*u)+C*u; b=(np.minimum.accumulate((g+C*u)[::-1])[::-1])-C*u     # min over q below / above
        f=np.empty_like(U); f[o]=np.minimum(np.minimum(a,b),C*u); return r*f
    for _ in range(nx):                       # Heun
        k1=-F(U)/M; k2=-F(np.maximum(U+dx*k1,0))/M; U=np.maximum(U+dx*(k1+k2)/2,0)
    h=M>R*.999; return (U/W)[h].max()/eps,(U/W)[h].min()/eps
if __name__=='__main__':
    import sys
    R=3.; cases=[('L^2=1.5',[(1/1.5,1)]),('L^2=2.2',[(1/2.2,1)]),('L^2=3.0 (threshold)',[(1/3,1)]),('L^2=4',[(1/4,1)]),('gap: ratios 2.4 and 2.0',[(1/6,.4),(.5,1)]),('gap: ratios 3.3 and 1.5',[(1/6,.55),(.667,1)])]
    n,A=cases[int(sys.argv[1])]; out=[]
    ks=(100,200,400,800,1600) if len(A)==1 else (50,100,200,400,800)
    for k in ks:
        g=np.concatenate([np.geomspace(a,b,max(2,int(k*log(b/a)))) for a,b in A]); out.append(1-worst(R,g,nm=max(20,k//8),nx=600)[0])
    print(f'{n:28s} shortfall 1-(worst heavy residual)/eps at grids {ks[0]}..{ks[-1]} per e-fold:',' '.join(f'{o:.4f}' for o in out),flush=True)
