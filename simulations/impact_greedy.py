"""Greedy march for monotone force laws. Bodies (m,w) with m in [1,R] and arrival value w in [lam,1],
u'=-F/m, limit F<=rho m w. At each x every state u receives the largest force allowed for all states at or above it.
Bisection on rho for the stopping condition; eps=0.02."""
import numpy as np, sys
from math import log,exp,e
def stops(rho,R,lam,eps,nm=90,nw=90,nx=1500):
    m=np.geomspace(1,R,nm); w=np.geomspace(lam,1,nw); M,W=np.meshgrid(m,w,indexing='ij'); lim=(rho*M*W).ravel(); M=M.ravel(); W=W.ravel(); u=W.copy(); dx=1/nx
    for _ in range(nx):
        o=np.argsort(-u,kind='stable'); cap=np.minimum.accumulate(lim[o]); F=np.empty_like(u); F[o]=cap
        # a body within one grid spacing below another is treated as co-present: smooths ties
        u=np.maximum(u-F/M*dx,0)
    return (u<=eps*W*1.0001).all()
def price(R,lam,eps):
    a,b=.9,4.
    for _ in range(11):
        c=(a+b)/2
        if stops(c,R,lam,eps): b=c
        else: a=c
    return (a+b)/2
eps=.02
print('R  L^2 | greedy monotone law | orifice value I=1+lnR/e-eps | roof 1+ln L^2-eps')
for R,L2 in((10,10),(10,20),(4,4),(10,4),(10,2.25),(100,4),(30,30)):
    print(R,L2,'|',round(price(R,1/L2,eps),3),'|',round(1+log(R)/e-eps,3),'|',round(1+log(L2)-eps,3),flush=True)
