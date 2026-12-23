"""Monte Carlo of the price of learning: U(s)=1-s, Gaussian reading of the state.
t = ln dose, y = dx/dt, true size = largest. A size M is excluded when the log-likelihood ratio (largest : M) reaches L.
Usage: learning_price.py N  (N = 0, 1, 2)"""
import numpy as np
from math import log
rng=np.random.default_rng(11)
def sim(nu,L,lnR,eps=.05,runs=60,dt=.01,dm=.02,true=None):
    lm=np.arange(0,lnR+dm/2,dm); R=lnR; tr=lnR if true is None else true; S=np.zeros((runs,len(lm))); out=np.zeros((runs,len(lm)),bool); X=np.zeros(runs); bad=np.zeros(runs,bool)
    t=-6.; T=lnR+log(1-eps); 
    while t<min(T,tr+log(1-eps)):
        s=np.exp(t-lm); live=(~out)&(s<=1-eps); k=np.where(live,s,0).max(1); y=np.maximum(k,np.exp(t-R)); 
        bad|=y<np.exp(t-tr)*(1-1e-9)
        a=np.minimum(s,1)-np.exp(t-R); mean=min(np.exp(t-tr),1)-np.exp(t-R)      # signal of type M against the largest, and of the truth
        dW=np.sqrt(y*dt)*rng.standard_normal(runs)
        obs=mean*y*dt+nu*dW                                                          # observed loss relative to the largest type
        S+=(-(a*obs[:,None])+a*a*(y*dt)[:,None]/2)/nu**2; out|=S>=L; X+=y*dt; t+=dt
    return X,bad.mean()
def slope(nu,L,a=6.,b=13.,runs=160):       # growth of the completion time with ln R: the law's own definition, free of start and finish phases
    A=sim(nu,L,a,runs=runs)[0];B=sim(nu,L,b,runs=runs)[0]; return (B.mean()-A.mean())/(b-a),(A.var()/runs+B.var()/runs)**.5/(b-a),(np.quantile(B,.9)-np.quantile(A,.9))/(b-a)
if __name__=='__main__':
    import sys
    c=((.01,1e-2),(.05,1e-2),(.05,1e-6),(.02,1e-3),(.1,1e-4),(.05,1e-12))
    for nu,p in c[int(sys.argv[1])::3]:
        L=log(1/p); law=min(.95,(4*nu*nu*L)**(1/3)); s,se,q=slope(nu,L); v=max(sim(nu,L,8.,runs=300,true=z)[1] for z in(1.,3.,6.))
        print(f'nu={nu} p={p}: law {law:.4f} | mean slope {s:.4f} +- {se:.4f} ({100*(s/law-1):+.1f}%) | 90th pct slope {q:.4f} ({100*(q/law-1):+.1f}%) | worst breach {v:.4f}',flush=True)
