"""Information about a size at relative dose kappa, computed by generalised least squares at a steady pace.
Checks L = kappa^3 / (4 (nu + kappa sqrt q)^2). Log-dose t<=0, elapsed time dx = kappa dt; observed rate is
signal e^t + unknown offset + random walk (rate q in x) + white noise nu."""
import numpy as np
def info(kappa,nu,q,n=1600,span=14.):
    dt=span/n; t=-span+dt*(np.arange(n)+.5); dx=kappa*dt; s=np.exp(t); x=kappa*(t+span)
    C=np.eye(n)*nu*nu/dx+q*np.minimum.outer(x,x)+1e6*np.ones((n,n)); return s@np.linalg.solve(C,s)/2
print('(q=0: the unknown offset costs a share 2/span in a finite window)\nnu q | kappa | L from kappa^3/(4(nu+kappa sqrt q)^2) | information by GLS')
for nu,q,k in((.05,0,.2),(.05,.01,.3),(.1,.05,.6),(.02,.1,.8),(.2,.02,.9)): print(nu,q,'|',k,'|',round(k**3/4/(nu+k*q**.5)**2,3),'|',round(k*k*info(k,nu,q),3),flush=True)
