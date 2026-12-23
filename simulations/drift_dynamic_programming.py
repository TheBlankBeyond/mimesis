"""Average-cost dynamic programming over all varying paces for the reduced drift system.
State rho'=1-rho-lam*y*rho, u'=-2u+lam*y*rho^2 per e-fold; pace y admissible iff y>=min(1,sqrt(C/u)), C=2 nu^2 lam L.
The minimum mean pace should equal kappa, the root of kappa^3=(2C/lam)(1+lam*kappa)^2, up to grid bias.
Usage: drift_dynamic_programming.py N  (N = 0..5)"""
import numpy as np, sys
from scipy.optimize import brentq
def dp(lam,kap,n,dt,ny=36):
    C=lam*kap**3/(2*(1+lam*kap)**2); us=lam*kap/(2*(1+lam*kap)**2)
    r=np.linspace(0,1,n)**1; u=np.geomspace(us/30,.75,int(1.3*n)); lu=np.log(u); Rr,Uu=np.meshgrid(r,u,indexing='ij')
    fl=np.minimum(1,np.sqrt(C/Uu)); fac=np.concatenate([np.linspace(1,1.6,ny//3),np.geomspace(1.65,40,ny-ny//3)])
    cost=[];idx=[];w=[]
    for f in fac:
        y=fl*f; a=1+lam*y; r1=1/a+(Rr-1/a)*np.exp(-a*dt)
        # u over the step by Simpson for the source term
        rm=1/a+(Rr-1/a)*np.exp(-a*dt/2); u1=Uu*np.exp(-2*dt)+lam*y*dt/6*(Rr**2*np.exp(-2*dt)+4*rm**2*np.exp(-dt)+r1**2)
        i=np.clip(r1*(n-1),0,n-1-1e-9); i0=i.astype(int); a1=i-i0; j=np.clip((np.log(u1)-lu[0])/(lu[1]-lu[0]),0,len(u)-1-1e-9); j0=j.astype(int); b1=j-j0
        cost.append(y*dt); idx.append(i0*len(u)+j0); w.append((a1,b1))
    m=len(u); V=np.zeros(n*m); g=0
    for k in range(int(14/dt)):
        best=None
        for c,ix,(a1,b1) in zip(cost,idx,w):
            q=c+(1-a1)*((1-b1)*V[ix]+b1*V[ix+1])+a1*((1-b1)*V[ix+m]+b1*V[ix+m+1]); best=q if best is None else np.minimum(best,q)
        d=(best.ravel()-V); V=best.ravel(); lo,hi=d.min()/dt,d.max()/dt
    return lo,hi
if __name__=='__main__':
    lam,kap=[(1,.3),(1,.8),(5,.5),(5,.95),(30,.6),(.2,.4)][int(sys.argv[1])]
    print(f'lambda={lam} kappa={kap} lambda*kappa={lam*kap:.2f}: DP mean pace [lo,hi]/kappa',*(f'n={n}: [{a/kap:.4f},{b/kap:.4f}]' for n,dt in((40,.1),(80,.1),(120,.1)) for a,b in[dp(lam,kap,n,dt)]),flush=True)
