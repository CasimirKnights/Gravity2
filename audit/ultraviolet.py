"""YM161 independent inverse-coupling running and free-symbol triangle sums.
The one-loop pole is an extrapolation under the specified active spectrum.
"""
from pathlib import Path
import json, math, itertools
from math import pi, sqrt, log, log10, exp
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import root
HERE=Path(__file__).resolve().parent

def meet(alpha):
    mz=91.1876
    a0=127.95
    s2=.23122
    init=np.array([a0*(1-s2)*3/5,a0*s2,1/alpha,log(sqrt(2)*168.26/246.22)])
    def run(x,t,h):
        b=np.array([4+h/10,-10/3+h/6,-7])
        B=np.array([[(190+9*h)/50,(18+9*h)/10,44/5],[(6+3*h)/10,(22+13*h)/6,12],[11/10,9/2,-26]])
        Y=np.array([1.7,1.5,2.])
        def f(_,z):
            g2=4*pi/z[:3]; yt2=exp(2*z[3])
            da=-(b+(B@g2-Y*yt2)/(16*pi*pi))/(2*pi)
            dlogyt=(4.5*yt2-np.dot([.85,2.25,8.],g2))/(16*pi*pi)
            return np.r_[da,dlogyt]
        sol=solve_ivp(f,(0,t),x,method='DOP853',rtol=2.e-12,atol=1.e-13)
        assert sol.success
        return sol.y[:,-1]
    def last(t):
        return run(run(init,t[0],3),t[1],8)
    x=root(lambda t:np.diff(last(t)[:3]),[8.,19.],tol=1.e-11)
    assert x.success and abs(x.fun).max()<1e-9
    a=last(x.x)
    M5=mz*exp(x.x[0]);MU=mz*exp(x.x.sum())
    pole1=log10(mz)+2*pi*init[0]/4.1/log(10)
    pole8=log10(M5)+(2*pi*init[0]-4.3*x.x[0])/4.8/log(10)
    cutoff=log10(1.22089e19/.63)
    return dict(M5=M5,MU=MU,inverse_alpha=a[:3].tolist(),pole_log10_GeV=[pole1,pole8],
                decades_over_1_over_a=[pole1-cutoff,pole8-cutoff])

def assignments():
    out={}
    for n in (4,5):
        numbers=Counter(sum(s) for r in range(0,n+1,2)
                     for s in itertools.combinations([-2]*3+[3]*(n-3),r))
        y=[Fraction(k,6) for k in numbers.elements()]
        out[len(y)]=dict(multiplicities_6Y=dict(numbers),sum_Y=float(sum(y)),sum_Y3=float(sum(a**3 for a in y)))
    return out

def word(v):
    # (1/2) tr(gamma_5 gamma_{v0} ... gamma_{v5}) in the 4D Euclidean convention.
    if any(v.count(j)%2==0 for j in range(4)):return 0.
    return 2.*(-1)**sum(b<a for j,a in enumerate(v) for b in v[j+1:])

def triangles(L):
    u=2*pi/L
    q=(np.indices((L,)*4).reshape(4,-1).T+.5)*u
    def propag(x):
        s=np.sin(x); W=3-np.cos(x).sum(axis=1)
        r=np.sqrt((s*s).sum(axis=1)+W*W)
        return s/(2*(r+W)[:,None])
    tr=np.array([word(v) for v in itertools.product(range(4),repeat=6)]).reshape((4,)*6)
    f=propag(q)
    def amp(a,b,h1,h2):
        total=np.zeros(4)
        for i,j,H,J in ((a,b,h1,h2),(b,a,h2,h1)):
            k=propag(q+i)
            v=propag(q+i+j)
            mom=np.einsum('ni,nj,nk->nijk',f,k,v)
            for t,T in H.items():
                for z,Z in J.items():
                    weight=(np.sin(q+i/2)@T)*(np.sin(q+i+j/2)@Z)
                    if len(H)==len(J)==1:weight=np.ones(len(q))
                    avg=np.einsum('n,nijk->ijk',weight,mom)/len(q)
                    total+=np.einsum('rijk,ijk->r',tr[:,:,t,:,z,:],avg)
        return dict(divergence=float(2*np.sin((a+b)/2)@total),amplitude=float(np.linalg.norm(total)))
    x,y,z,t=np.eye(4)
    cube=amp(u*x,u*y,{2:z},{3:t})
    mixed=amp(u*(x+t),u*(y+t),{1:y,2:-z},{0:z,2:x})
    return dict(u1_cubed=cube,mixed_gravity=mixed)

if __name__=='__main__':
    data=dict(meet={s:meet(s) for s in (.1179,.117,.1188)},charges=assignments(),
              triangles={L:triangles(L) for L in (8,12,16)},one_loop_N={n:48-4*n for n in (12,24,45)})
    print(data['meet'][.1179],data['triangles'][12])
    (HERE/'ultraviolet.json').write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
