"""Stress test across M154, M188, D65 and D162.
Input the gauge trajectory of the mass model into the T183 sector count.
Hold this field inventory fixed. No claim of a completed triplet threshold match.
The continuous-window choices are explicit fits of the cap under that assumption.
"""
from math import pi,log,sqrt
from functools import lru_cache
import json
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from flavour import archived_running,two_loop_bij,OUT
from stiffness import coef,band_integrands,sunset_polynomial
from model import KAPPA,CAP,VOL

def gauge(bg):
    a=1/(16*pi*pi)
    b=two_loop_bij(8)+8*np.array([[4/75,0,16/15],[0,0,0],[2/15,0,11/3]])
    q=np.array([4.8+8/15,-2,-7+8/6])
    def flow(t,g):
        return a*g**3*(q+a*(b@(g**2)-np.array([1.7,1.5,2])*.48**2))
    r=solve_ivp(flow,(0,18*log(2)),bg['g_MU'],method='DOP853',rtol=1e-13,atol=1e-15)
    assert r.success
    g=r.y[:,-1]
    return g

def count(s,g,Y,h=8):
    k1,k2,k3=g**2/(16*pi*pi)
    ky=.6*k1
    return float(3*s['a_f']*(16*k3+6*k2+10*ky/3)-4*s['a_v']*(24*k3+6*k2)+
                 h*s['a_s']*(3*k2+ky)+s['c_bare']*Y)

def audit():
    build,evolve=archived_running()
    bg=build()
    g=gauge(bg)
    delta=g[2]-sqrt(6/bg['beta3_star'])
    assert abs(delta)<1e-8
    T=json.loads((OUT/'stiffness.json').read_text())
    target=T['targets']['cap']['Nstar']
    assert abs(target-2*CAP/(KAPPA*VOL))<1e-12
    print('input cap',target,'gauge trajectory',g,'closure g3',delta,flush=True)
    f=band_integrands()
    u=sunset_polynomial()
    @lru_cache(None)
    def kernel(w,n=64):
        return coef(w,n,f,u)
    vals={}
    for w in (2,4,8):
        block=T['coefficients'][str(w)]['160']
        endpoints=sorted(count(block,g,y) for y in (0,1))
        assert max(abs(count(block,g,Y)-count(kernel(w),g,Y)) for Y in (0,1))<1e-9
        vals[w]=dict(interval=endpoints,required_Y=(target-count(block,g,0))/block['c_bare'])
    tuning={}
    # Numerical existence by bracketing, no assertion of uniqueness or of a
    # continuous physical regulator parameter in the author's theory.
    for y in (0.,.3956**2,1.):
        def residual(w,n=64):
            return count(kernel(w,n),g,y)-target
        root=brentq(residual,4.,8.,xtol=1.e-10)
        slope=(residual(root+.001)-residual(root-.001))/.002
        rem=residual(root,112)
        assert abs(rem)<1.e-8
        tuning[y]=dict(w=root,delta_N_order_112=rem,d_N_dw=slope)
        print('Y',y,tuning[y],flush=True)
    return dict(h=8,n=3,g_at_U=bg['g_U'],g123_at_cell=g.tolist(),delta_g3=delta,
            a_over_planck=bg['a_ball_over_lP'],N_required=target,available=vals,
            tuned_continuous_window=tuning)

if __name__=='__main__':
    ans=audit()
    (OUT/'window.json').write_text(json.dumps(ans,indent=2,allow_nan=False)+'\n')
