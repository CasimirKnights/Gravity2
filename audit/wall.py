"""Independent check of the conditional conducting wall in YM180.

The radial wave equation is solved directly on u = asinh((r-R)/eps).
This avoids inverting the tortoise coordinate. All derivatives of the wave used
in the state vector are with respect to r*, and flux is matched on the two leads.
The assumed core taper, width, angular product, and 2-photon convention are
inputs of the paper's supporting model, not predictions of this check.
"""
from math import pi, sqrt, sinh, asinh, cosh, log, exp
from pathlib import Path
from fractions import Fraction
import json
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from model import HBAR,C,G,AREA,MU,P,C0

HERE=Path(__file__).resolve().parent
TAU=log(13.787e9*365.25*86400/sqrt(HBAR*G/C**5))
R=AREA
W=MU/2

def moments():
    # er, b_perp, b_r/y^2, e_perp/y^2 with common radial factors stripped.
    f=Fraction
    ang=[1-f(1,3),(1+f(1,3))/2,f(1,3)-f(1,5),(f(1,3)+f(1,5))/2]
    assert ang[0]*ang[3]==2*ang[1]*ang[2]
    return [str(v) for v in ang]

def lattice(n):
    # Tensor product Gauss integration of the Brillouin octant. The averaged
    # weights give an independent check of the 120^3 midpoint rule in YM180.
    nodes,weights=np.polynomial.legendre.leggauss(n)
    z=4*np.sin((nodes+1)*pi/4)**2
    r=z[:,None]+z[None,:]
    wt=(weights[:,None]*weights[None,:])/8
    sums=np.zeros(4)
    for y,wy in zip(z,weights):
        u=r+y
        m=wy*wt/np.sqrt(u*(u+4))
        # s^2=u and sinh(omega)=sqrt(u*(u+4))/2
        sums+=[np.sum(m*r),np.sum(m*(u+y)*.5),np.sum(m*r*y),np.sum(m*(u+y)*y*.5)]
    er,bp,br,ep=sums
    return dict(points=n**3,eta_product=sqrt(er*ep/(bp*br)),k_perp=sqrt(ep/bp),er=er,bp=bp,br_coeff=br,ep_coeff=ep)

def scattering(width,alpha,k,product=sqrt(2),rtol=3.e-10,ell=1):
    eps=width*R
    pref=k if alpha==1 else k/R
    def potential(y):
        r=R+y
        t=max(0.,min(1.,(r/R-.35)/.30))
        return t*t*(3-2*t)*(1.+(product-1.)/(1.+4*(y*y+eps*eps)))*ell*(ell+1)/(r*r)
    y0,y1=-.8*R,16.-R
    u0,u1=asinh(y0/eps),asinh(y1/eps)
    left=sqrt(W*W-potential(y0)); right=sqrt(W*W-potential(y1))
    def ode(u,z):
        dy=eps*cosh(u)
        scale=dy+dy**(1-alpha)/pref
        return [scale*z[1], scale*(potential(eps*sinh(u))-W*W)*z[0]]
    # Re-normalize at interval boundaries so even the most opaque sample is safe.
    spacing=min(.60,45.*pref*eps) if alpha==2 else .60
    nodes=np.linspace(u1,u0,int(np.ceil((u1-u0)/spacing))+1)
    logscale=0.
    z=[1.+0j,1j*right]
    for a,b in zip(nodes[:-1],nodes[1:]):
        f=solve_ivp(ode,(a,b),z,rtol=rtol,atol=rtol*.01,method='DOP853')
        assert f.success
        norm=float(np.max(np.abs(f.y[:,-1])))
        assert np.isfinite(norm) and norm>0
        logscale+=log(norm)
        z=f.y[:,-1]/norm
    incoming=(z[0]+z[1]/(1j*left))*.5
    neg_log_T=2*(logscale+log(abs(incoming)))-log(right/left)
    return 2*neg_log_T

def main():
    lat=[lattice(i) for i in (24,48,80)]
    k,raw=lat[-1]['k_perp'],lat[-1]['eta_product']
    assert abs(k-lat[-2]['k_perp'])<1e-8
    info=dict(isotropic_angular_coefficients=moments(),cubic_quadrature=lat,
              density_at_assumed_standing_pinch=2*(C0-P),density_at_zero_pressure=-4*P,
              R=R,omega=W,cosmic_log=TAU,barrier_product_ell1=2*sqrt(2)/(R*R),omega_squared=W*W,
              reg_examples=[])
    archive,=(HERE.parents[1]/'ym_closure_20261213').glob('ym180*_results.json')
    data=json.loads(archive.read_text())
    def find_layer(obj,needle):
        if isinstance(obj,dict):
            for key,q in obj.items():
                if key.startswith(needle):return q
                a=find_layer(q,needle)
                if a:return a
    for a in [1,2]:
        layer=find_layer(data,'layer_2'+'AB'[a-1]+'_')
        orig=layer['critical_eps_over_R_for_13p8_Gyr']
        def crossing(p):
            lo,hi=((1.e-14,1.e-4) if a==1 else (.022,.2))
            objective=lambda u:scattering(exp(u),a,k,p)-TAU
            return exp(brentq(objective,log(lo),log(hi),xtol=3.e-10))
        target=crossing(sqrt(2))
        alt=crossing(raw)
        rows=[]
        for rec in layer['regularization_sweep']:
            width=rec['eps_over_R']
            old=rec['2photon_fullwave_2SE_over_hbar']
            curr=scattering(width,a,k)
            rows.append(dict(eps_over_R=width,old=old,recomputed=curr,difference=curr-old))
        zero=scattering(orig,a,k,ell=0)
        tight=scattering(target,a,k,rtol=1.e-11)
        assert abs(zero)<1.e-7 and abs(tight-TAU)<1.e-5
        comp=dict(alpha=a,old_critical=orig,critical=target,critical_using_unaveraged_product=alt,
            old_threshold_exponent=scattering(orig,a,k),root_tight_exponent=tight,free_control=zero,
            max_abs_vs_saved=max(abs(r['difference']) for r in rows),sweep=rows)
        print({tag:v for tag,v in comp.items() if tag!='sweep'},flush=True)
        info['reg_examples'].append(comp)
    (HERE/'wall.json').write_text(json.dumps(info,indent=2,allow_nan=False)+'\n')

if __name__=='__main__':
    main()
