"""Independent numerical checks of the mass scales and the BAO fits.
Python 3.9+, NumPy and SciPy. All inputs are stated here.
Huang & Zhou 2009.04851 Tables 2-3, bottom_tau and HN1/6.
DESI DR2 2503.14738 Table IV, Planck 1807.06209 Eq. 12, YM204.
These are reduced fits, not full Planck or DESI likelihoods.
"""
from pathlib import Path
from math import sqrt, exp, log, pi
import json
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, least_squares
from scipy.linalg import solve_triangular

OUT=Path(__file__).resolve().parent
Z=np.array([.295,.510,.706,.934,1.321,1.484,2.330])
BAO=np.array([7.942,13.588,21.863,17.351,19.455,21.576,17.641,27.601,
              14.176,30.512,12.817,38.988,8.632])
SD=np.array([.075,.167,.425,.177,.330,.152,.193,.318,.221,.760,.516,.531,.101])
R=np.eye(13)
for i,r in enumerate([-.459,-.404,-.416,-.434,-.500,-.431]):
    R[1+2*i,2+2*i]=R[2+2*i,1+2*i]=r
CHOLESKY=np.linalg.cholesky(R)
NU=.063742/93.14
X,W=leggauss(32)
NODES=.5*Z[:,None]*(X+1)
WEIGHTS=.5*Z[:,None]*W
T79=.3163254108


def bao_residual(om,scale,rad):
    def inv_hubble(z):
        return (1+om*((1+z)**3-1)+rad*((1+z)**4-1))**(-.5)
    dh=scale*inv_hubble(Z)
    dm=scale*np.sum(WEIGHTS*inv_hubble(NODES),axis=1)
    vec=np.r_[(dm[0]**2*Z[0]*dh[0])**(1/3), np.c_[dm[1:],dh[1:]].ravel()]
    return solve_triangular(CHOLESKY,(vec-BAO)/SD,lower=True)


def drag(om,ob,nu):
    return 55.154*exp(-72.3*(nu+.0006)**2)*om**(-.25351)*ob**(-.12807)


def joint(params,mode='ym204',ratio=16/3):
    om,h=params
    wm=om*h**2
    cb=wm-NU
    ob=cb/(1+ratio)
    rd=drag(wm if mode=='ym204' else cb,ob,NU)
    if mode!='aubourg':
        rd*=147.09/drag(.1430 if mode=='ym204' else .1430-.000644,.02237,.000644)
    return np.r_[bao_residual(om,299792.458/(100*h*rd),4.183e-5/h**2),
                 (om*h**3-.09633)/.00029]


def fit(f,x):
    sol=least_squares(f,x,xtol=1e-13,ftol=1e-13,gtol=1e-13)
    assert sol.success
    r=sol.fun
    return dict(best=sol.x.tolist(),chi2=float(r@r),dof=len(r)-len(x),
                prior_chi2=float(r[-1]**2) if len(r)==14 else None,
                whitened_residuals=r.tolist())


def cosmology():
    cases={}
    for mode in ['ym204','aubourg','cb_with_fiducial']:
        cases[mode]=fit(lambda p:joint(p,mode),[.30,.68])
    cases['line_at_3044']=fit(lambda p:joint(p,ratio=2.75+.8516524412258961*3.044),[.30,.68])
    cases['BAO_free_scale_flat']=fit(lambda p:bao_residual(*p,rad=9.18e-5),[.30,29.5])
    cases['T79_free_h']=fit(lambda p:joint([T79,p[0]]),[.67])
    h=(.09633/T79)**(1/3)
    fixed=joint([T79,h])
    cases['T79_central_h']=dict(om=T79,h=h,chi2=float(fixed@fixed))
    y=BAO[2::2]**(-2.)
    dy=2*SD[2::2]/BAO[2::2]**3
    mat=np.c_[(1+Z[1:])**3,np.ones(len(y))]/dy[:,None]
    coef=np.linalg.lstsq(mat,y/dy,rcond=None)[0]
    cases['derivative_only']=dict(slope_intercept=coef.tolist(),dof=4,chi2=float(sum((mat@coef-y/dy)**2)))
    cases['fiducial_rescale_fraction']=147.09/drag(.143,.02237,.000644)-1
    assert abs(cases['ym204']['chi2']-10.6305)<.0001
    assert abs(cases['BAO_free_scale_flat']['chi2']-10.5517)<.0001
    return cases


def masses():
    # Up, down, lepton. Heavy generation first in each column.
    mz=91.1876
    m=np.array([[168.26,2.839,1.72856],[.620,.05316,.101766],[.00123,.00267,.00048307]])
    beta=np.array([4.1,-19/6,-7])
    e2=4*pi/127.95
    g2_init=np.array([5*e2/3/(1-.23122),e2/.23122,4*pi*.1179])
    # Solve the gauge equations analytically. Integrate log Yukawas.
    def rhs(t,logy):
        g2=1/(1/g2_init-t*beta/(8*pi*pi))
        scalar=np.array([[.85,2.25,8],[.25,2.25,8],[2.25,2.25,0]])@g2
        y2=np.exp(2*logy.reshape(3,3))
        tr=sum(y2@np.array([3,3,1]))
        splitting=y2.copy()
        splitting[:,0]-=y2[:,1]
        splitting[:,1]-=y2[:,0]
        return (tr-scalar+1.5*splitting).ravel()/(16*pi*pi)
    end=log(1e18/mz)
    sol=solve_ivp(rhs,[0,end],np.log(m.ravel()*sqrt(2)/246.22),dense_output=True,
                  method='DOP853',rtol=1e-12,atol=1e-13)
    assert sol.success
    t0=brentq(lambda t:sol.sol(t)[1]-sol.sol(t)[2],0,end)
    grid=np.linspace(0,end,4000)
    def ratios(t):
        y=np.exp(sol.sol(t)).reshape(3,3)
        a,b,c=(y[:-1]/y[1:]).T
        return dict(scale_GeV=mz*exp(t),down_lepton=np.sqrt(b*c).tolist(),up=a.tolist(),
                    bottom_tau=float(y[0,1]/y[0,2]))
    out=dict(step_formula=[16*sqrt(3),64,256,512],MZ=ratios(0),
             HN1_left_grid=ratios(grid[grid<t0][-1]),crossing=ratios(t0))
    assert abs(out['HN1_left_grid']['down_lepton'][0]-29.25556)<1e-5
    return out


if __name__=='__main__':
    data=dict(BAO=cosmology(),mass_ratios=masses())
    (OUT/'observations.json').write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
    for k,v in data['BAO'].items():
        print(k, v.get('chi2') if isinstance(v,dict) else v)
    print(data['mass_ratios'])
