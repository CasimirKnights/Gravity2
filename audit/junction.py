"""M182-195, D74-85. Test static completion of the at-rest junction.
G=c=1 for derivatives with respect to radius. No energy exchange across a
spherical surface. Flat interior, Schwarzschild exterior, ordinary branch.
This is a conditional perfect-fluid stability test, not a microscopic EOS.
"""
import json, sqlite3
from math import pi, sqrt, sin, cos, acosh, log, exp
import sympy as sp
from scipy.optimize import brentq
from model import ROOT,OUT,G,C,HBAR,KAPPA,M0,MP,AREA,VOL,CAP

def algebra():
    a,m,w,b,y,x=sp.symbols("R m w b y x",positive=True)
    # Conservation of intrinsic stress, w=p/sigma, b=dp/dsigma, m=4 pi a^2 sigma
    dm=-2*m*w/a
    dw=-2*(1+w)*(b-w)/a
    def diff(f):return sp.factor(sp.diff(f,a)+sp.diff(f,m)*dm+sp.diff(f,w)*dw)
    energy=m-m*m/(2*a)
    first=sp.factor((a/m*diff(energy)).subs(m,a*(1-y)))
    w0,=sp.solve(first,w)
    assert (w0-(1-y)/(4*y)).simplify()==0
    scaled=sp.factor((a*a/m*diff(diff(energy))).subs(m,a*(1-y)).subs(w,w0))
    bmin,=sp.solve(scaled,b)
    assert (scaled-(1+3*y)*(b-bmin)).simplify()==0
    assert sp.factor(bmin-(1-y)*(1+2*y+3*y*y)/(4*y*y*(1+3*y)))==0
    assert (sp.factor(sp.together(1-bmin)*4*y*y*(1+3*y))-(15*y**3+3*y**2-y-1)).simplify()==0
    # A trace-free surface stress obeys -sigma+2 p=0. Compare the redshifted
    # active mass for a static shell with the exterior Schwarzschild mass.
    yt,=sp.solve(2*w0-1,y)
    assert yt==sp.Rational(1,3)
    assert sp.simplify(y*(1+2*w0)-(1+y)/2)==0
    assert sp.simplify(bmin.subs(y,yt))==sp.Rational(3,2)
    # Static uniform density cap, first correction to the mass ratio.
    q=sp.Rational(3,2)*(x-sp.sin(x)*sp.cos(x))/sp.sin(x)**3
    return dict(R_energy_derivative_over_m=str(first),p_over_sigma=str(w0),
           R_squared_energy_second_derivative_over_m=str(scaled),
           min_dp_dsigma=str(sp.factor(bmin)),cap_ratio_series=str(q.series(x,0,6)),
           tracefree_y=str(yt),tracefree_GM_over_R=str((1-yt**2)/2),
           tracefree_threshold=str(bmin.subs(y,yt)))

def threshold(y):
    return (1-y)*(1+2*y+3*y*y)/(4*y*y*(1+3*y))

def roots():
    # j0=j1, (z j2)'=0 and j2=0 respectively. Trigonometric expressions,
    # with positive powers of z cleared so that all tested roots are nonzero.
    def spinor(z):return (z-1)*sin(z)+z*cos(z)
    def tensor(z):return (6*z-z**3)*cos(z)+(3*z*z-6)*sin(z)
    def fixed(z):return (3-z*z)*sin(z)-3*z*cos(z)
    dr=brentq(spinor,1.5,2.9)
    nr=brentq(tensor,3,4.5)
    fr=brentq(fixed,5,6)
    assert abs(tensor(nr))<1e-9
    return dict(bag_root=dr,radial_derivative_root=nr,dirichlet_root=fr,
           proper_gap_a=dict(Maxwell=acosh(3.),Dirac=dr/AREA,quadrupole=nr/AREA))

def test_rows(r,rows,y0,gaps):
    nstar=M0/(KAPPA*r)
    se=[]
    for n,h,c,w,s in rows:
        x=nstar/n
        if x>=1:continue
        y=1-x
        se.append(dict(N=n,h=h,couplings=c,window=w,Y=s,x=x,y=y,C=1-y*y,
           p_over_sigma=x/(4*y),critical_dp_dsigma=threshold(y),
           ADM_mass_a=M0*(1+y)/2))
    possibles=[r for r in se if r['critical_dp_dsigma']<1]
    assert possibles==[r for r in se if r['y']>y0]
    bounded=[r for r in se if r['p_over_sigma']<=1]
    assert bounded==[r for r in se if r['y']>=.2]
    return dict(Nstar=nstar,N_DEC_min=nstar/.8,N_radial_necessary=nstar/(1-y0),
             positive_ordinary_rest=len(se),satisfy_static_DEC=len(bounded),admit_causal_slope=len(possibles),
             min_compactness=min(z['C'] for z in se),max_y=max(z['y'] for z in se),
             min_critical_slope=min(z['critical_dp_dsigma'] for z in se),
             min_pressure_ratio=min(z['p_over_sigma'] for z in se),
             candidates=possibles,energy_comparison={k:dict(
                local_gap_a=e,threshold_y=M0/(2*e-M0),
                max_redshifted_energy_a=max(z['y']*e for z in se),
                max_redshifted_energy_over_ADM=max(z['y']*e/z['ADM_mass_a'] for z in se),
                redshifted_below_ADM=sum(z['y']*e<z['ADM_mass_a'] for z in se))
                for k,e in gaps.items()})

def ball():
    result={}
    for label,r,mu in [('paper',VOL,CAP),('keep_proper_volume', (8/pi**2)**(1/3),CAP),
                       ('keep_density_and_areal_radius',VOL,M0)]:
        n=2*mu/(r*KAPPA)
        v=pi*pi*r**3
        bare=mu*3*pi/4
        result[label]=dict(radius_over_a=r,proper_volume_over_a3=v,mu0=bare,mu=mu,
                        density_ratio=(bare/v)/(M0/8),required_N=n,mass_ug=mu*MP/sqrt(KAPPA*n))
    return result

def lifetime():
    # Numerical substitution only. The input action and prefactor are assumptions.
    t=sqrt(HBAR*G/C**5)
    tgoal=13.787e9*365.25*86400.
    need=log(tgoal/t)
    n=M0/(AREA*KAPPA)
    Earea=8*pi*(M0/2)**2/(KAPPA*n)
    values=dict(Planck_time=t,age_seconds=tgoal,required_log=need,
            area_log=Earea,cap_log=8*pi*CAP**2/(KAPPA*ball()['paper']['required_N']),
            unprotected_seconds=t*exp(Earea))
    return values

def main():
    checks=algebra()
    modes=roots()
    y0=brentq(lambda y:15*y**3+3*y**2-y-1,.2,.8,xtol=1e-15)
    assert abs(threshold(y0)-1)<1e-12
    f=ROOT/'python_algos/sedenion_sm/cache_kernels/xi_network/xi_network.sqlite'
    with sqlite3.connect(f.as_uri()+'?mode=ro&immutable=1',uri=True) as con:
        rows=list(con.execute('SELECT total,h,couplings,window,y2 FROM n_of WHERE abs(xi-1./6.)<1e-12 AND n=3 ORDER BY total,h,couplings,window,y2'))
    assert len(rows)==168
    area=test_rows(AREA,rows,y0,modes['proper_gap_a'])
    corner=test_rows(sqrt(3.),rows,y0,{})
    out=dict(derivatives=checks,y_threshold=y0,C_threshold=1-y0*y0,
            R_over_GM_threshold=2/(1-y0*y0),modes=modes,area=area,corner=corner,cap=ball(),lifetime=lifetime())
    print('Pressure and stability',checks)
    print('y, C, R/GM',y0,out['C_threshold'],out['R_over_GM_threshold'])
    for name in ('area','corner'):
        print(name,{k:v for k,v in out[name].items() if k!='candidates'})
    print(modes,ball(),out['lifetime'])
    (OUT/'junction.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')

if __name__=='__main__':main()
