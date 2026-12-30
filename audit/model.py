"""Independent Gravity 2 finite geometry, GR, cavity and detector checks.
Python 3.9+, NumPy and SciPy. T183 is opened read-only. No runner imports.
"""
from pathlib import Path
from itertools import combinations, product
from math import acosh, sqrt, pi, log, exp
import sqlite3, json
import numpy as np
from scipy.linalg import expm
from scipy.optimize import brentq

OUT=Path(__file__).resolve().parent
ROOT=OUT.parents[1]
HBAR=1.054571817e-34
C=299792458.
G=6.67430e-11
MP=sqrt(HBAR*C/G)*1e9
KAPPA=2.595934038/4
P=-.5+3*sqrt(2)/16+sqrt(15)/20
C0=.5-sqrt(2)/16-sqrt(15)/60
M0=-32*P
AREA=sqrt(6/pi)
VOL=(6/pi)**(1/3)
MU=M0/2
CAP=M0/(3*pi/4)


def stasis():
    # Occupation n across six eigenslots, including the constant spatial mode.
    t4,t6=sqrt(4/8),sqrt(6/10)
    weight=(3*t4+2*t6)/6
    n=-4*P/weight
    e0,b0=C0-P,C0+P
    e,b=e0-n*weight/3,b0+n*weight/6
    assert abs(e-1/3)+abs(b-1/3)<1.e-13
    # A counterexample to deducing a singular wall from the endpoint data alone.
    # Convex interpolation between the specified SPD matrices.
    t=np.linspace(0,1,1001)
    det=(((1-t)*e0+t*e)*((1-t)*b0+t*b))**3
    return dict(E0=e0,B0=b0,mean_t=weight,n_six=n,n_positive_total=n*5/6,
                E=e,B=b,det_filled=(e*b)**3,det_preserve_c0=C0**6,
                min_det_on_1001_sample_interpolation=min(det))


def check_quartic():
    # F2[x] monic quartic irreducibility: exclude x, x+1 and the unique
    # monic irreducible quadratic x^2+x+1.
    f=[1,-19,130,-376,381]
    residues={}
    for a in [[1,0],[1,1],[1,1,1]]:
        r=[x%2 for x in f]
        for j in range(len(r)-len(a)+1):
            if r[j]:
                for i,b in enumerate(a): r[i+j]^=b
        assert any(r)
        residues[str(a)]=r[1-len(a):]
    return dict(integers=f,mod2=[x%2 for x in f],remainders_mod2=residues)


def cap_x2(t):
    return 3*(t-np.sin(t)*np.cos(t))/(2*np.sin(t))


def gravity():
    db=ROOT/'python_algos/sedenion_sm/cache_kernels/xi_network/xi_network.sqlite'
    with sqlite3.connect(db.as_uri()+'?mode=ro&immutable=1',uri=True) as con:
        rows=list(con.execute('SELECT total,h,couplings,window,y2 FROM n_of WHERE abs(xi-1./6.)<1e-12 AND n=3 ORDER BY total'))
        ranges=list(con.execute('SELECT n,count(*),min(total),max(total) FROM n_of WHERE abs(xi-1./6.)<1e-12 GROUP BY n ORDER BY n'))
    ns=np.array([r[0] for r in rows])
    results=dict(num_rows=len(ns),n_ranges=ranges,stiffness=[min(ns),max(ns)],
                 a_over_lP=[sqrt(KAPPA*n) for n in (min(ns),max(ns))],closures={})
    for key,r,mu in [('cap',VOL,CAP),('area',AREA,MU),('corner',sqrt(3),MU),('link',1.,MU),('doubled',2.,MU)]:
        target=2*mu/(KAPPA*r)
        mass=mu*MP/sqrt(KAPPA*target)
        near=min(rows,key=lambda v:abs(v[0]-target))
        d=dict(R_over_a=r,N_star=target,x_at_star=M0/(KAPPA*r*target),mu=mu,mass_ug=mass,
               inside=bool(min(ns)<=target<=max(ns)),count_within_1e_minus_10=int(sum(abs(ns-target)<1e-10)),
               nearest_row_N_h_couplings_window_y2=near,nearest_delta_N=near[0]-target)
        if key!='cap':
            x=target/ns
            d.update(x_min=min(x),x_max=max(x),ordinary_exterior_rows=int(sum(x<=1)),
                     reversed_orientation_positive_rows=int(sum((x>1)&(x<2))),nonpositive_rows=int(sum(x>=2)),
                     rs_over_R_N4=1-(1-target/4)**2,
                     nearest_rs_over_R=1-(1-target/near[0])**2)
        results['closures'][key]=d
    # YM160 uses the twice-compactness formula in a denominator missing a 2.
    cap_N=results['closures']['cap']['N_star']
    theta=brentq(lambda t:cap_x2(t)-M0/(KAPPA*VOL*cap_N),1.e-6,pi/2)
    results['figure6']=dict(printed_curve_peak_N=M0/(KAPPA*VOL*cap_x2(pi/2)),
         printed_curve_height_at_mark=float(np.sin(theta)**2),corrected_peak_N=cap_N,
         regular_static_limit_N=2*M0/(KAPPA*VOL*cap_x2(np.arcsin(sqrt(8/9)))),
         proper_volume_in_a3_if_euclidean_volume_8=pi*pi*VOL**3)
    return results


def shift(v,j,by=1):
    return tuple(a+by*(i==j) for i,a in enumerate(v))


def cavity(centers):
    # Coordinates of free vertices in lattice steps. Add the shared face centers.
    v={tuple(2*x for x in c) for c in centers}
    extra={shift(u,i) for u in v for i in range(3) if shift(u,i,2) in v}
    links=sorted({(shift(u,i,b),i) for u in v|extra for i in range(3) for b in (0,-1)})
    col={x:i for i,x in enumerate(links)}
    F=[]
    for x in product(range(-2,6),repeat=3):
        for i,j in combinations(range(3),2):
            line=[0]*len(links)
            for edge,sign in (((x,i),1),((shift(x,i),j),1),((shift(x,j),i),-1),((x,j),-1)):
                if edge in col: line[col[edge]]=sign
            if any(line): F.append(line)
    f=np.array(F,dtype=int)
    return f.T@f


def characteristic(s):
    # Faddeev-LeVerrier using unbounded integer arithmetic.
    n=len(s); eye=np.eye(n,dtype=object); b=eye
    coeff=[1]
    for k in range(1,n+1):
        a=s@b
        ck,r=divmod(-int(np.trace(a)),k)
        assert r==0
        b=a+ck*eye
        coeff.append(ck)
    assert not np.any(b)
    return coeff


def exact_factors(poly):
    factors=[[1,-k] for k in range(12)]+[[1,-8,14],[1,-12,34],[1,-8,13],[1,-12,33],
                [1,-21,158,-504,573],[1,-19,130,-376,381]]
    mult=[]
    for f in factors:
        n=0
        while len(poly)>=len(f):
            r=poly[:]; q=[]
            for j in range(len(poly)-len(f)+1):
                q.append(r[j])
                for l,a in enumerate(f): r[j+l]-=q[-1]*a
            if any(r): break
            n+=1; poly=q
        if n: mult.append([f,n])
    return mult,poly


def probability(modes,energy,g,t,trotter=0):
    """Same single-excitation layout as YM157. Perturbed times/bands are sensitivity checks."""
    n=len(modes)+1
    h=np.diag([0.]+[float(w-energy) for w in modes])
    h[0,1:]=h[1:,0]=g
    if not trotter: return float(1-abs(expm(-1j*t*h)[0,0])**2)
    u=np.eye(n,dtype=complex)
    for j in list(range(1,n))+list(range(n-1,0,-1)):
        sub=np.zeros_like(h)
        sub[0,j]=sub[j,0]=g
        sub[j,j]=h[j,j]
        u=expm(-.5j*t*sub/trotter)@u
    return float(1-abs(np.linalg.matrix_power(u,trotter)[0,0])**2)


def spectral():
    centers=[(0,0,0),(1,0,0),(0,1,0)]
    specs={}; unique=[]; all_modes=[]
    for key,geom in [('single',centers[:1]),('two',centers[:2]),('L',centers),('line',centers[:2]+[(2,0,0)])]:
        s=cavity(geom)
        w=np.linalg.eigvalsh(s)
        e=np.arccosh(1+w[w>1e-9]/2.)
        u=[v for i,v in enumerate(e) if not i or v-e[i-1]>1e-7]
        unique.append(u); all_modes.append(e)
        m=characteristic(s); factors,rem=exact_factors(m)
        if key!='line': assert rem==[1]
        j=int(np.argmin(abs(e-len(geom)*MU)))
        val=2*(np.cosh(e[j])-1)
        specs[key]=dict(links=len(w),nullity=len(w)-len(e),charpoly_high_to_low=m,
            factors_multiplicities=factors,remainder=rem,positive_tones=e.tolist(),
            distinct=u,nearest_tone=e[j],lambda_near=val,
            index_1based=dict(full=j+1+len(w)-len(e),positive=j+1,distinct=int(np.argmin(abs(np.array(u)-e[j])))+1),
            detuning=e[j]-len(geom)*MU)
    u1,u2,u3,_=unique
    specs['L']['irreducibility']=check_quartic()
    assert [specs['L']['irreducibility']['integers'],1] in specs['L']['factors_multiplicities']
    g=(u2[0]-2*MU)/sqrt(48)
    t=pi/(2*g)
    b3=[u3[0],u1[0],min(u3,key=lambda v:abs(v-3*MU))]
    bands=[u1+[u1[-1]],[u2[0],u2[len(u2)//2],u2[-1]],b3]
    est=[]
    for k,band in enumerate(bands,1):
        energy=k*MU
        est.append(dict(k=k,band=band,E=energy,truncated=probability(band,energy,g,t),
                   strang_3=probability(band,energy,g,t,3),half_time=probability(band,energy,g,t/2),
                   double_time=probability(band,energy,g,t*2),
                   half_coupling=probability(band,energy,g/2,t),
                   all_distinct_equal_coupling=probability(unique[k-1],energy,g,t),
                   all_modes_equal_coupling=probability(all_modes[k-1],energy,g,t),
                   cap_mass_fixed_band=probability(band,k*CAP,g,t)))
    specs['model']=dict(g=g,t=t,arms=est,
           cap_E3=3*CAP,cap_nearest_tone=min(u3,key=lambda x:abs(x-3*CAP)),
           fractional_gap_relative_to_mode=1-3*MU/b3[-1],
           joint_velocity_at_nominal_threshold=sqrt(1-(3*MU/b3[-1])**2))
    return specs


def sky(gr):
    beta=7/8*(4/11)**(4/3)
    ratio=15/4*(1+beta*3.044)-1
    a=dict(slope=15*beta/4,ratio_at_3044=ratio,difference_from_16_3=ratio-16/3,
           R_eq_from_16_3=.75*(1+beta*3.044)/(1+16/3),
           Neff_intersection=(16/3-2.75)/(15*beta/4),
           projected_percent=100*(15*beta/4)*.045/ratio)
    v=356000.
    obs={}
    for mass in [gr['closures'][k]['mass_ug'] for k in ('cap','area','corner')]+[15.,17.533]:
        kg=mass*1.e-9
        flux=[rho*1.78266192e-27*1.e6/ kg*v*365.25*86400. for rho in (.3,.4)]
        obs['%.4f'%mass]=dict(flux=flux,interval_years=[1/x for x in flux],
             impulse=2*G*kg*.001/(.01*v),duration=.01/v,
             Xe_eV_at_1fm_100kms=2*G**2*kg**2*130.905*1.6605390666e-27/(1e-15*1e5)**2/1.602176634e-19,
             eV_per_m=4*pi*G**2*kg**2*2700*log(1.e15)/v**2/1.602176634e-19)
    return dict(equality=a,detector=obs,at_dB_marks_in_plot=[.29/sqrt(2),15/sqrt(2)],
                at_rounded_dB_labels=[.29/sqrt(1+10**((79.7-80)/5)),15/sqrt(1+10**((94.6-95)/5))])


if __name__=='__main__':
    gr=gravity(); spec=spectral()
    result=dict(c0=C0,P0=P,empty_clock=sqrt((C0-P)/(C0+P)),stasis=stasis(),M0=M0,mu_wall=MU,mu_cap=CAP,
                gr=gr,cavities=spec,sky=sky(gr))
    (OUT/'model.json').write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
    for k,v in gr['closures'].items(): print(k,v)
    print(gr['figure6'])
    for tag in ('L','line'):
        print(tag,spec[tag]['index_1based'],spec[tag]['nearest_tone'],spec[tag]['distinct'])
    print(spec['model'])
