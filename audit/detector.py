"""D109-122, T171(s). Recompute the detector responses from the track geometry.
Project directly on the impact plane, compare individual sensor radii with the
log bins in the T171 calculation, and bound the flux-averaged thermal response.
"""
from math import pi,sqrt,log,cos,sin,exp,log10
import json
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from model import OUT,HBAR,G,MP

KB=1.380649e-23
SIGMA=238000/sqrt(2)
VESC=544000.
LAB=1e3*np.array([40.3,250.1,13.2])
L=5.
MASS=.6
NS=100
R=(3*MASS/(4*pi*11300))**(1/3)
W=.04*pi
GAM=4*MASS*KB*.015*W/1e10
N=1200
SEED=2026121671
BLOCKS=700

def speed_moment(q):
    # Shift a truncated isotropic Maxwellian to the lab, before flux weighting.
    U=np.linalg.norm(LAB)
    def w(x):return x*x*exp(-x*x/(2*SIGMA**2))
    def g(x):return ((x+U)**(q+2)-abs(x-U)**(q+2))/(2*x*U*(q+2))
    return quad(lambda x:w(x)*g(x),0,VESC,points=[U])[0]/quad(w,0,VESC)[0]

def tracks():
    rng=np.random.default_rng(SEED)
    # Advance through exactly the draws for unrelated T171(r) checks.
    for i in range(40):rng.normal(size=(100000,3))
    for i in range(50):
        rng.integers(0,2000000,4000);rng.random(8000)
    w=rng.normal(0,SIGMA,(800000,3))
    gal=w[(w*w).sum(axis=1)<VESC**2][:400000]
    v=np.linalg.norm(gal-LAB,axis=1)
    lines=[]
    attempts=0
    while len(lines)<N:
        attempts+=1
        u=rng.normal(size=3);u/=np.linalg.norm(u)
        q=np.eye(3)[int(abs(u[0])>=.9)]
        e=q-(u@q)*u;e/=np.linalg.norm(e)
        h=np.cross(u,e)
        r=sqrt(3*rng.random())*L/2
        phi=2*pi*rng.random()
        x=r*cos(phi); y=r*sin(phi)
        origin=e*x+h*y
        t=(-L/2-origin)/u; t2=(L/2-origin)/u
        if np.min(np.maximum(t,t2))<np.max(np.minimum(t,t2)):continue
        lines.append((e,h,x,y))
    speeds=v[rng.choice(len(v),N,p=v/v.sum())]
    return lines,speeds,attempts

def samples():
    lines,v,n=tracks()
    c=(np.arange(NS)-(NS-1)/2)*(L/(NS-1))
    lo=log(R*.999)
    dl=(log(10)-lo)/BLOCKS
    centers=np.exp(lo+dl*(np.arange(BLOCKS)+.5))
    bins=np.empty((N,BLOCKS))
    thermal=np.empty((N,2))
    rmin=[]
    for i,(e,h,x,y) in enumerate(lines):
        if i%200==0:print('Projected tracks',i,flush=True)
        def project(d,shift):
            return ((d[0]*c[:,None,None]+d[1]*c[None,:,None])+d[2]*c[None,None,:]-shift).ravel()
        X=project(e,x); Y=project(h,y)
        b2=X*X+Y*Y
        b=np.sqrt(b2);clip=np.maximum(R,b)
        rmin.append(float(b.min()))
        orient=(e[0]*X+h[0]*Y)**2/b2
        t=((np.log(clip)-lo)/dl).astype(np.int64)
        assert t.min()>=0 and t.max()<BLOCKS
        bins[i]=np.bincount(t,weights=orient,minlength=BLOCKS)
        thermal[i,0]=np.sum(orient/(clip*clip*clip))
        thermal[i,1]=np.sum(orient/(b*b*b))
    thermal*=((G*MASS)**2/GAM/v)[:,None]
    # All responses returned here are SNR per kilogram of passing mass.
    return v,bins,centers,np.sqrt(thermal),dict(accepted=N,proposals=n,mean_speed=float(v.mean()),
                    min_impact_m=min(rmin),median_min_impact_m=float(np.median(rmin)))

def gas(M,v):
    m=.001;d=.01;T=.010
    a=1.e-10*(m/1e4)**(2/3)*sqrt(4*1.66053906660e-27*KB*T)
    floor=2*G*M*m*sqrt(10/(d**4*v*a))
    ratio=4*m*HBAR/((d/v)**2*a)
    equality=5*log10(ratio)
    return dict(asymptote=floor,equality_dB=equality,snr_at_equality=floor/sqrt(2),
        snr_at_94_6=floor/sqrt(1+ratio*10**(-94.6/5)),
        dB_for_10=5*log10(ratio/((floor/10)**2-1)) if floor>10 else None)

def main():
    model=json.loads((OUT/'model.json').read_text())
    mass={k:r['mass_ug'] for k,r in model['gr']['closures'].items() if k in ('cap','area','corner')}
    mass.update(caption=15.,earlier=17.533,planck=MP)
    v,H,b,T,summary=samples()
    def response(db):
        # Optimize integration time respecting the transit time and use the
        # published third regime at long integration times.
        xi=10**(db/10)
        topt=2*sqrt(HBAR*MASS/GAM)/xi
        tau=2*b/v[:,None]
        tt=np.maximum(tau,topt)
        noise=4*HBAR*MASS/(tt*xi*xi)+GAM*tt
        if topt>=1/W:
            noise=np.where(tau<topt,MASS*HBAR*W/(xi*xi)+GAM/W,noise)
        return np.sqrt(2*(G*MASS)**2*np.sum(H/(b*b*noise),axis=1))/v
    q10=lambda arr:float(np.quantile(arr,.1))
    inf=response(250.)
    onset=brentq(lambda d:q10(response(d))/q10(inf)-.9,50,150)
    mean=speed_moment(1)
    area=1.5*L*L
    results={}
    grid=np.arange(35,111,dtype=float)
    qgrid=[q10(response(d))*1.e-9 for d in grid]
    for label,ug in mass.items():
        M=ug*1.e-9
        K=(G*M*MASS)**2/GAM
        bound=K*pi*NS**3/(R*mean*area)
        point=3*pi*NS**3/area*(3/7)*(K/100)**(2/3)*speed_moment(1/3)/mean
        sim=M*T[:,0]; unbound=M*T[:,1]
        # This is a population bound. An empirical second moment on 1,200
        # crossing lines has Monte Carlo error, even with exact sensor sums.
        mean_square_se=float(np.std(sim**2,ddof=1)/sqrt(len(sim)))
        results[label]=dict(mass_ug=ug,Qin_bin_q10_limit=q10(inf)*M,Qin_bin_at_onset=q10(inf)*.9*M,
            Qin_bin_at_79_7=q10(response(79.7))*M,direct_q10_limit=q10(sim),
            direct_q10_point=q10(unbound),mean_square_snr=float(np.mean(sim**2)),
            mean_square_se=mean_square_se,
            max_snr=float(sim.max()),count_ge_10=int(sum(sim>=10)),count_ge_10_point=int(sum(unbound>=10)),
            mean_square_upper_bound=bound,prob_ge10_upper_bound=bound/100,
            point_prob_ge10_upper_bound=point,point_simpler_upper_bound=3*pi*NS**3/area*(3/7)*(K/(100*mean))**(2/3),
            carney=gas(M,mean))
        print(label,'at 79.7, infinity, point, gas',*[round(results[label][x],6)
                for x in ('Qin_bin_at_79_7','Qin_bin_q10_limit','direct_q10_point')],round(results[label]['carney']['asymptote'],6))
    out=dict(seed=SEED,track_stats=summary,mean_speed=mean,mean_v_to_one_third=speed_moment(1/3),
             sensor_radius_m=R,gamma_thermal=GAM,db_at_90pct=onset,results=results,
             Qin_dB=grid.tolist(),Qin_bin_q10_per_microgram=qgrid)
    print(summary,'onset dB',onset)
    (OUT/'detector.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')

if __name__=='__main__':main()
