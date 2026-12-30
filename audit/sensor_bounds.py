"""Distributional upper bounds for the T171(s) discrepancy, in SI units.

Uniform impact area for each direction, conditional on crossing the cube.
Use L² as a lower bound on the projected area, so no angular average is
needed. All sensors can observe all three axes. Noise is independent.
For extended sensors, give an ideal filter all of the Newtonian waveform,
with white thermal impulse variance Gamma times the integration time.
For ideal point sensors, use the transverse impulse and noise in Qin
equations 4 and 13, including the lower limit 2b/v on integration time.

All values are upper bounds under the indicated assumptions. This code
does not infer settings used by an external team's implementation.
"""
from math import sqrt,pi,exp,log,inf,isclose
import json
from scipy.integrate import quad
from scipy.optimize import brentq
import numpy as np
from detector import MASS,KB,LAB,HBAR,SIGMA,GAM,VESC,G,R,NS,L,OUT,MP,speed_moment,W

N=NS**3
AREA=L**2
DENSITY=11300.
CUT=10.
XI=10**(80/10)
VREF=1e5

def velocities():
    """Return normalised speed densities for u=v/(100 km/s)."""
    U=np.linalg.norm(LAB)
    def shifted(t):
        v=VREF*t
        if v>=VESC+U:return 0.
        a=abs(v-U)/SIGMA
        b=min(v+U,VESC)/SIGMA
        return t*(exp(-.5*a*a)-exp(-.5*b*b))
    kinks=[(VESC-U)/VREF,(VESC+U)/VREF]
    def mb(t):return t*t*exp(-.5*(VREF*t/SIGMA)**2)
    def slow(t):return t*t*exp(-1.5*(VREF*t/SIGMA)**2)
    return (('local_flux',lambda u:u*shifted(u),kinks),
            ('local_field',shifted,kinks),
            ('MB_component',mb,[]),('MB_rms_speed',slow,[]))

def integrate_speed(pdf,kinks,fn,extra=()):
    cuts=sorted(set([0.,*kinks,*extra,inf]))
    return sum(quad(lambda t:pdf(t)*fn(t*VREF),low,high,
                    epsabs=1e-16,epsrel=5e-12,limit=150)[0] for low,high in zip(cuts,cuts[1:]))

def point_parameters(M):
    # S_i²/T² ≤ min(a²/b²,r³/b³), with T=10. The first follows from AM–GM
    # on the noise terms. The second drops quantum noise but keeps τ≥2b/v.
    h=(G*M*MASS)**2/CUT**2
    c=h*XI/(2*sqrt(HBAR*MASS*GAM))
    t=h/GAM
    return c,t

def point_bound(v,c,t):
    # P(sum X_i≥1) ≤ E sum min(1,X_i). No interference among the sensors.
    # For a<r the crossover is r³/a². Between a and this separation, the
    # plane integral is logarithmic. For a≥r the thermal bound suffices.
    a=sqrt(c)/v
    r=(t/v)**(1/3)
    return 3*pi*N/AREA*min(a,r)**2*(1+2*max(0.,log(r/a)))

def quadrature_check(c,t):
    """Use direct dimensionless impact-plane integration on both branches."""
    switch=(c**1.5/t)**.5
    diffs=[]
    for ratio in (.1,.95,1.,1.05,5.,25.):
        v=ratio*switch
        a=sqrt(c)/v
        r=(t/v)**(1/3)
        b0=min(a,r)
        def f(z):
            return 2*pi*z*min(1.,(a/(z*b0))**2,(r/(z*b0))**3)
        stops=sorted(set([0.,1.,(r/a)**3 if a<r else 1.,inf]))
        area=sum(quad(f,l,h,epsabs=1e-10)[0] for l,h in zip(stops,stops[1:]))*b0*b0
        diffs.append(abs(N*area/AREA/point_bound(v,c,t)-1))
    assert max(diffs)<1e-10
    return max(diffs)

def main():
    assert isclose(R**3,3*MASS/(4*pi*DENSITY))
    assert isclose(GAM,4*MASS*KB*.015*W/1e10)
    assert 2*sqrt(HBAR*MASS/GAM)/XI<1/(4*W)
    # Green's identity for the Newtonian potential and a uniform sphere
    # give ∫|F|² d³r = (GMm)² · (4π/R) · (1/5+1). The density-cap
    # bound replaces 1/5+1 by 3/2 via the maximum potential at a point.
    inside=quad(lambda z:z**4,0.,1.)[0]
    outside=quad(lambda z:z**-2,1.,inf)[0]
    assert isclose(inside+outside,6/5)
    sphere=24/5
    cap=6
    reference={'local_flux':1/speed_moment(1),'local_field':speed_moment(-1),
               'MB_component':sqrt(2/pi)/SIGMA,'MB_rms_speed':sqrt(6/pi)/SIGMA}
    masses={'planck':MP,'caption':15.}
    mass_rows=json.loads((OUT/'model.json').read_text())['gr']['closures']
    masses.update({k:mass_rows[k]['mass_ug'] for k in ('cap','area','corner')})
    rows={}
    for tag,mu in masses.items():
        M=mu*1.e-9
        K=(G*M*MASS)**2/GAM
        c,t=point_parameters(M)
        switch=(c**1.5/t)**.5
        saturation=brentq(lambda v:point_bound(v,c,t)-1.,1.,2.e6)
        vmax=max(1.,saturation,switch)
        assert point_bound(2*vmax,c,t)<1
        trials={}
        for key,pdf,kinks in velocities():
            Z=integrate_speed(pdf,kinks,lambda v:1.)
            inverse=integrate_speed(pdf,kinks,lambda v:1/v)/Z
            assert isclose(inverse,reference[key],rel_tol=1e-11)
            p=integrate_speed(pdf,kinks,lambda v:min(1.,point_bound(v,c,t)),
                      [saturation/VREF,switch/VREF])/Z
            f=pi*N*K*inverse/(AREA*R*CUT**2)
            trials[key]=dict(inverse_speed=inverse,solid_sphere=sphere*f,
                 density_limited=cap*f,point_at_80dB=p)
        rows[tag]=dict(mass_ug=mu,trial_bounds=trials,max_relative_integral_error=quadrature_check(c,t),
                       crossover_speed=switch,saturation_speed=saturation)
    for key,entry in rows['planck']['trial_bounds'].items():
        print(key,entry)
        assert max(entry['solid_sphere'],entry['density_limited'],entry['point_at_80dB'])<.90
    # At fixed pitch the mass in both force and damping must change together.
    mmax=DENSITY*4*pi*(L/(2*(NS-1)))**3/3
    data=dict(number=N,minimum_projected_area_m2=AREA,noise_variance_per_s=GAM,
        readout_axes=3,sensor_radius_m=R,uniform_mass_limit_kg=mmax,
        max_multiplier_sphere_bound=(mmax/MASS)**(2/3),point_dB=80.,response=rows)
    (OUT/'sensor_bounds.json').write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')

if __name__=='__main__':main()
