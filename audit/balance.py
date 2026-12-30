"""M169. Separate the matrix derivative, local stress, discrete force identity
and fixed-point errors of YM155. No imports of simulation or device drivers.
"""
from math import pi
import numpy as np
import json
from scipy.linalg import eigh_tridiagonal
from selection import H,J
from model import ROOT,OUT

def derivative():
    a=np.random.default_rng(20261220).standard_normal((200,6,6))
    c=.5*np.eye(6)+a@a.transpose(0,2,1)
    h=H(c)
    check=(np.eye(6)+J@h)@c@(np.eye(6)-h@J)
    def phi(x):
        # Trace norm from triangular factors.
        l=np.linalg.cholesky(x)
        return np.abs(np.linalg.eigvalsh(l.transpose(0,2,1)@J@l)).sum(axis=-1)
    r={}
    for delta in (.001,.0001,.00001):
        grad=np.zeros_like(h)
        for i in range(6):
            for j in range(i,6):
                v=np.zeros((6,6))
                v[i,j]+=delta/2;v[j,i]+=delta/2
                grad[:,i,j]=grad[:,j,i]=(8*(phi(c+v)-phi(c-v))+phi(c-2*v)-phi(c+2*v))/(12*delta)
        r[str(delta)]=float(np.abs(grad-h).max())
    return dict(trials=len(c),stress=float(np.abs(check).max()),gradient=r)

def calc(mid):
    n=len(mid)
    dz=.22/n
    a=pi*(.06+.08*np.arange(n+1)/n)**2
    am=pi*(.06+.08*(np.arange(n)+.5)/n)**2
    node=np.r_[mid[0], (mid[:-1]+mid[1:])/2,mid[-1]]
    B=am*mid
    F=a/node
    mass=F[1:-1]*dz
    D=(B[:-1]+B[1:])/(dz*mass)
    off=-B[1:-1]/(dz*np.sqrt(mass[1:]*mass[:-1]))
    # Second Dirichlet mode, mass-normalized. No shifted inverse iteration.
    val,U=eigh_tridiagonal(D,off,select='i',select_range=(1,1),lapack_driver='stemr')
    psi=np.r_[0,U[:,0]/np.sqrt(mass),0]
    def pressure(p):
        d=np.diff(p)/dz
        # Test the algebra by contracting the local residual as well.
        rhs=val[0]*mass*p[1:-1]
        residual=-np.diff(B*d)-rhs
        plate=.5*(B[-1]*d[-1]**2-B[0]*d[0]**2)
        medium=.5*(np.sum(np.diff(B)*d[:-1]*d[1:])+val[0]*np.sum(F[1:-1]*p[1:-1]*(p[2:]-p[:-2])))
        test=np.dot(residual,(d[:-1]+d[1:])/2)
        return dict(end=float(plate),medium=float(medium),net=float(plate+medium),
                 relative=float(abs(plate+medium)/max(1.,abs(plate))),
                 identity_error=float(abs(plate+medium+test)/max(1.,abs(plate),abs(medium))),
                 weak_residual=float(np.linalg.norm(residual)/np.linalg.norm(rhs)))
    obs=pressure(psi)
    obs['k2']=float(val[0])
    # YM155 lines 182-184 and 208-215, evaluated analytically for diagonal blocks.
    b=.347062+1.85*(mid*np.diff(psi)/dz)**2/val[0]
    e=.347062+1.85*(psi/node)**2
    target=np.sqrt((e[1:]+e[:-1])/(2*b))
    obs.update(clock_error=float(np.max(np.abs(target-mid))),
               clock_relative=float(np.max(np.abs(target-mid)/mid)),
               l2_relative=float(np.linalg.norm(target-mid)/np.linalg.norm(mid)))
    # A failed solution should violate the projected balance except for special residuals.
    bad=psi.copy()
    bad[n//3]+=.1*np.max(np.abs(psi))
    return obs,target,pressure(bad)

def loop(n,rounds):
    z=np.ones(n)
    record=[]
    prior=None
    for k in range(rounds+1):
        d,next_n,_=calc(z)
        z2=(z+next_n)/2
        if k<=12 or k in [24,48,96,192,384,768,1536,3072]:
            d.update(round=k,narrow_after=float(z2[0]),wide_after=float(z2[-1]),peak_after=float(z2.max()),
                     two_step_separation=None if prior is None else float(np.max(abs(prior-z2))))
            record.append(d)
        prior,z=z,z2
    return record

def refined(n):
    z=np.ones(n)
    for i in range(97):
        obs,target,_=calc(z)
        if i==12:early=obs['clock_relative']
        if i==96:
            return dict(N=n,clock_error_relative_at_12=early,
                    clock_error_relative_at_96=obs['clock_relative'],k2=obs['k2'],
                    min_clock=float(z.min()),max_clock=float(z.max()),
                    plate=obs['end'],relative_cancellation=obs['relative'])
        z=(z+target)/2

def main():
    src=json.loads(next((ROOT/'ym_closure_20261213').glob('ym155_*_results.json')).read_text())['results']
    archived=src['2_closed_conical_emdrive_nonlinear_hc_zero_thrust']['nonlinear_HC_loop_snapshots']
    m=loop(250,384)
    pairs=[('narrow_after','clock_N_narrow_throat'),('wide_after','clock_N_wide_base'),
           ('peak_after','clock_N_interior_peak'),('end','naive_EMDrive_endplates_only_F_wide_minus_F_narrow')]
    err={k:max(abs(m[a['round']][k]-a[t]) for a in archived) for k,t in pairs}
    # Control clock fixed independently of the wave. The cancellation survives.
    t=np.arange(250)+.5
    profile=.65+.8*t/250+.38*np.sin(6*pi*t/250)
    c,_,bad=calc(profile)
    data=dict(envelope=derivative(),reported=src['1_envelope_noether_potential_theorem'],
            snapshots=archived,independent=m,archive_agreement=err,
            prescribed_clock=c,perturbed_eigenfunction=bad,
            mesh=[refined(n) for n in (125,250,500,1000,2000,4000,8000)])
    print(err,data['envelope'])
    for p in m:
        if p['round'] in [0,6,12,24,48,96,192,384]:
            print(p['round'],*[round(p[k],10) for k in ('clock_error','clock_relative','l2_relative','peak_after','k2')],
                 p['relative'],p['two_step_separation'])
    print('control',c,'perturb',bad['relative'],bad['identity_error'])
    (OUT/'balance.json').write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
if __name__=='__main__':main()
