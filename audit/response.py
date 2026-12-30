"""Direct phase-resolved Schur diagnostics for the projections in YM192.
Read the matrices saved by vertex.py. No runner imports or device access.
Here S denotes the trace-free spin-zero test matrix, not a scalar matter species.
"""
from pathlib import Path
import json
import numpy as np
from scipy.linalg import null_space
HERE=Path(__file__).resolve().parent

def analyse(f):
    x=json.loads((HERE/f).read_text())
    n=np.array([1.,-2.,3.,-1.5]);n/=np.linalg.norm(n)
    transverse=null_space(n.reshape(1,4))
    volume=x['graph']['vertices']
    data=[]
    for r in sorted(x['schur_check']['rung16_SM_content']['rows'],key=lambda row:row['k']):
        k=r['k']
        hh0=np.array(r['hh0'])
        p=np.zeros(4);q=p.copy();t=p.copy()
        spectra={}
        for name,v in r['phases'].items():
            hh,hu,uu=(np.array(v[a]) for a in ('hh','hu','uu'))
            assert np.linalg.norm(uu-uu.T)<1.e-9
            s=np.linalg.eigvalsh(uu)
            spectra[name]=s.tolist()
            p+=hh
            q+=hh-np.diag(hu@np.linalg.solve(uu,hu.T))
            z=hu@transverse
            t+=hh-np.diag(z@np.linalg.solve(transverse.T@uu@transverse,z.T))
        norm=2*volume*k*k
        pin=(p-hh0)/norm
        cv=q[1]/norm
        tt=np.mean(q[2:]-hh0[2:])/norm
        # Use the author's c_long replacement (a local inference), then compare
        # it to the exact Schur operation on the measured scalar-mode block.
        si=pin[0]-1.5*(pin[1]-cv)
        assert abs(si-r['inferred_scalar'])<1.e-10
        assert abs(q[0]-r['scalar_relaxed'])<1.e-8
        data.append(dict(k=k,eigs=spectra,pinned_S=pin[0],pinned_V=pin[1],V=cv,TT=tt,inferred_S=si,
              V_over_TT=cv/tt, inferred_S_over_TT=si/tt,S_transverse=(t[0]-hh0[0])/norm,
              S_direct_with_pinned_subtraction=(q[0]-hh0[0])/norm,direct_S_unscaled=q[0],
              mixed_homogeneous_S=hh0[0],S_pinned_unscaled=p[0]))
    def using(lo,hi):
        a,b=[next(r for r in data if r['k']==k) for k in (lo,hi)]
        x,y=lo**2,hi**2
        c=lambda label:(y*a[label]-x*b[label])/(y-x)
        dS=(b['direct_S_unscaled']-a['direct_S_unscaled'])/((y-x)*2*volume)
        return dict(ks=[lo,hi],TTr=c('TT'),V_over_TT=c('V')/c('TT'),
               V_suppression=abs(c('pinned_V')/c('V')),local_inference_S_over_TT=c('inferred_S')/c('TT'),
               transverse_S_over_TT=c('S_transverse')/c('TT'),direct_S_slope_over_TT=dS/c('TT'))
    return dict(observations=data,
                extrapolations=[using(*p) for p in [(.08,.16),(.16,.32),(.24,.48)]])
if __name__=='__main__':
    out={tag:analyse('vertex_'+tag+'.json') for tag in ('extended','half')}
    for tag,r in out.items():
        for row in r['extrapolations']:print(tag,row['ks'],*[round(v,7) for v in list(row.values())[1:]])
    (HERE/'response.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')
