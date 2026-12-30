"""M162–176, M235. Local frame covariance on the archived SU(3) cells.

Read the chains named in realtime_transduction.py, not the separate measure
subdirectory used in lorentzian_form.py. Pair the same chain numbers and keep
all nine cells and 175 orbits separate. Rebuild the two-form map by minors of
an exponential in four dimensions. Test the algebra on the full measured
matrices, and separately test whether running the changed action produced
the corresponding congruence. No sampler is started.
"""
import json
from math import sqrt
import numpy as np
from scipy.linalg import expm
from selection import CHAINS,HERE,H,J,mag,transpose,pairs
from frame_test import exact_scaled,summary

SETTLE=CHAINS.parent
PERTURB=SETTLE.parents[1]/'transduction'
S=np.diag([-1,1,-1,-1,1,-1])
N=24

def chains(dir):
    files=sorted(dir.glob('chain_*.npz'))
    assert [p.name for p in files]==[f'chain_{i:02d}.npz' for i in range(N)]
    data=[]
    for f in files:
        with np.load(f,allow_pickle=False) as record:
            data.append(record['mean_cores'])
            if dir!=CHAINS:
                row=json.loads(f.with_suffix('.json').read_text())
                assert tuple(row[k] for k in ('slabs','draws','burn','thin'))==(9,512,256,4)
                assert float(record['acceptance'])==row['acceptance']
    a=np.array(data)
    assert a.shape==(N,9,175,6,6) and np.isfinite(a).all() and np.array_equal(a,transpose(a))
    return a

def frame(probe,eps):
    B=np.zeros((4,4))
    if probe=='b02':B[0,2]=B[2,0]=1.
    else:
        assert probe=='b11m33'
        B[1,1]=1.
        B[3,3]=-1.
    def wedge(M):
        return np.array([[M[i,k]*M[j,l]-M[i,l]*M[j,k] for k,l in pairs] for i,j in pairs])
    A=np.array([wedge(expm(-z*B/2)) for z in eps])
    assert np.max(abs(transpose(A)@J@A-J))<1e-14 and np.array_equal(S@A@S,A)
    return A[:,None]

def projection(a,fixed):
    z=a.copy()
    z[:,:,fixed]=(a[:,:,fixed]+S@a[:,:,fixed]@S)/2
    return z

def exact_means(X,fixed):
    scale,K=exact_scaled(X)
    total=K.sum(axis=0)
    projected=2*total
    projected[:,fixed]=total[:,fixed]+S@total[:,fixed]@S
    stats=summary(projected)
    return dict(binary_scale=scale,divisor=2*N*(2**scale),projected_mean=stats)

def estimate(base,changed,target):
    # alpha is fitted to all mean entries together. Delete one chain PAIR
    # at once in all cells to estimate repeatability, including uncertainty
    # in the predicted shift from the empirical baseline.
    def dot(x,y):return float((x*y).sum())
    def norm(x):return sqrt(dot(x,x))
    D=target-base
    Y=changed-base
    q=D.mean(0)
    r=Y.mean(0)
    c=base.mean(0)
    data=dict(relative_observed=norm(r)/norm(c),relative_predicted=norm(q)/norm(c),
              relative_mismatch=norm(r-q)/norm(c))
    if norm(q)<1e-14:
        assert norm(q)==0.
        return data
    def coefficient(y,d):return dot(y,d)/dot(d,d)
    alpha=coefficient(r,q)
    loo=np.array([coefficient(N*r-Y[i],N*q-D[i]) for i in range(N)])
    return dict(**data,alpha=alpha,alpha_paired_jackknife_se=float(loo.std()*sqrt(N-1)),
             alpha_leave_one_min=float(loo.min()),alpha_leave_one_max=float(loo.max()),
             relative_mismatch_to_change=norm(r-q)/norm(q))

def main():
    metric=np.load(SETTLE/'metrics.npy',allow_pickle=False)
    defect=mag(S@metric@S-metric)
    fixed=defect<1e-12
    assert np.array_equal(np.flatnonzero(fixed),np.arange(150,175,4))
    assert defect[~fixed].min()>.004 and defect[fixed].max()<3e-15
    raw=chains(SETTLE)
    base=projection(raw,fixed)
    mean=base.mean(0)
    h0=H(mean)
    def relative(X,Y):return float(np.linalg.norm((X-Y).ravel())/np.linalg.norm(Y.ravel()))
    data=dict(chain_pairs=N,draws=512,burn=256,thin=4,
        fixed_indices=np.flatnonzero(fixed).tolist(),orbit_count=175,
        relative_preupdate_gap=relative(h0[4],metric),
        central_balance_residual=relative(metric@mean[4]@metric,J@mean[4]@J),
        cubic_baseline=exact_means(raw,fixed),
        cubic_measure=exact_means(chains(CHAINS),fixed),versions={})
    for name in ['b02','b11m33']:
        for mode in ['stasis','ramp']:
            key=f'{name}_{mode}'
            eps=.1*(np.ones(9) if mode=='stasis' else np.arange(-4,5)/4)
            A=frame(name,eps)
            Ai=np.linalg.inv(A)
            C=chains(PERTURB/key)
            corrected=projection(C,fixed)
            transported=transpose(Ai)@base@Ai
            target=transported.mean(0)
            predictedH=A@h0@transpose(A)
            selectedH=H(corrected.mean(0))
            error=mag(H(target)-predictedH)/mag(predictedH)
            assert float(error.max())<2e-14
            all_cells=estimate(base,corrected,transported)
            cells=[estimate(base[:,k],corrected[:,k],transported[:,k]) for k in range(9)]
            independent=np.vdot((target-mean).ravel(),(corrected.mean(0)-mean).ravel())
            assert abs(independent/np.linalg.norm(target-mean)**2-all_cells['alpha'])<1e-12
            c=exact_means(C,fixed)
            data['versions'][key]=dict(input_eps=eps.tolist(),joint=all_cells,cells=cells,
                algebraic_selector_error_max=float(error.max()),
                relative_measured_metric_error=relative(selectedH,predictedH),
                cubic_updated=c)
            print(key,*(round(all_cells[t],7) for t in ('alpha','alpha_paired_jackknife_se',
                   'relative_mismatch','relative_mismatch_to_change')),float(error.max()),
                   c['projected_mean']['centered_cubic_positive'])
    print('fixed',data['fixed_indices'],'baseline',data['cubic_baseline']['projected_mean'],
           'measure',data['cubic_measure']['projected_mean'])
    (HERE/'transport.json').write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
if __name__=='__main__':
    main()
