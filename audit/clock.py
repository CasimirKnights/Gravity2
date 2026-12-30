"""Independent reduction and replay of the YM209 data, with no QPU/runtime imports.
Re-run with python3 -B gravity_2/audit/clock.py. Requires NumPy. Writes clock.json here.
"""
from pathlib import Path
import json
import math
import numpy as np

OUT = Path(__file__).resolve().parent
C = OUT.parents[1]/'ym_closure_20261213'
TAGS = ['rate_narrowed_m2p6db','empty_vacuum_0db','val_narrowed_2p6db',
        'toffoli_4shell_5p0db','supercrit_5shell_6p5db','supercrit_deep_7p8db']
SEED = 209203


def step(n, s):
    """Exact symmetry reduction of K=I/N and L=N times the octahedral Laplacian."""
    e, b = n/6., 0.
    for lam, mult in ((4.,3.),(6.,2.)):
        q = lam*n*n/2.
        d = q + s*np.sqrt(q*(q+2.))
        e = e + mult*n/(3.*(d+2.))
        b = b + mult*lam*n*(1./d+1./(d+2.))/24.
    return np.sqrt(e/b), e, b


def matrix_step(n, s):
    """Second implementation retaining the two full six-component time slices and gauge projection."""
    l = 4*np.eye(6)-(np.arange(6)[:,None]//2 != np.arange(6)[None,:]//2)
    w,v = np.linalg.eigh(l)
    q = np.maximum(w,0)*n*n/2
    q[0] = 0.
    a = (v*(s*np.sqrt(q*(q+2.))))@v.T/n
    k = np.eye(6)/n
    f = a+k+0.5*n*l
    h = np.block([[f,-k],[-k,f]])
    # The uniform common vector is the single null mode.
    inv = np.linalg.pinv(h, hermitian=True, rcond=1e-13)
    e = np.trace((inv[:6,:6]+inv[6:,6:]-inv[6:,:6]-inv[:6,6:]))/6.
    b = np.trace((inv[:6,:6]+inv[6:,6:])@l)/24.
    return np.sqrt(e/b), e, b


def record():
    counts = json.loads(next(C.glob('ym209_raw_counts_*.json')).read_text())['counts']
    return {label:np.array([d.get(format(i,'06b'),0) for i in range(64)]) for label,d in counts.items() if label.startswith('partC_')}


def calibration(c):
    inv=[]
    for j in range(6):
        bit = (np.arange(64)>>j)&1
        p=[c['partC_ro_all'+str(u)]@bit/c['partC_ro_all'+str(u)].sum() for u in (0,1)]
        inv.append(np.linalg.inv([1.-np.array(p),p]))
    return [np.kron(np.kron(inv[j+2],inv[j+1]),inv[j]) for j in (0,3)]


def rebin(counts, seed, chunks=64):
    # Sample without replacement from each histogram. Preserve YM209's call order.
    rng = np.random.default_rng(seed)
    inv = calibration(counts)
    a = np.diag(np.sqrt(np.arange(1,16)),1)
    x = (a+a.T)/np.sqrt(2.)
    eig = np.linalg.eigvalsh((x@x)[::2,::2])  # p² has the same eigenvalues
    def moment(name):
        deck=np.repeat(np.arange(64), counts[name])
        rng.shuffle(deck)
        m=(deck.reshape(chunks,-1)+64*np.arange(chunks)[:,None]).ravel()
        h=np.bincount(m,minlength=64*chunks).reshape(chunks,8,8)/(len(deck)//chunks)
        def fit(a, transform):
            z=np.clip(a@transform.T,0,1)
            return (z@eig)/z.sum(axis=1)
        return (3.*fit(h.sum(axis=1),inv[0])+2.*fit(h.sum(axis=2),inv[1]))/5.
    def measure(tag):
        x=moment('partC_'+tag+'_x')
        p=moment('partC_'+tag+'_p')
        return .25*np.log(p/x)
    ref=measure(TAGS[1])
    return np.array([measure(tag)-ref for tag in TAGS])


def trajectories(rs):
    n=np.ones(rs.shape[:-1])
    seq=[]; es=[]; bs=[]
    for r in np.moveaxis(rs,-1,0):
        n,e,b=step(n,np.exp(2.*r))
        seq.append(n); es.append(e); bs.append(b)
    ns=np.stack(seq,axis=-1)
    hit=np.where(np.any(ns>16.,axis=-1),np.argmax(ns>16.,axis=-1)+1,0)
    return ns,hit,np.stack(es,axis=-1),np.stack(bs,axis=-1)


def constant_input_checks(archive):
    """Illustrate the analytic classification in THRESHOLD.md with independent calculations."""
    def root_condition(n,s):
        terms=[]
        for lam in [4.,4.,4.,6.,6.]:
            t=math.sqrt(lam*n*n/(lam*n*n+4.))
            terms.append((3*t**3+4*s*t**2-t-2*s)/(2*(s+t)*(1+s*t)))
        return sum(terms)-1.
    def fixed_point(s):
        if s>=4.:
            return None
        lo,hi=0.,1.
        while root_condition(hi,s)<0:
            hi*=2.
        for _ in range(80):
            mid=.5*(lo+hi)
            if root_condition(mid,s)>0:
                hi=mid
            else:
                lo=mid
        n=(lo+hi)/2.
        assert math.isclose(n,step(n,s)[0],rel_tol=1.e-12)
        return n
    out=[]
    for s in (1.,archive['s_crit_exp_2r'],10**.6,3.99,3.9999,4.,4.01,5.):
        n=1.
        first=0; path={}
        for j in range(1,2501):
            n,_,_=step(n,s)
            if n>16. and not first: first=j
            if j in (64,256,2500): path[j]=n
            if n>1.e12: break
        out.append(dict(s=s,dB=10*math.log10(s),fixed_point=fixed_point(s),
                        iterates=path,first_over_16_within_2500=first or None,
                        diagonal_det_limit_at_large_N=(5./(36*(1+s)))**3))
    for s in (.07,.5,1.,3.45,4.,6.):
        for n in (.01,.3,1.,4.,300.):
            _,e,b=step(n,s)
            assert math.isclose(6*(n*n*b-e)/n, root_condition(n,s),abs_tol=1e-12)
        _,e,b=step(1.e6,s)
        assert math.isclose((e*b)**3,(5./(36*(1+s)))**3,rel_tol=1e-9)
    assert math.isclose(step(1000.,4.)[0]**2-1000.**2,1.3,rel_tol=1e-5)
    return out


def main():
    discrepancy=max(float(np.max(np.abs(np.array(step(n,s))/np.array(matrix_step(n,s))-1.)))
                    for n in (.3,.7,1.,1.2,2.,5.,16.,30.) for s in (.5,1.,2.7,3.9,4.,5.2))
    assert discrepancy<1.e-9
    counts=record()
    live=json.loads(next(C.glob('ym209*ibm_live*results.json')).read_text())['partC_6q_8level_6db_horizon_cliff']
    rs=rebin(counts,SEED)
    ns,hit,ee,bb=trajectories(rs)
    archived=np.array([v['trajectory_N_rounds'] for v in live['round_by_round_loops']],dtype=float)
    maxerr=float(np.max(np.abs(archived-ns)))
    assert maxerr < 0.0001
    # A deterministic alternative uses each population once without manufacturing a time order.
    pooled=rebin(counts, SEED, 1)
    pooled_n=trajectories(np.repeat(pooled,64,axis=-1))[0]
    # Conditional shuffle sensitivity, not a confidence interval for new hardware.
    sims=np.stack([rebin(counts,i) for i in range(1000)])
    traj, hits, _, _=trajectories(sims)
    def quantile(v):
        return np.quantile(v,[.025,.5,.975]).tolist()
    tests=[]
    for k,tag in enumerate(TAGS):
        assert live['round_by_round_loops'][k]['tag']==tag
        tests.append(dict(tag=tag,db=float(20*rs[k].mean()/math.log(10)),N64=float(ns[k,-1]),
                     first_over_16=int(hit[k]),min_cee=float(ee[k].min()),min_cbb=float(bb[k].min()),
                     min_det_if_diagonal=float(((ee[k]*bb[k])**3).min()),
                     pooled_db=float(20*pooled[k,0]/math.log(10)),pooled_N64=float(pooled_n[k,-1]),
                     shuffle_N64=quantile(traj[:,k,-1]),shuffle_crossing_index=quantile(hits[:,k]),
                     shuffle_count_over_16=int((hits[:,k]>0).sum()),N_path=ns[k].tolist()))
    result=dict(archived_seed=SEED,replicate_seeds='0 through 999',quantiles=[.025,.50,.975],
                threshold_dB=10*math.log10(4),archive_solver=live['exact_t203_horizon_threshold'],
                max_relative_matrix_difference=discrepancy,max_abs_archive_difference=maxerr,settings=tests)
    result['constant_input_checks']=constant_input_checks(result['archive_solver'])
    (OUT/'clock.json').write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
    print('Maximum absolute difference from rounded archive',maxerr,'matrix rel.',discrepancy)
    for row in tests:
        print(row['tag'],row['N64'],row['first_over_16'],row['shuffle_N64'],row['shuffle_crossing_index'],
              'pooled',row['pooled_db'],row['pooled_N64'])


if __name__=='__main__':
    main()
