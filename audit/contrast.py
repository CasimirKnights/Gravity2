"""Sensitivity checks for YM153 and YM159. All models here are audit diagnostics.
Load histograms only. NumPy and SciPy required. Run hardware.py first.
"""
from itertools import combinations
import json
import numpy as np
from scipy.optimize import least_squares
from scipy.special import softmax, expit
from hardware import OUT,raw,unroll,bits,single_exc,data,C


def h_selection(c):
    """Solve H C H = J C J via a Cholesky factor, distinct from the spectral code in YM158."""
    j=np.fliplr(np.eye(len(c)))
    a=np.linalg.cholesky(c)
    w,v=np.linalg.eigh(a.T@j@c@j@a)
    b=np.linalg.solve(a.T,v)
    h=(b*np.sqrt(w))@b.T
    assert np.max(abs(h@c@h-j@c@j))<1.e-11
    return h


def moments(hist):
    w=np.array(list(hist.values()))
    nbit=len(next(iter(hist)))
    b=np.array([[int(v) for v in s[::-1]] for s in hist])
    assert b.shape==(len(w),nbit)
    return w/w.sum(),b


def population(hist):
    p,b=moments(hist)
    return p@b


def effects():
    rawcounts=unroll(raw('ym153_raw_counts_rank3_hardened*json'))
    base=population(rawcounts['r3_hc_cal_zero'])
    top=population(rawcounts['r3_hc_cal_one'])
    h={}; controls={}; magic={}
    for tag,hist in rawcounts.items():
        if tag.startswith('r3_hc_') and '_cal_' not in tag:
            p=np.clip((population(hist)-base)/np.maximum(.2,top-base),.05,.95)
            h[tag[6:]]=np.diag(h_selection(np.diag(2*p)))
        if tag.startswith('r3_int_'):
            echo=rawcounts[tag.replace('_int_','_echo_')]
            zeros='0'*len(next(iter(hist)))
            p=hist[zeros]/bits(hist)
            q=echo[zeros]/bits(echo)
            floor=2**-len(zeros)
            ratio=(p-floor)/max(.012,q-floor)
            controls[tag[7:]]=dict(P=p,P_echo=q,ratio=ratio,published_clip=min(1.08,max(0,ratio)))
        if 'octonion_n3' in tag or 'sedenion_n4' in tag:
            n=bits(hist); k=len(next(iter(hist)))//2
            xi=2**k*sum(v*(v-1) for v in hist.values())/(n*(n-1))
            magic[tag]={'collision_scaled':xi,'M2_raw':-np.log2(xi)}
    xi=magic['r3_sedenion_n4_magic_8q']['collision_scaled']
    cal=magic['r3_sedenion_n4_clifford_cal_8q']['collision_scaled']
    magic['corrected']=-np.log2(xi/cal**(59/57))
    diffs={k+' vs '+m:max(abs(h[k]-h[m])) for k,m in combinations(h,2) if 'vacuum' not in (k+m)}
    return dict(diagonals={k:v.tolist() for k,v in h.items()},pairwise_max_diff=diffs,
                vacuum_max_dev=max(abs(h['vacuum_flat']-1)),locks=controls,magic=magic)


def topological():
    hists=unroll(raw('ym159_raw_counts*.json'))
    p0=population(hists['c3_ro_zero'])
    p1=population(hists['c3_ro_one'])
    j=np.fliplr(np.eye(6))
    def measure(label):
        w,b=moments(hists['c3_'+label])
        z=(1-2*b-(1-p1-p0))/np.maximum(.5,p1-p0)
        phi=z.reshape(-1,6,2).sum(axis=2)/np.sqrt(2)
        c=phi.T@(w[:,None]*phi)
        ev,v=np.linalg.eigh(c)
        c=(v*np.maximum(ev,.05))@v.T
        return c,h_selection(c)
    vac,plus,minus,force=[measure(label) for label in
         ('iso_vacuum','topo_theta_plus0p45','topo_theta_minus0p45','force_stress_0p45')]
    def compare(m,n):
        dc=m[0]-n[0]; dh=m[1]-n[1]
        return dict(delta_t=np.trace(dc@j)/6,C_norm=np.linalg.norm(dc),
                    H_max_diagonal=max(abs(np.diag(dh))),H_max_entry=np.max(abs(dh)),
                    H_frobenius=np.linalg.norm(dh),delta_H=dh.tolist())
    out=dict(swing=compare(plus,minus),stress=compare(force,vac),
             plus_vac=compare(plus,vac),minus_vac=compare(minus,vac))
    out['ratios']={k:out['stress'][k]/out['swing'][k]
                   for k in ('H_max_diagonal','H_max_entry','H_frobenius')}
    return out


def radiation():
    """Conditional multinomial lack of fit, twirl spread, and adjacent-mode temperatures.
    The extra component is a hypothesis about *the displayed differences*, not a QPU model.
    """
    summary=json.loads((OUT/'hardware.json').read_text())['radiation']
    en=np.array(summary['energy']); t0=summary['law']
    hist=raw('ym159_raw_counts*.json')
    eps=np.array(data(C,'ym159_live_ibm_fez_capstone4_results.json')['meta']['capstone2_meta']['eps_out'])
    arms=[]
    for key in ('sig_rs1p015','sealed_twin_rs1p015'):
        items=np.stack([single_exc(c) for tag,c in hist.items() if tag.startswith('c2_horizon_'+key+'__tw')])
        part=items[:,2:][:,eps>1.e-9]
        arms.append(np.c_[part,items.sum(axis=1)-part.sum(axis=1)])
    x,y=arms
    assert x.shape==y.shape==(8,5)
    def prop(z):
        return z.sum(axis=0)/z.sum()
    dif=prop(x)[:-1]-prop(y)[:-1]
    assert np.allclose(dif,summary['difference'])
    def model(v,t):
        bg=softmax(np.r_[v[:4],0.])
        amp=bg[-1]*expit(v[4])
        extra=softmax(-en/t)*amp
        return np.stack([bg+np.r_[extra,-amp],bg])
    def estimate(X,Y,fixed=None):
        both=np.stack([X.sum(axis=0),Y.sum(axis=0)])
        totals=both.sum(axis=1,keepdims=True)
        start=np.r_[np.log(prop(Y)[:-1]/prop(Y)[-1]),-1.4]
        if fixed is None:
            start=np.r_[start,np.log(.1)]
        def residual(v):
            fitted=model(v,fixed if fixed is not None else np.exp(v[-1]))*totals
            r=2*(both*np.log(both/fitted)-both+fitted)
            return (np.sign(fitted-both)*np.sqrt(np.maximum(0.,r))).ravel()
        opt=least_squares(residual,start,xtol=1.e-11,ftol=1.e-11,gtol=1.e-11)
        assert opt.success
        t=fixed if fixed is not None else np.exp(opt.x[-1])
        pred=model(opt.x,t)
        return dict(T=t,deviance=float(opt.fun@opt.fun),dof=8-len(start),
                    mode_difference=(pred[0,:4]-pred[1,:4]).tolist(),
                    signed_deviance_residuals=opt.fun.tolist())
    # Leave out one twirl from each arm in all 8 x 8 ways.
    grid=[estimate(np.delete(x,i,0),np.delete(y,j,0)) for i in range(8) for j in range(8)]
    z=np.diff(en)/(-np.diff(np.log(dif)))
    return dict(signal_counts=x.tolist(),twin_counts=y.tolist(),adjacent_T=z.tolist(),
                fit_free=estimate(x,y),fit_fixed=estimate(x,y,fixed=t0),
                drop_one_twirl_per_arm_ranges={k:[min(a[k] for a in grid),max(a[k] for a in grid)]
                                               for k in ('T','deviance')})


if __name__=='__main__':
    d=dict(rank3=effects(),topology=topological(),spectrum=radiation())
    (OUT/'contrast.json').write_text(json.dumps(d,indent=2,allow_nan=False)+'\n')
    print('Flux pairs',d['rank3']['pairwise_max_diff'])
    print('Clipped ratios',d['rank3']['locks'])
    print('Magic',d['rank3']['magic'])
    print('Stress to topology ratios',d['topology']['ratios'])
    for key in ('swing','stress'): print(key,{k:v for k,v in d['topology'][key].items() if k!='delta_H'})
    for k,v in d['spectrum'].items():
        if 'counts' not in k: print(k,v)
