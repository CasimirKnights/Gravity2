"""Paired shot bootstrap for YM153. Condition on the logical graph, angles and design.
Resample complete bit strings within each histogram. Keep all edge correlations and use
each calibration replica for both target circuits. No hardware runner imports.
"""
from pathlib import Path
import json
import numpy as np
from hardware import raw,bits
from mitigation import paths,cone
HERE=Path(__file__).resolve().parent
NBOOT=5000
SEED=25153

def bootstrap(hist,features,rng):
    shots=bits(hist)
    assert shots==4096
    obs=np.asarray(features,dtype=np.float64)
    out=np.empty((NBOOT+1,obs.shape[1]))
    freq=np.array(list(hist.values()),dtype=int)
    out[0]=freq@obs/shots
    # Draw indexes of original shots then count by histogram entry.
    block=np.repeat(np.arange(len(freq)),freq)
    for j in range(1,len(out),128):
        m=min(128,len(out)-j)
        ids=block[rng.integers(shots,size=(m,shots))]
        ids+=np.arange(m)[:,None]*len(hist)
        w=np.bincount(ids.ravel(),minlength=m*len(hist)).reshape(m,-1)
        out[j:j+m]=(w@obs)/shots
    return out

def records(hist,edges,color):
    rng=np.random.default_rng(SEED)
    twins={tag:np.empty((1+NBOOT,len(edges))) for tag in 'ABCD'}
    results={}
    ed=np.array(edges,dtype=int)
    labels=np.array([color[e] for e in edges])
    for key,h in sorted(hist.items()):
        if 'idle' in key: continue
        z=1-2*np.array([list(s.replace(' ','')[::-1]) for s in h],dtype=float)
        if key.startswith('r1_ro_'):
            results[key]=bootstrap(h,z,rng)
        else:
            subset=labels==int(key[-1]) if 'twin' in key else slice(None)
            ei,ej=ed[subset].T
            vals=bootstrap(h,z[:,ei]*z[:,ej],rng)
            if 'twin' in key:twins[key[-2]][:,subset]=vals
            else:results[key]=vals
    return results,twins

def study(meta):
    graph=meta['inferred_graph']['edges_with_color']
    edges=[(u,v) for u,v,c in graph]
    color={(u,v):c for u,v,c in graph}
    inv={e:i for i,e in enumerate(edges)}
    side=[0]
    for j in range(1,104):
        side.append(1-side[next(i for i,t in edges if t==j)])
    y,tw=records(raw('ym153_raw_counts_rank1*json'),edges,color)
    read=np.clip((y['r1_ro_zero']-y['r1_ro_one'])*.5,.25,.9995)
    i,j=np.array(edges).T
    scale=read[:,i]*read[:,j]
    a,b,c,d=[np.maximum(.04,tw[t]*(-1 if t=='D' else 1)) for t in 'ABCD']
    short=np.clip(c/scale,.05,.999)
    long=np.clip(np.cbrt(a*b*d)/scale,.03,.999)
    loss=np.maximum(.0001,-.5*np.log(short*long))
    avg=np.zeros((len(edges),len(edges)))
    for m,e in enumerate(edges):
        ka,kb,kc=(np.argmax(abs(paths(e,edges,color,twin=t,side=side))) for t in 'ABC')
        total=(ka+kb+2*max(kc,1))/4
        other=[inv[r] for r in cone(e,edges) if r!=e]
        avg[m,other]=.35*total/len(other)
        avg[m,m]=.65*total
    alpha=np.clip(np.linalg.solve(avg.T@avg+.15*np.eye(len(edges)),avg.T@loss.T).T,.0001,.35)
    slope=-(alpha@avg.T)/avg.sum(axis=1)
    arr=[]
    for tag,angles in zip('AB',meta['result']['angles']):
        one=y['r1_target_'+tag+'_1x']
        three=y['r1_target_'+tag+'_zne3x']
        for m,e in enumerate(edges):
            z=paths(e,edges,color,angles=angles)
            pos=np.where(z>1.e-12,z,0.)
            neg=np.where(z< -1.e-12,-z,0.)
            p=pos.sum();q=neg.sum()
            v=(p-q)/(p+q)
            if min(p,q)<=.04 or abs(p-q)<.035:continue
            atten=scale[:,m,None]*np.exp(slope[:,m,None]*np.arange(len(z)))
            plus=atten@(pos/p);minus=atten@(neg/q)
            eta=.5*np.log(plus/minus)
            keep=(abs(v)>=.25)|(v*eta<=0)
            boost=(one[:,m]/np.maximum(.05,np.sqrt(plus*minus))-(p+q)*np.sinh(eta))/np.cosh(eta)
            zne=one[:,m]*1.5-three[:,m]/2
            err=lambda est: 100*abs(est-(p-q))/abs(p-q)
            arr.append((tag,e,abs(v),keep,err(boost),err(zne),err(one[:,m])))
    tags,edges2,v,keep,boost,zne,unscaled=zip(*arr)
    tags=np.array(tags)
    v=np.array(v)
    keep,boost,zne,unscaled=[np.stack(w,axis=1) for w in (keep,boost,zne,unscaled)]
    def summ(x):
        return dict(point=float(x[0]),bootstrap_q025_q50_q975=np.quantile(x[1:],[.025,.5,.975]).tolist())
    def compare(sub,branch=True):
        ok=sub[None,:]&(keep if branch else np.ones_like(keep))
        def metric(x):return np.nanmedian(np.where(ok,x,np.nan),axis=1)
        b=metric(boost);z=metric(zne)
        return dict(count=summ(ok.sum(axis=1)),boost=summ(b),ZNE=summ(z),raw=summ(metric(unscaled)),
                    point_wins=int(((boost[0]<zne[0])&ok[0]).sum()),
                    boost_minus_ZNE_pp=summ(b-z),median_paired_difference_pp=summ(metric(boost-zne)),
                    pct_reps_with_lower_boost_median=float(100*(b[1:]<z[1:]).mean()),
                    target_counts={t:int(((tags==t)&ok[0]).sum()) for t in 'AB'})
    mid=(v>=.25)&(v<.45)
    out=dict(seed=SEED,resamples=NBOOT,retained_mask_changes=int(np.sum(np.any(keep[1:]!=keep[:1],axis=1))),
        by_stratum={k:compare(sel) for k,sel in [('limb',v<.25),('mid',mid),('far',v>=.45),('combined',v>=0)]},
        combined_before_branch_selection=compare(v>=0,False),
        by_target={t:compare(tags==t) for t in 'AB' if np.any(keep[0]&(tags==t))})
    for k,r in out['by_stratum'].items():
        for name in ('boost','ZNE','raw'):
            assert abs(r[name]['point']-meta['result'][k]['median_percent'][name])<1e-10
    return out

if __name__=='__main__':
    out=study(json.loads((HERE/'mitigation.json').read_text()))
    for k,r in out['by_stratum'].items():
        print(k,r['target_counts'],r['boost_minus_ZNE_pp'],r['pct_reps_with_lower_boost_median'])
    print('mask changes',out['retained_mask_changes'])
    (HERE/'resample.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')
