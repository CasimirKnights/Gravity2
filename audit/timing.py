"""Rebuild the YM159 timing observable from 150 histograms and assess the shared baseline.
All outputs are in model coordinates, not backend execution times. NumPy only.
"""
import numpy as np
from hardware import OUT,C,data,bits,raw,unroll,json
from itertools import combinations

BASIS=['XXXX','YYYY','XYXY','YXYX','XXYY','YYXX']
D=np.diff(np.eye(4),axis=0)
L=D.T@D
THETA=np.pi*np.arange(8)/8
SIGNS=1.-2*((np.arange(16)[:,None]>>np.arange(4))&1)
# For each pair, select the first XY and YX setting available in the author's order.
OBS=np.zeros((6,16,3,4,4))
for i,j in combinations(range(4),2):
    for k,word,w in [(0,'XX',.5),(1,'YY',.5),(2,'XY',.25),(2,'YX',.25)]:
        t=next(m for m,s in enumerate(BASIS) if s[i]+s[j]==word)
        OBS[t,:,k,i,j]=OBS[t,:,k,j,i]=w*SIGNS[:,i]*SIGNS[:,j]


def clocks(probs):
    shape=probs.shape[:-2]
    cov=np.reshape(probs,(-1,96))@OBS.reshape(96,-1)
    xx,pp,xp=np.moveaxis(cov.reshape(-1,1,3,4,4),2,0)
    xx+=np.eye(4)/2;pp+=np.eye(4)/2
    c=np.cos(THETA)[None,:,None,None]
    s=np.sin(THETA)[None,:,None,None]
    q=c*c*xx+s*s*pp+2*c*s*xp
    p=c*c*pp+s*s*xx-2*c*s*xp
    m=c*s*(pp-xx)+(c*c-s*s)*xp
    a=np.linalg.inv(q)
    h=m@a
    block=np.zeros((*q.shape[:-2],8,8),dtype=complex)
    block[...,:4,:4]=a+L
    block[...,4:,4:]=p-h@m+np.eye(4)+L/4
    block[...,4:,:4]=-1j*h
    block[...,:4,4:]=-1j*h.swapaxes(-1,-2)
    inv=np.linalg.inv(block).real
    u=inv[...,:4,:4]; v=inv[...,4:,4:]
    tr=lambda f:np.trace(f,axis1=-2,axis2=-1)
    return np.sqrt(.75*tr(v)/tr(L@(u+.25*v))).reshape(*shape,8)


def amplitudes(cc):
    return abs(((cc[...,1:,:]/cc[...,:1,:]-1)@np.exp(-2j*THETA))/4)


def main():
    cert=data(C,'ym159_live_*json')
    m=cert['meta']['capstone4_meta']
    n=cert['meta']['shots_per_pub']; w0=m['w0']
    last=m['slots']-1; width=last*m['Ts']
    names=[k+'_s'+str(j) for k in ('first','noturn') for j in (0,last)]
    times=np.array([m['q3_times'][k] for k in names])
    centers=times.mean(-1)
    offs=times[0]-centers[0]
    assert np.allclose(times-centers[:,None],offs)
    h=unroll(raw('ym159_raw_counts*.json'))
    def fit(amps):
        rows=amps.reshape(*amps.shape[:-1],4,6)
        coef=rows@np.linalg.pinv(np.vander(offs,3)).T
        peak=centers-.5*coef[...,1]/coef[...,0]
        ratio=(peak[...,1::2]-peak[...,::2])/width
        return ratio,np.all((abs(peak-centers)<=max(offs))&(coef[...,0]<0),axis=-1)
    def freq(tag):
        p=np.zeros(16)
        assert bits(h[tag])==n
        for s,w in h[tag].items(): p[(int(s,2)>>w0)&15]+=w/n
        return p
    prefixes=['c4_vac']+['c4_q3_'+name+'_o'+str(i) for name in names for i in range(6)]
    probs=np.array([[freq(p+'_'+s) for s in BASIS] for p in prefixes])
    amp=amplitudes(clocks(probs))
    observed,valid=fit(amp)
    assert valid and np.allclose(observed,[.8411,1.0563],atol=.00005)
    exact=fit(np.concatenate([m['q3_exact_curves'][k] for k in names]))[0]
    rng=np.random.default_rng(20261226)
    # Resample all six common vacuum settings once per draw and share across the four curves.
    runs=[]; validity=[]; fixed=[]
    reference=clocks(probs[:1])
    for _ in range(500):
        freq_draws=np.stack([rng.multinomial(n,p,size=20) for p in probs.reshape(-1,16)],axis=1)/n
        values=clocks(freq_draws.reshape(-1,25,6,16))
        ratios,ok=fit(amplitudes(values))
        runs.extend(ratios); validity.extend(ok)
        values[:,0]=reference
        fixed.extend(fit(amplitudes(values))[0])
    runs=np.array(runs); diff=runs[:,1]-runs[:,0]
    d=dict(circuits=probs.size//16,shots_per_setting=n,centers=centers.tolist(),
        ratios_from_window_centers_only=((centers[1::2]-centers[::2])/width).tolist(),
        exact_curve_ratios=exact.tolist(),observed=observed.tolist(),
        amplitudes={k:v.tolist() for k,v in zip(names,amp.reshape(4,6))},
        draws=len(runs),draws_with_four_in_range_maxima=int(sum(validity)),
        bootstrap_sd=runs.std(axis=0).tolist(),observed_difference=float(observed[1]-observed[0]),
        fixed_vacuum_bootstrap_sd=np.std(fixed,axis=0).tolist(),
        fixed_vacuum_difference_sd=float(np.std(np.diff(fixed,axis=1))),
        shared_calibration_difference_sd=float(diff.std()),
        shared_calibration_covariance=np.cov(runs.T).tolist(),
        shared_calibration_marginal_range_95=np.quantile(runs,[.025,.975],axis=0).tolist(),
        bootstrap_difference_range_95=np.quantile(diff,[.025,.975]).tolist())
    (OUT/'timing.json').write_text(json.dumps(d,indent=2,allow_nan=False)+'\n')
    print({k:v for k,v in d.items() if k!='amplitudes'})


if __name__=='__main__':
    main()
