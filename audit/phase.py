"""Offline comparison of phase estimators in YM207 with matched estimators and shared calibration.
Use actual shot counts including calibration circuits. The only inputs to the estimators are the
histograms, their setting names and the published step numbers. Programmed targets used for errors.
"""
from hardware import raw,bits,OUT,json
import numpy as np

K=np.array([4**i for i in range(8)])
TARGET=np.array([np.arctan(53*np.sqrt(3)/253),13/439])
DATA=raw('ym207_raw_counts*json')
QUBITS=(np.arange(8)[:,None]>>np.arange(3))%2
NAMES=list(DATA)
COUNTS=np.array([[DATA[name].get(format(i,'03b'),0) for i in range(8)] for name in NAMES])
assert (COUNTS.sum(axis=1)==4096).all()

def decode(c):
    """c axis order: sample, circuit, outcome."""
    p=c/c.sum(axis=2,keepdims=True)
    ix=NAMES.index
    # Each bit on each of the two calibration states gives a column of the response.
    ro=p[:,[ix('ro_all0'),ix('ro_all1')]]@QUBITS
    mass=np.ones((len(c),8,8))
    for q in range(3):
        prob=ro[:,QUBITS[:,q],q]
        mass*=np.where(QUBITS[:,q,None],prob[:,None,:],1-prob[:,None,:])
    corrected=(p@np.linalg.inv(mass).transpose(0,2,1)).clip(0,1)
    corrected/=corrected.sum(axis=-1,keepdims=True)
    A={}
    for tag in ('vtoff','qiskit_opt3'):
        cols=[ix('trackA_'+tag+'_K32_'+q) for q in ('cos','sin')]
        a=p[:,cols]
        b=corrected[:,cols]
        for key,t in [('raw',a),('corrected',b)]:
            den=t[:,:,0]+t[:,:,2]
            pair=(t[:,:,0]-t[:,:,2])/den
            marg=t@(1-2*QUBITS[:,1])
            A[tag+'_'+key+'_marginal']=np.linalg.norm(marg,axis=1)
            A[tag+'_'+key+'_conditioned']=np.linalg.norm(pair,axis=1)
            A[tag+'_'+key+'_acceptance']=den.mean(axis=1)
    even=corrected[:,:,::2]
    normalized=even/even.sum(axis=-1,keepdims=True)
    # Columns are the two observables from the populations 000 010 100 110.
    signal=normalized@np.array([[1,1],[-1,1],[-1,-1],[1,-1]])
    cal=signal[:,[ix('spring_cal_phi'+t) for t in ('0','pi','half','3half')]]
    bias=cal.mean(axis=1)
    skew=np.angle((cal[:,0]-cal[:,1])+1j*(cal[:,2]-cal[:,3]))
    steps=[]
    for k in K:
        x,y=[signal[:,ix(f'trackB_unrolled_K{k}_{z}')]-bias for z in ('cos','sin')]
        angle=np.arctan2(y,x)+skew
        if not steps: estimate=np.where(angle<-.5*np.pi,angle+2*np.pi,angle)
        else:
            principal=angle/k
            estimate=principal+(2*np.pi/k)*np.rint((steps[-1]-principal)*k/(2*np.pi))
        steps.append(estimate)
    B=np.stack(steps,axis=1)
    B[:,:,1]=B[:,:,1]/B[:,:,0]
    return A,B

if __name__=='__main__':
    a,b=decode(COUNTS[None,:,:])
    boot=[]
    rng=np.random.default_rng(20261226)
    for _ in range(20):
        samples=np.stack([rng.multinomial(4096,row/4096,size=500) for row in COUNTS],axis=1)
        boot.append(decode(samples)[1])
    boot=np.concatenate(boot,axis=0)
    err=abs(b[0]/TARGET-1)
    errors=abs(boot/TARGET-1)
    qs=np.quantile(boot,[.025,.975],axis=0)
    rep=[]
    for i,k in enumerate(K):
        rep.append(dict(K=int(k),estimates=b[0,i].tolist(),absolute_relative_error=err[i].tolist(),
            minus_log10_relative_error=(-np.log10(err[i])).tolist(),
            bootstrap_CI95=qs[:,i,:].T.tolist(),bootstrap_sd=boot[:,i].std(axis=0).tolist(),
            bootstrap_freq_below_1ppm_atm=float((errors[:,i,0]<1.e-6).mean())))
    pulls={}
    ref=COUNTS[NAMES.index('spring_cal_phi0'),0]/4096
    for j,key in enumerate(NAMES):
        if key.startswith('cert'):
            u=COUNTS[j,0]/4096
            pulls[key]=dict(raw000=u,reported_control_statistic=(u-ref)/np.sqrt(2*ref*(1-ref)/4096),
                            pooled_two_proportion_statistic=(u-ref)/np.sqrt((u+ref)*(1-(u+ref)/2)/4096))
    results=dict(trackA_at_32={k:float(v[0]) for k,v in a.items()},
        trackB_order=['omega_atm','dm21_over_dm31'],programmed=TARGET.tolist(),trackB=rep,
        ref_000=ref,controls=pulls,resamples=len(boot),seed=20261226)
    (OUT/'phase.json').write_text(json.dumps(results,indent=2,allow_nan=False)+'\n')
    print(results['trackA_at_32'])
    print(rep[-2:]); print(pulls)
