"""M201, M204. Recount both Bell experiments and vary the calibration model."""
from collections import Counter
import json
from math import sqrt, pi, log2
import numpy as np
from hardware import A,C,OUT,one,data,raw,bits

B=10000
SEED=432051
U=1/16

def ideal():
    # Amplitude at shift v and phase index w after Bell readout is
    # (1/4) sum_x (-1)^(w.x) psi[x] conj(psi[x xor v]).
    H=np.array([[(-1)**bin(x&w).count('1') for x in range(16)] for w in range(16)])
    b=np.array([0]+[3]*7+[0]+[4]*7)
    def bell(phi):
        z=np.exp(1j*phi)/4
        p=np.concatenate([abs(H@(z*z[np.arange(16)^v].conj())/4)**2 for v in range(16)])
        assert abs(p.sum()-1)<1e-12
        return p
    # Marrakesh rounds each nonglobal Walsh coefficient to a nonzero multiple of pi/4.
    t=H@b/16
    assert np.all((abs(t[1:])>0)&(abs(t[1:])<1.5))
    q=bell(H@np.sign(t)*pi/4)
    # Fez uses two identical rounds of commuting CZ pairs, which cancel ideally.
    p=bell(b*pi/4)
    a=bell(np.zeros(16))
    assert abs(16*(p@p)-(4267-168*sqrt(2))/16384)<1e-14
    assert abs(16*(q@q)-1)<1e-14 and abs(16*(a@a)-1)<1e-14
    return p,q,a

def archives():
    a=data(A,'run2_ibm_qpu_hardware_results.json')
    pubs=['run2_sedenion_n4_phasepoly_'+v+'_8q' for v in ('magic','clifford_ctrl')]
    c=[Counter(),Counter()]
    f=one(A,'raw_98304_shots_dc*.jsonl')
    for line in f.read_text().splitlines():
        row=json.loads(line)
        if row['circuit'] in pubs:
            j=pubs.index(row['circuit'])
            assert row['job_id']==a['job_id'] and j==row['pub_index']
            c[j][row['bits']]+=1
    assert c==[data(A,'run2_raw_counts_dc*.json')[k] for k in pubs]
    cz=a['layout_and_isa_verification']['8q_phasepoly']['cz_count']
    assert cz==71
    yield 'Marrakesh',[[v] for v in c],[cz,cz]
    counts=raw('ym153_raw_counts_rank3_hardened*json')
    czs=data(C,'ym153_hardened_ibm_live_rank_3_results.json')['results']['Rank3_CayleyDickson_Staircase_And_HC_Join']['cz_counts']
    g=[]; costs=[]
    for label in ('magic','clifford_cal'):
        keys=['r3_sedenion_n4_'+label+'_8q__tw'+str(j) for j in range(4)]
        g.append([counts[k] for k in keys])
        cost,={czs[k] for k in keys}
        costs.append(cost)
    assert costs==[59,57]
    yield 'Fez',g,costs

def xi(counts,d=16):
    n=counts.sum(axis=-1)
    return d*(counts*(counts-1.)).sum(axis=-1)/(n*(n-1.))

def estimates(x,y,e):
    return {'uncorrected':-np.log2(x),
            'floor_subtracted_ratio':-np.log2(U+(1-U)*(x-U)/(y-U)),
            'unpowered_ratio':-np.log2(x/y),
            'CZ_powered_ratio':-np.log2(x/y**e)}

def shape(obs,ideal,rng):
    # Under ideal+uniform with constant visibility, conditioned on an
    # ideal-zero outcome, the label is uniform over the zero set.
    # Use a conditional multinomial null rather than small-cell asymptotics.
    zeros=obs[ideal<1e-24]
    n=zeros.sum(); k=len(zeros)
    expected=n/k
    stat=((zeros-expected)**2).sum()/expected
    ref=rng.multinomial(n,np.ones(k)/k,size=B)
    extreme=int(np.count_nonzero(((ref-expected)**2).sum(axis=1)>=stat*expected-1e-8))
    v=1-n/obs.sum()*256/k
    q=(obs/obs.sum()-1/256); p=ideal-1/256
    return dict(ideal_zero_labels=k,off_support_shots=int(n),off_support_extrema=[int(zeros.min()),int(zeros.max())],
           noise_visibility_from_zeros=v,direction_cosine=float((p@q)/np.linalg.norm(q)/np.linalg.norm(p)),
           pearson=stat,replicates_at_least_as_extreme=extreme,conditional_null_p_plus_one=(1+extreme)/(B+1))

def interval(v):
    return dict(sd=float(np.std(v,ddof=1)),central95=np.quantile(v,[.025,.975]).tolist())

def process():
    p,m,f=ideal()
    rng=np.random.default_rng(SEED)
    octave=sum((Counter(h) for k,h in raw('ym153_raw_counts_rank3_hardened*json').items()
                  if k.startswith('r3_octonion_n3_bell_6q__tw')),Counter())
    out=dict(seed=SEED,bootstrap=B,ideal=-log2(16*(p@p)),octonion_raw=-log2(xi(np.array(list(octave.values())),8)))
    vals=[]; sims=[]
    for name,pair,costs in archives():
        results=[]; est=[]; sim=[]
        for group,truth in zip(pair,[p,m if name=='Marrakesh' else f]):
            observed=np.zeros(256,dtype=int)
            boot=np.zeros((B,256),dtype=int)
            for h in group:
                a=np.array([h.get(format(i,'08b'),0) for i in range(256)])
                assert a.sum()==bits(h)
                observed+=a
                boot+=rng.multinomial(a.sum(),a/a.sum(),size=B)
            assert observed.sum()==8192
            est.append(xi(observed)); sim.append(xi(boot))
            results.append(dict(n=int(observed.sum()),strata=len(group),xi=est[-1],
                           xi_bootstrap=interval(sim[-1]),shape=shape(observed,truth,rng)))
        e=costs[0]/costs[1]
        v=estimates(*est,e)
        s=estimates(*sim,e)
        vals.append(v); sims.append(s)
        out[name]=dict(CZ=costs,signal=results[0],control=results[1],estimates=v,
                       stratified_bootstrap={k:interval(w) for k,w in s.items()})
    out['Fez_minus_Marrakesh']={k:dict(point=vals[1][k]-vals[0][k],**interval(sims[1][k]-sims[0][k]))
                               for k in vals[0]}
    return out

if __name__=='__main__':
    out=process()
    (OUT/'magic.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')
    print(out['ideal'],out['octonion_raw'])
    for k in ('Marrakesh','Fez'):
        d=out[k]
        for p in ('signal','control'):print(k,p,d[p]['xi'],d[p]['shape'])
        for t,x in d['estimates'].items():print(t,x,d['stratified_bootstrap'][t])
    print(out['Fez_minus_Marrakesh'])
