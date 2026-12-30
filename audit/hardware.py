"""Recount Gravity 2 archives and reconstruct key observables, offline.
Run with Python 3.9+ and NumPy. No QPU, accounts, submissions, or live runner imports.
The energy axis comes from YM159 metadata. Scoring is independent of the saved scores.
"""
from collections import Counter, defaultdict
from pathlib import Path
import csv
import hashlib
import json
import math
import re
import numpy as np

OUT = Path(__file__).resolve().parent
ROOT = OUT.parents[1]
C = ROOT/'ym_closure_20261213'
K = ROOT/'python_algos/sedenion_sm/cache_kernels'
A = ROOT/'applications/04_cloud_qpu_ibm_heron_build'


def one(folder,pat):
    path, = folder.glob(pat)
    return path


def data(folder,pat):
    return json.loads(one(folder,pat).read_text())


def raw(pat):
    d=data(C,pat)
    return d.get('counts_by_name',d.get('counts'))


def bits(c):
    assert all(re.fullmatch('[01 ]+',key) and type(n)==int and n>=0 for key,n in c.items())
    return sum(c.values())


def ledger():
    # Select one archive per job. Run 7 stores 6 jobs together. Run 11 has two copies.
    part1=(ROOT/'EXPERIMENTS.md').read_text().split('## PART 2.',1)[0]
    chunks=re.split(r'(?m)^(\d+)\.\s+\*\*',part1)
    register={int(run):(set(re.findall(r'\bdc[a-z0-9]{18}\b',entry)),
                       set(re.findall(r'\x60(ibm_[a-z]+)\x60',entry)))
              for run,entry in zip(chunks[1::2],chunks[2::2])}
    assert set(register)==set(range(1,24))
    rows=[]
    def add(run,backend,job_id,file,counts,storage='histogram'):
        listed,devices=register[run]
        assert job_id in listed
        if backend is None:
            backend,=devices
        assert devices=={backend} or (run==2 and not devices and backend)
        assert job_id not in [r['job'] for r in rows] and job_id
        rows.append(dict(run=run,backend=backend,job=job_id,blocks=len(counts),shots=int(sum(counts)),
                   storage=storage,path=str(file.relative_to(ROOT)),sha256=hashlib.sha256(file.read_bytes()).hexdigest()))
    for i,f in enumerate(sorted(A.glob('raw_*_shots_dc*.jsonl')),1):
        grouped=defaultdict(set)
        jobs=set()
        for line in f.read_text().splitlines():
            x=json.loads(line)
            jobs.add(x['job_id'])
            assert re.fullmatch('[01 ]+',x['bits']) and x['shot'] not in grouped[x['pub_index']]
            grouped[x['pub_index']].add(x['shot'])
        job,=jobs
        meta=data(A,('live','run2')[i-1]+'_ibm_qpu_hardware_results.json')
        assert meta['job_id']==job and all(v==set(range(meta['shots_per_circuit'])) for v in grouped.values())
        add(i,meta['backend'],job,f,[len(v) for v in grouped.values()],'shot rows')
    assert len(rows)==2
    for i,pat in enumerate(['probe_speed_on_ibm/counts_dc*.json','author_runs_on_ibm/counts_T196*.json',
            'author_runs_on_ibm/counts_T191*.json','author_runs_on_ibm/counts_T192*.json'],3):
        f=one(K,pat); d=json.loads(f.read_text())
        add(i,d.get('backend'),d['job_id'],f,[bits(v) for v in d['counts']])
    f=K/'battery_on_the_chip/hardware/counts_T202.json'
    meta=json.loads((f.parent/'job.json').read_text())
    d=json.loads(f.read_text())
    assert d['job_ids']==meta['job_ids'] and len(d['job_ids'])==len(meta['parts'])==6
    assert sorted(sum(meta['parts'],[]))==list(range(len(d['counts'])))
    counts=[bits(v) for v in d['counts']]
    assert counts==meta['shots']
    for job,part in zip(d['job_ids'], meta['parts']):
        add(7,meta['backend'],job,f,[counts[j] for j in part])
    f=K/'law_loop_on_the_chip/memory_hardware.json'
    d=json.loads(f.read_text())['memory']
    meta=json.loads((f.parent/'job.json').read_text())
    assert all(len(v)==meta['shots'] and all(re.fullmatch('[01 ]+',s) for s in v) for v in d.values())
    add(8,meta['backend'],meta['job_id'],f,[len(v) for v in d.values()],'shot arrays')
    archive=['153_raw_counts_rank1','153_raw_counts_rank2','153_raw_counts_rank3_hardened']+[
        str(k)+'_raw_counts' for k in (159,167,172,174,175,200,201,208,202,209,207,210)]
    for i,key in enumerate(archive,9):
        f=one(C,'ym'+key+'*.json')
        d=json.loads(f.read_text())
        cs=d.get('counts_by_name',d.get('counts'))
        if i==11:
            assert data(C,'ym153_raw_counts_rank3_staircase*json')['counts_by_name']==cs
        add(i,d.get('backend'),d['job_id'],f,[bits(v) for v in cs.values()])
    assert all(listed=={r['job'] for r in rows if r['run']==run} for run,(listed,_) in register.items())
    assert {r['job'] for r in rows}==set(re.findall(r'\bdc[a-z0-9]{18}\b',part1))
    with (OUT/'jobs.csv').open('w',newline='') as handle:
        w=csv.DictWriter(handle,fieldnames=rows[0].keys())
        w.writeheader(); w.writerows(rows)
    def total(*runs):
        return sum(r['shots'] for r in rows if r['run'] in runs)
    return dict(jobs=len(rows),runs=len(set(r['run'] for r in rows)),
                shots=sum(r['shots'] for r in rows),by_backend={b:sum(r['shots'] for r in rows if r['backend']==b)
                for b in sorted({x['backend'] for x in rows})},subtotal_6_and_8_to_23=total(6,*range(8,24)),
                ym158_counted=total(8,9,10,11,12),companion_test_jobs=total(6,10,12,16,21,23))


def unroll(cs):
    merged=defaultdict(Counter)
    for key,ctr in cs.items():
        merged[key.split('__tw')[0]].update(ctr)
    return merged


def merger(cs):
    out={}
    for key,c in cs.items():
        if not key.startswith('c1_'): continue
        k=int(re.search('K([1-3])',key)[1])
        n=bits(c)
        dark=c[format((1<<k)-1,'06b')]
        rad=[c[format(1<<q,'06b')] for q in (3,4,5)]
        emitted=sum(rad)
        kept=dark+emitted
        out[key]=dict(k=k,n=n,kept=kept,emitted=emitted,three_modes=rad,retention=kept/n,
                      conditional=emitted/kept,all_shots=emitted/n)
    return out


def single_exc(c,sites=10):
    return np.array([c.get(format(1<<q,'0%db'%sites),0) for q in range(sites)])


def white():
    rows=data(K,'author_runs_on_ibm/counts_T192*json')['counts'][1:]
    out=[]
    for t,cs in zip((2,5,10,15,20,27.6),rows):
        c=single_exc(cs)
        n=bits(cs); m=int(c.sum())
        out.append(dict(t=t,n=n,kept=m,retention=m/n,horizon=int(c[2]),conditional=c[2]/m,
                        all_shots=c[2]/n,inside=c[:2].sum()/m,centroid=float(c@np.arange(1,11)/m)))
    return out


def linefit(x,p,floor=0.0008):
    pick=(x>1e-9)&(p>floor)
    t=x[pick]; y=np.log(p[pick])
    slope,intercept=np.polyfit(t,y,1)
    return dict(points=int(pick.sum()),T=float(-1/slope),
                R2=float(1-((y-t*slope-intercept)**2).sum()/((y-y.mean())**2).sum()))


def radiation(cs):
    meta=data(C,'ym159_live_ibm_fez_capstone4_results.json')['meta']['capstone2_meta']
    eps=np.array(meta['eps_out'])
    sig,twin,flat=[cs['c2_horizon_'+k] for k in ('sig_rs1p015','sealed_twin_rs1p015','flat_ctrl')]
    vectors=[single_exc(d) for d in (sig,twin,flat)]
    ns=[int(v.sum()) for v in vectors]
    p,q,r=[v[2:]/v.sum() for v in vectors]
    residual=p-q
    fit=linefit(eps,residual)
    plus=eps>1e-9
    rs=float(meta['rs']); law=1/(4*math.pi*rs)
    # Count-noise-only sensitivity. Each arm is a single multinomial. First 2 outcomes stay in its denominator.
    rng=np.random.default_rng(1592)
    x,y=[rng.multinomial(n,v/n,size=10000)[:,2:]/n for v,n in zip(vectors[:2],ns[:2])]
    z=x-y
    temps=[linefit(eps,v)['T'] for v in z if ((v>8.e-4)&plus).sum()>=3]
    leave=[]
    for j in np.nonzero(plus)[0]:
        line=residual.copy(); line[j]=0
        leave.append(linefit(eps,line)['T'])
    return dict(rs=rs,law=law,totals=[bits(d) for d in (sig,twin,flat)],kept=ns,
        energy=eps[plus].tolist(),sig=p[plus].tolist(),twin=q[plus].tolist(),difference=residual[plus].tolist(),
        raw=linefit(eps,p),subtracted=fit,flat_subtracted=linefit(eps,r-q),relative_offset=fit['T']/law-1,
        simulation=linefit(eps,np.array(meta['p_exact'])),leave_one_out_T=leave,
        multinomial_resamples=len(temps),multinomial_std=float(np.std(temps)),
        multinomial_95=np.quantile(temps,[.025,.975]).tolist(),four_modes_in_resamples=int(
            (((z>8.e-4)&plus).sum(axis=1)==4).sum()))


def chsh():
    d=raw('ym210_raw*json')
    out={}
    for arm in ('b0_mirror_on','b0_no_mirror','b1_mirror_on'):
        corr=[]; var=0.
        for j in range(4):
            cs=d['chsh_'+arm+'_A%d_B%d'%(j//2,j%2)]
            c=sum(v*(1 if s[-1]==s[-2] else -1) for s,v in cs.items())/bits(cs)
            var+=(1-c*c)/bits(cs)
            corr.append(c)
        S=sum(corr[:3])-corr[3]
        out[arm]=dict(S=S,shot_se=math.sqrt(var),above2=(S-2)/math.sqrt(var),correlators=corr)
    for b in (0,1):
        for tag in ('mirror_on','no_mirror'):
            name='lock_b%d_'%b+tag
            cs=d[name]
            ctr=Counter()
            for s,n in cs.items(): ctr[int(s[-2:],2)]+=n
            correct=ctr[1+b]; wrong=ctr[2-b]
            out[name]=dict(total=bits(cs),kept=correct+wrong,target=correct,conditional=correct/(correct+wrong),
                           all_target=correct/bits(cs),half_credit=.5+.5*(correct-wrong)/bits(cs))
    for arm in ('mirror_on','no_mirror'):
        name='word32_1011_'+arm
        cs=d[name]; ctr=Counter()
        for s,n in cs.items():
            ctr[tuple((int(s,2)>>(8*i))&3 for i in range(4))]+=n
        kept=sum(n for t,n in ctr.items() if all(v in (1,2) for v in t))
        target=ctr[2,1,2,2]
        out[name]=dict(total=bits(cs),kept=kept,target=target,conditional=target/kept,
                       all_target=target/bits(cs))
    return out


def occupations():
    ram=raw('ym153_raw_counts_rank2*.json')
    out={}
    for name,cs in ram.items():
        a=(3,4) if 'launch' in name or 'catch' in name or 'bounce' in name else (0,1)
        ctr=Counter()
        for s,n in cs.items(): ctr[sum(int(s[-1-q]) for q in a)]+=n
        out[name]=dict(reported_occupation=(ctr[1]+2*ctr[2])/bits(cs),
                    at_least_one=(ctr[1]+ctr[2])/bits(cs),exactly_one_in_pair=ctr[1]/bits(cs),
                    only_one_global=single_exc(cs,5)[list(a)].sum()/bits(cs))
    d=raw('ym175_raw_counts*.json')
    for k in range(1,7):
        key,=[x for x in d if x.startswith('R%d_'%k) and x.endswith('_Z_ALL')]
        cs=d[key]
        mat=np.array([[int(s[-1-q]) for q in (10,11,12,23,24,25)] for s in cs])
        w=np.array(list(cs.values())); n=int(w.sum())
        means=w@mat/n
        # Treat each shot as one observation, retaining covariance among the six drains.
        se=math.sqrt(w@((mat.mean(axis=1)-means.mean())**2)/(n*(n-1)))
        out[key]=dict(n=n,per_drain=means.tolist(),mean=float(means.mean()),shot_se=se,
                     z_above_half=(means.mean()-.5)/se)
    return out


def tones():
    d=raw('ym209_raw*json')
    def p(name):
        ctr=d['partB_'+name]
        return sum(v for s,v in ctr.items() if s[0]=='0')/bits(ctr)
    scale=2*((p('uniform_survival')-p('ro_all1'))/(p('ro_all0')-p('ro_all1')))-1
    out={}
    for k,omega in zip(['uniform','triplet','doublet'],[0,math.acosh(3),math.acosh(4)]):
        v=p(k+'_survival')
        direct=-.5*math.log(min(1.,max(1.e-6,(v-(1-scale)/2)/scale)))
        u=p('uniform_interferometric')
        s=(p(k+'_interferometric')-u)/(p('cal_anc_plus_interferometric')-u)
        interfer=-.5*math.log(.5*(1+(1 if v>.5 else -1)*math.sqrt(1-s*s)))
        out[k]=dict(raw_survival=v,exact=omega,direct=direct,
                    rel_error=direct/omega-1 if omega else None,interferometric=interfer)
    x,y=[out[k]['raw_survival'] for k in ('triplet','doublet')]
    n=bits(d['partB_triplet_survival'])
    out['difference_over_shot_se']=(x-y)/math.sqrt((x*(1-x)+y*(1-y))/n)
    out['tear']={k:sum(n for s,n in cs.items() if s[0]=='1')/bits(cs) for k,cs in d.items() if k.startswith('tear_')}
    return out


if __name__=='__main__':
    archive=ledger()
    cs=unroll(raw('ym159_raw_counts*.json'))
    out=dict(ledger=archive,merger=merger(cs),white=white(),radiation=radiation(cs),chsh=chsh(),
             occupations=occupations(),tones=tones())
    (OUT/'hardware.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')
    print(archive)
    print('Full scores and denominators in hardware.json and jobs.csv')
