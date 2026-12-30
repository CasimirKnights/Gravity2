"""Independent reconstruction of the T172 score under its own assumptions.
Parse the actual status column, enumerate the discrete menus and read the four
archived numerical records. This checks a diagnostic, never a likelihood.
"""
import json, re, math
from pathlib import Path
from itertools import product
from collections import Counter
from math import log2, log, sqrt, hypot, pi, prod
from scipy.integrate import quad
from scipy.special import i0e

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
S=ROOT/'python_algos/sedenion_sm/cache_kernels/agent_tests_on_the_lump'
def checklist():
    src=(ROOT/'UNIFICATION_CHECKLIST.md').read_text()
    ids={}
    contains=[]
    for ln,line in enumerate(src.splitlines(),1):
        if re.match(r'^\| [A-H]\d+\.\d+ \|',line):
            key,_,status,other,_=line[2:].split(' | ',4)
            assert key not in ids
            # The next field describes the comparator. Never infer this result from it.
            m=re.match(r'(DONE|FOUND|OPEN|NOT TRIED|FAILED|EXCLUDED)\b',status)
            if not m: assert status.startswith('(a) ') and 'DONE' in status and 'FAILED' in status
            mark=m[1] if m else 'MIXED'
            ids[key]=[ln,mark]
            if mark not in ('FAILED','EXCLUDED') and re.search(r'\b(FAILED|EXCLUDED)\b',status):
                contains.append(key)
    gates=src.split('## Gating',1)[1].split('\n## ',1)[0]
    gatekeys=re.findall(r'^\| ([A-Z][0-9]+) \| ',gates,re.M)
    counts=Counter(r[1] for r in ids.values())
    return dict(counts=dict(counts),total=len(ids),gates=gatekeys,mentions_elsewhere_in_status=contains,
                classified_by_first_mark=ids)

def structural():
    d=(1,2,3,3,6,6)
    choices=[p for p in product(*(range(1+16//x) for x in d)) if sum(a*b for a,b in zip(d,p))==16]
    valid=[p for p in choices if p[2]+2*p[4]==p[3]+2*p[5] and (p[1]+3*(p[4]+p[5]))%2==0]
    assert (2,1,0,2,1,0) in valid and (2,1,2,0,0,1) in valid
    out=dict(content=len(choices),anomaly_free=len(valid),content_bits=log2(len(choices)/2),
             generations_bits=log2(8/6),charges={})
    # Sum/color, sum/weak, gravity and cubic anomalies, in sixths.
    # Index singlet pairs jointly by their linear and cubic charges.
    for radius in (6,12):
        domain=range(-radius,radius+1)
        pairs=Counter((a+b,a**3+b**3) for a,b in product(domain,repeat=2))
        af=0
        for q,u,d,l in product(domain,repeat=4):
            if 2*q+u+d or 3*q+l:continue
            af+=pairs[-6*q-3*u-3*d-2*l,-6*q**3-3*u**3-3*d**3-2*l**3]
        total=len(domain)**6
        bits=log2(total/2)
        out['charges'][radius]=dict(assignments=total,anomaly_free=af,charge_bits=bits,
                conditioned_on_anomaly_freedom=log2(af/2),tier1=out['content_bits']+out['generations_bits']+bits)
    return out

def records():
    names={}
    def text(k):
        p,=S.glob('agent_hn%d_*_output_*.txt'%k)
        names[k]=str(p.relative_to(ROOT))
        return p.read_text()
    data={}
    for line in text(63).splitlines():
        if re.match(r'^\s*\d+\. ',line) and ' vs ' in line and '+-' in line:
            k,body=line.strip().split('.',1)
            data[int(k)]=tuple(map(float,body.split('=')[1].split('[')[0].replace('vs',' ').replace('+-',' ').split()))
    assert set(range(1,21)).issubset(data)
    ef=text(70)
    trials=[(float(a),float(b)) for a,b in re.findall(r'eta_B = (\S+) \(obs = (\S+),',ef)]
    bp=[v for v in trials if .5<v[0]/v[1]<2]
    laws=text(75).splitlines()
    cnt=sum(bool(re.match(r'^\s*\* \w+_',r)) for r in laws)
    idx=next(i for i,r in enumerate(laws) if '75A1_1o36_WL1' in r)
    tm,me=(float(a)/100 for a in re.findall(r'(?:tau/mu|mu/e) =\s*([\d.+\-]+)%',laws[idx+1]))
    us,cb=(float(a) for a in re.findall(r'\|V_[uc][sb]\| = ([\d.]+)',laws[idx+2]))
    tb={}
    for r in text(73).splitlines():
        m=re.search(r'm_([tb])\s+\(M_Z\) =\s+(\S+) GeV\s+vs\s+PDG\s+(\S+) \+-\s+(\S+)',r)
        if m:tb[m[1]]=tuple(map(float,m.groups()[1:]))
    p,m,s=tb['t']
    b,n,t=tb['b']
    data[8]=(us,*data[8][1:])
    data[9]=(cb,*data[9][1:])
    logobs={name:data[i] for i,name in zip((1,2,3,4,8,9,10,19,20),('b/s','s/d','t/c','c/u','Vus','Vcb','Vub','dm31','dm21'))}
    logobs.update({'tau/mu':(1+tm,1,.0047/16.9856),'mu/e':(1+me,1,.2019/210.6651),
                   't/b':(p/b,m/n,(m/n)*hypot(s/m,t/n)),'eta_B':(*bp[0],.04e-10)})
    linobs={name:(*data[i],180 if i==13 else 1) for i,name in zip((13,16,17,18),('gamma','s12','s23','s13'))}
    return names,cnt,len(trials),bp,logobs,linobs

def evaluate():
    t1=structural()
    names,n75,n70,bp,raw,linear=records()
    # Evaluate the same infinite Green integral using a finite transformed domain.
    g0=quad(lambda q:i0e(2*q/(1-q))**4/(1-q)**2,0,1,epsabs=1.e-13,epsrel=1.e-13)[0]
    K=4*pi*g0/3
    mu=8*(2-3*sqrt(2)/4-sqrt(15)/5)
    r4=2*mu/(4*K)
    old_width=max(abs(log(r4)),log(4.38/4.))
    menus=[133,7*24*9,2,3,4,n75*3,n70,6]
    costs={'A':log2(prod(menus)),'B':log2(prod(menus)*12**4)}
    out=dict(checklist=checklist(),T1=t1,archived=names,menus=menus,costs=costs,
          hn70_accepted=bp,legacy=dict(G0=g0,M0a=mu,rs_over_a_at_four=r4,N_star=4*r4),
          dropped=['b/s','s/d','Vus','s12'],scores={})
    def gain(width,sigma):return max(0.,log2(width/(2*sigma)))
    for span in (4,10):
        def logarithmic(p,m,s):return gain(span*log(10),max(abs(log(p/m)),s/m))
        def uniform(p,m,s,w):return gain(w,max(abs(p-m),s))
        t2={'s/mu':logarithmic(1/3,.336,.029),'d/e':logarithmic(3,3.55,.25),
            'Vus':logarithmic(1/sqrt(19.91),.225,hypot(.0008,.225*2.23/(2*19.91))),
            's12':uniform(1/3,.307,.012,1),'16 ladder':0,
            'y_b=y_tau':gain(log(1.3252e19/91.1876),log(5.4/2.7)/2) if 2.7e5<=4.94e5<=5.4e5 else 0,
            'T90':-log2(5*2*abs(.2-.19954)/.3),'T167':gain(2*log(10),old_width)}
        t2cost={'d/e':1,'y_b=y_tau':1,'T167':4}
        t3={k:logarithmic(*row) for k,row in raw.items()}
        t3.update({k:uniform(*row) for k,row in linear.items()})
        keep={k:v for k,v in t3.items() if k not in out['dropped']}
        assert len(t3)==17 and len(keep)==13
        s2=sum(t2.values())-sum(t2cost.values())
        s3=sum(keep.values())
        combined={k:t1['charges'][6]['tier1']+s2+s3-cost for k,cost in costs.items()}
        out['scores'][span]=dict(T2=t2,T2_cost=t2cost,T2_net=s2,T3=t3,T3_used=sum(keep.values()),
                 retained=list(keep),T3_full=sum(t3.values()),combined=combined,
                 remove_T167_and_its_cost={k:v-t2['T167']+4 for k,v in combined.items()})
    return out

if __name__=='__main__':
    out=evaluate()
    print(out['checklist']['counts'],out['T1'],out['legacy'])
    for s,x in out['scores'].items():print(s,x['T2_net'],x['T2']['T167'],x['combined'],x['remove_T167_and_its_cost'])
    (HERE/'ledger.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')
