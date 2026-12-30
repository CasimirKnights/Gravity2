"""Secondary circuit observables from the local histograms. No hardware SDK or live runners.
The basis-state and rotating-frame comparisons here concern generic gate characterization only.
"""
from collections import Counter,defaultdict
from math import sqrt, sin, cos, pi
import numpy as np
from hardware import OUT,raw,bits,json

def load(n):
    return raw('ym%d_raw_counts*.json'%n)

def fraction(c,event):
    return sum(n for s,n in c.items() if event(s))/bits(c)

def bus():
    groups=defaultdict(Counter)
    for k,v in load(167).items():
        groups[k.split('__tw')[0]].update(v)
    out={}
    for tag,c in groups.items():
        if tag.startswith('p2_64q'):
            vals=np.array([[s[i:i+8] for i in range(0,64,8)][::-1] for s in c])
            assert all(len(s)==64 for s in c)
            w=np.array(list(c.values()))
            good=vals=='10000000'
            one=np.char.count(vals,'1')==1
            hits=w@good
            kept=w@one
            v=good.sum(1)
            out[tag]=dict(shots=bits(c), per_bus_kept=kept.tolist(),per_bus_exclusive=hits.tolist(),
                          mean_conditional=np.mean(hits/kept),mean_exclusive=np.mean(hits/bits(c)),
                          all_eight_one_active=int(w@(one.all(1))), all_eight_correct=int(w@(v==8)),
                          all_eight_rate=float(w@(v==8)/bits(c)),
                          histogram_simultaneously_correct=(w[:,None]*(v[:,None]==np.arange(9))).sum(0).tolist())
        elif tag.startswith('p3_'):
            n=bits(c); ground=c['0'*15]; target=c['1'+'0'*14]
            if 'ramsey' in tag:
                out[tag]=dict(shots=n,kept=ground+target,conditional_zero=ground/(ground+target),
                    raw_marginal_zero=fraction(c,lambda s:s[0]=='0'))
            else:
                kept=sum(w for s,w in c.items() if s.count('1')==1)
                out[tag]=dict(shots=n,kept=kept,exclusive=target,conditional=target/kept,
                    all_shots=target/n,marginal=fraction(c,lambda s:s[0]=='1'))
    pos,neg=[out['p3_15q_2layer_hc_ramsey_'+sgn] for sgn in ('plus','minus')]
    out['ramsey_visibility']={k:pos[k]-neg[k] for k in ('conditional_zero','raw_marginal_zero')}
    return out


def ring():
    out={}
    for n,head in [(172,4),(174,2)]:
        data=load(n)
        # The orientation changes with odd bonds. Evaluate all 4 products jointly per shot.
        def estimate(c,alternating,cal=False):
            p=np.array([[1-2*int(s[-1-head-j]) for j in range(4)] for s in c])
            if cal:
                p=(p-bias)/scale
            bonds=p*np.roll(p,-1,axis=1)
            x=bonds@np.array([1,-1,1,-1]) if alternating else bonds.sum(axis=1)
            weights=np.array(list(c.values()))
            m=weights@x/bits(c)
            return m,weights@((x-m)**2)/(bits(c)*(bits(c)-1))
        if n==172:
            def z(c,q):
                return 1-2*fraction(c,lambda s:s[-1-q]=='1')
            cal=np.array([[z(data['ro_cal_all'+i],q) for q in range(4,8)] for i in ('0','1')])
            scale=np.maximum(.25,(cal[0]-cal[1])/2); bias=cal.mean(axis=0)
        for key in data:
            if not key.endswith('__XYXY'): continue
            name=key[:-6]
            a,b=[estimate(data[name+'__'+part],True) for part in ('XYXY','YXYX')]
            l,r=[estimate(data[name+'__'+part],False) for part in ('XXXX','YYYY')]
            z=data[name+'__ZZZZ']
            pop=sum(fraction(z,lambda s: s[-1-head-j]=='1') for j in range(4))
            rec=dict(current=a[0]-b[0],current_se=sqrt(a[1]+b[1]),population=pop,current_per_population=(a[0]-b[0])/pop,
                     XX_plus_YY=l[0]+r[0],XX_plus_YY_se=sqrt(l[1]+r[1]))
            if n==172:
                rec['XX_plus_YY_corrected']=sum(estimate(data[name+'__'+k],False,True)[0] for k in ('XXXX','YYYY'))
            out[name]=rec
    out['inductance_contrast']={k:out['r5_true_key_pos_inductor_plusL'][k]-out['r6_true_key_neg_inductor_minusL'][k]
                                for k in ('XX_plus_YY','XX_plus_YY_corrected')}
    rows=[next(val for key,val in out.items() if key.startswith('S%d__A_'%i)) for i in range(4)]
    out['four_independently_prepared_strokes']={k:[v[k] for v in rows] for k in ('current','current_se','population','current_per_population')}
    out['current_gain']=rows[-1]['current']/rows[0]['current']-1
    out['gain_per_population']=rows[-1]['current_per_population']/rows[0]['current_per_population']-1
    return out


def flags():
    out={}
    for key,c in load(200).items():
        if not key.endswith('TARGET_FID'):continue
        out[key]=dict(n=bits(c),receiver=fraction(c,lambda s:s[1]=='0'),cert=fraction(c,lambda s:s[2]=='0'),
                     hit_and_cert=fraction(c,lambda s:s[1:3]=='00'),fallback_flag_and_both_ports=fraction(c,lambda s:s[:3]=='001'),
                     fallback_flag_and_receiver=fraction(c,lambda s:s[1:3]=='01'))
    return out


def corners():
    d=load(201)
    out={}
    for tag in ('virtual_lego','standard_local_ccx'):
        counts={}
        for k in range(8):
            target=k^2 if (k&5)==5 else k
            c=d['corner_'+format(k,'03b')+'__'+tag]
            counts[format(k,'03b')]=dict(target=format(target,'03b'), hits=c[format(target,'03b')],total=bits(c))
        out[tag]=dict(corners=counts,mean=np.mean([v['hits']/v['total'] for v in counts.values()]))
    # Check the published Y-rotation sequence on the target wire for fixed controls.
    phases={}
    for a,b in [(0,0),(0,1),(1,0),(1,1)]:
        mat=np.eye(2)
        for sign,flip in zip([1,1,-1,-1],[a,b,a,0]):
            t=sign*pi/8
            mat=np.array([[cos(t),-sin(t)],[sin(t),cos(t)]])@mat
            if flip: mat=mat[::-1]
        assert np.allclose(abs(mat),np.eye(2)[::-1] if a*b else np.eye(2))
        assert np.allclose(mat@mat,np.eye(2))
        phases[f'q0={a},q2={b}']=np.rint(mat).astype(int).tolist()
    out['ideal_target_matrix_by_controls']=phases
    return out


def storm():
    d=load(208)
    out={}
    for tag,c in d.items():
        if not tag.endswith('phaseX'):continue
        x=fraction(c,lambda s:s[-1]=='0')
        y=fraction(d[tag[:-1]+'Y'],lambda s:s[-1]=='0')
        out[tag.split('__phase')[0]]=dict(plus_X=x,plus_Y=y,mean=(x+y)/2,SE=sqrt((x*(1-x)+y*(1-y))/bits(c))/2)
    a=out['E3__R1_fast_unrolled_multibus']; b=out['E3__R2_passive_volatile']
    out['comparison']=dict(independent_shot_z=(a['mean']-b['mean'])/sqrt(a['SE']**2+b['SE']**2),
                best_fixed_output_XY_mean=(1+sqrt(.5))/2)
    return out


if __name__=='__main__':
    x=dict(bus=bus(),ring=ring(),routing=flags(),corners=corners(),memory=storm())
    (OUT/'circuits.json').write_text(json.dumps(x,indent=2,allow_nan=False)+'\n')
    for k,v in x['bus'].items():
        if '64q' in k:print(k,*(v[j] for j in ['mean_conditional','mean_exclusive','all_eight_correct','shots','all_eight_rate']))
        elif 'ramsey' in k or 'recursive_hc' in k: print(k,v)
    for k in ('inductance_contrast','four_independently_prepared_strokes','current_gain','gain_per_population'):
        print(k,x['ring'][k])
    for k in ('virtual_lego','standard_local_ccx'):
        print(k,x['corners'][k]['mean'])
    for k,v in x['routing'].items():
        if k.startswith(('R1','R3')):print(k,v)
    print(x['memory']['E3__R1_fast_unrolled_multibus'],x['memory']['comparison'])
