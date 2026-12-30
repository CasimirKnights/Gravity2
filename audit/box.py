"""M235, YM206. Audit the rounded threshold by rational enclosures.
This checks two scalar bounds. It does not evaluate a gauge integral.
The summable-mode inequality and a four-axis certificate are in BoxAudit.lean.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import ceil, floor, isqrt
import hashlib
import json

HERE=Path(__file__).resolve().parent
SRC=HERE.parents[1]/'python_algos/door1_horizon/ym206_pure_math_ym_box_step_and_tail_contraction.py'
S=10**58

def low(y):
    return Q(floor(y*S),S)

def high(y):
    return Q(ceil(y*S),S)

def exp_bounds(x):
    # Positive Taylor series. The tail starting at 51 has ratio <= x/52.
    assert 0<=x<=Q(1,3)
    term=s=Q(1)
    for i in range(1,51):
        term*=x/i
        s+=term
    return low(s),high(s+term*x/51/(1-x/52))

def sqrt_bounds(x):
    assert x>=0
    k=isqrt(floor(x*S*S))
    a,b=Q(k,S),Q(k+1,S)
    assert a*a<=x<b*b
    return a,b

def envelope(x,original):
    # r = exp(t_j). Each update factor is increasing in r here.
    a,b=exp_bounds(x)
    for j in range(4):
        assert 1<=a<=b<2
        if original:
            c=sqrt_bounds(1-(a-1)**2)[1]
            d=sqrt_bounds(1-(b-1)**2)[0]
            a,b=low(4*a*a/(1+c)**2),high(4*b*b/(1+d)**2)
        else:
            a,b=low(a*a/(1-(a-1)**2/2)),high(b*b/(1-(b-1)**2/2))
    assert 0<b-a<Q(1,10**54)
    # a <= exp(16*x + F(x)) <= b
    return a,b

def compare(x,ratio,original):
    a,b=envelope(x,original)
    c,d=exp_bounds((16+ratio)*x)
    if b<c:return -1
    if a>d:return 1
    raise AssertionError('Enclosure not separated')

def check_root(ends,ratios,original):
    lo,hi=map(Q,ends)
    x=Q('0.01468')
    assert compare(lo,1,original)==-1 and compare(hi,1,original)==1
    assert hi-lo==Q(1,10**14)
    assert compare(x,Q(ratios[0]),original)==1 and compare(x,Q(ratios[1]),original)==-1
    assert compare(Q('0.014675'),1,original)==-1
    return dict(positive_fixed_point_bracket=ends,ratio_F_over_x_at_0p01468=ratios,
                factor_over_2m12=[float(lo*4096),float(hi*4096)],
                contracts_at_0p01468=compare(x,1,original)<0,
                contracts_at_0p014675=True)

def conservative():
    # These are the upward bounds in the independent Lean proof. They do
    # not need an accurate fixed-point calculation or the original map.
    x=Q('0.01468')
    cap=Q('0.014796')
    assert (1-x/16)**(-16)-1 <= cap
    a,d=cap,Q(0)
    N=10**9
    up=lambda f:Q(ceil(N*f),N)
    rows=[]
    for j in range(4):
        assert a*a < 2
        b=up(a*a/(2-a*a))
        d=up((1+d)**2*(1+b)-1)
        rows.append(dict(axis=j,first=float(a),second=float(b),accumulated=float(d)))
        a=up((1+a)**2*(1+b)-1)
    assert d==Q('0.014790644')<cap
    return dict(x_max=float(x),upper_first_input=float(cap),steps=rows,
                final_coefficient=float(d),ratio_coefficient_exact=str(d/cap))

def finite_checks():
    cases=[]
    for states in [(7,),(3,2),(10,3,0,0),(7,4,1),(4,4,4,1),(9,7,4,2,1)]:
        u,v,w=[sum(t**k for t in states) for k in (1,2,4)]
        gap=(u*u-v)**2-2*(v*v-w)
        assert gap>=0 and (gap==0)==(sum(t>0 for t in states)<=2)
        cases.append(dict(weights=states,gap=gap))
    return cases

if __name__=='__main__':
    text=SRC.read_text().splitlines()
    assert 'phi_sq_mp' in '\n'.join(text[828:837])
    assert 'mp.findroot' in text[851]
    assert 'delta_crit_4d' in text[899] and '[2.0, 3.0, 4.0, 4.5, 5.2]' in text[1539]
    data=dict(ym206_sha256=hashlib.sha256(SRC.read_bytes()).hexdigest(),
        original=check_root(['0.01467526304899','0.01467526304900'],
                            ['1.00036747216','1.00036747217'],True),
        pair_bound=check_root(['0.01469226812432','0.01469226812433'],
                              ['0.99905186278','0.99905186279'],False),
        four_axis_certificate=conservative(),controls=finite_checks())
    (HERE/'box.json').write_text(json.dumps(data,indent=2)+'\n')
    print(data['original'],data['pair_bound'],data['four_axis_certificate'])
