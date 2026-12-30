"""YM209 part C. Bound all independent permutations of the four lists of
measured batches. Once batches have been formed, the bounds use integers
and fractions only. Float eigensolvers propose interval endpoints, followed
by an integer sign test. No new acquisition order or hardware data assumed.
"""
from fractions import Fraction as F
import json, math
import numpy as np
from clock import SEED, TAGS, OUT, rebin, record

DEN=10**10
def brackets():
    # The even block of twice x^2 has diagonal 4i+1 and squared link
    # (2i+1)(2i+2). Twice p^2 is similar via alternating signs.
    def char(k):
        a,b=1,DEN-2*k
        for j in range(1,8):
            a,b=b,((4*j+1)*DEN-2*k)*b-(2*j-1)*(2*j)*DEN**2*a
        return b
    a=np.diag(np.sqrt(np.arange(1,16)),1)
    X=(a+a.T)/np.sqrt(2.)
    proposal=np.linalg.eigvalsh((X@X)[::2,::2])
    pairs=[]
    for z in proposal:
        k=int(DEN*z)
        assert char(k)*char(k+1)<0 and k>0
        if pairs:assert k>pairs[-1][1]
        pairs.append((k,k+1))
    assert len(pairs)==8
    return pairs

def readout(counts):
    mats=[]
    for j in range(6):
        bit=(np.arange(64)>>j)&1
        c0,c1=(counts['partC_ro_all'+str(i)] for i in range(2))
        d=int(c0.sum())
        assert d==int(c1.sum())
        a,b=int(c0@bit),int(c1@bit)
        assert b>a
        mats.append((np.array([[b,b-d],[-a,d-a]],dtype=object),b-a))
    return [(np.kron(mats[j+2][0],np.kron(mats[j+1][0],mats[j][0])),
            mats[j][1]*mats[j+1][1]*mats[j+2][1]) for j in [0,3]]

def moment(hist,M,den,pairs):
    tot=int(sum(hist))
    assert tot==128
    transformed=M@np.array(hist,dtype=object)
    weights=[min(tot*den,max(0,int(p))) for p in transformed]
    n=sum(weights)
    assert n*10**12>tot*den
    return [F(sum(w*r[j] for w,r in zip(weights,pairs)),n) for j in (0,1)]

def draw(rng,counts,tag,q,inv,pairs,reverse=None):
    label='partC_'+tag+'_'+q
    if reverse is None:
        deck=np.repeat(np.arange(64),counts[label])
        rng.shuffle(deck)
    else:
        order=sorted(range(64),key=lambda k:(3*(k%8)+2*(k//8),k),reverse=reverse)
        deck=np.repeat(order,counts[label][order])
        assert np.array_equal(np.bincount(deck,minlength=64),counts[label])
    out=[]
    for block in deck.reshape(64,128):
        H=np.bincount(block,minlength=64).reshape(8,8)
        t=moment(H.sum(axis=0),*inv[0],pairs)
        d=moment(H.sum(axis=1),*inv[1],pairs)
        lo,hi=((3*u+2*v)/5 for u,v in zip(t,d))
        interval=(math.floor(lo),math.ceil(hi))
        assert interval[0]*10**6>DEN and 1<=interval[1]-interval[0]<=2
        out.append(interval)
    return out

def regroup_vacuum(c,inv,pairs):
    def take(q,reverse):return draw(None,c,TAGS[1],q,inv,pairs,reverse=reverse)
    X,P,Z,Q=take('x',False),take('p',True),take('x',True),take('p',False)
    lower=upper=F(1)
    record=[]
    for x,p,z,q in list(zip(X,P,Z,Q))[:3]:
        lo=F(root_down(p[0]*z[0],x[1]*q[1],2),DEN)
        hi=F(1+root_down(p[1]*z[1],x[0]*q[0],2),DEN)
        lower*=(1+lo)/5
        upper=1+(1+hi)*(upper+F(1,2))/5
        record.append(dict(s_low=float(lo),s_high=float(hi),U_low=float(lower),U_high=float(upper)))
    assert record[1]['U_high']<256 and record[2]['U_low']>426
    return record

def root_down(num,den,power):
    # Floor of DEN times a positive rational raised to 1/power.
    value=num*DEN**power//den
    if power==2:return math.isqrt(value)
    lo=0; hi=DEN
    while hi**power<=value:hi*=2
    while hi>lo+1:
        mid=(lo+hi)//2
        if mid**power<=value:lo=mid
        else:hi=mid
    return lo

def lower_bound(X,P,Z,Q):
    # s^2=P Z/(X Q). For any t input factors, lower-bound the
    # product by choosing the t smallest factors in each list.
    n=d=1
    out=[]
    for t,((p,_),(z,_),(_,x),(_,q)) in enumerate(zip(sorted(P),sorted(Z),
            sorted(X,key=lambda p:-p[1]),sorted(Q,key=lambda p:-p[1])),1):
        n*=p*z
        d*=x*q
        g=F(root_down(n,d,2*t),DEN)
        assert g**(2*t)<=F(n,d)
        u=((1+g)/5)**t
        out.append((g,u))
    return out

def upper_bound(X,P,Z,Q):
    # Pair all upper factors in decreasing order, then bound the suffix
    # products of each possible history via weak majorization of log s.
    v=F(3,2)
    prod=F(1)
    out=[]
    for (_,p),(_,z),(x,_),(q,_) in zip(sorted(P,key=lambda p:-p[1]),sorted(Z,key=lambda p:-p[1]),
                                        sorted(X),sorted(Q)):
        top=F(1+root_down(p*z,x*q,2),DEN)
        assert top**2>F(p*z,x*q)
        prod*=(1+top)/5
        v+=F(3,2)*prod
        out.append(v-F(1,2))
    return out

def bound(X,P,Z,Q,expected):
    # Independent float implementation is checked against all paired input brackets.
    for x,p,z,q,r in zip(X,P,Z,Q,expected):
        ss=math.exp(4*r)
        assert (p[0]*z[0])/(x[1]*q[1])<=ss<=(p[1]*z[1])/(x[0]*q[0])
    upper=upper_bound(X,P,Z,Q)
    lower=lower_bound(X,P,Z,Q)
    hit_earliest=next((t for t,r in enumerate(upper,1) if r>256),None)
    hit_by=next((t for t,(_,l) in enumerate(lower,1) if l>256),None)
    g,l=lower[-1]
    def root(v,up):
        return (root_down(v.numerator,v.denominator,2)+int(up))/DEN
    assert all(a<=b for (_,a),b in zip(lower,upper))
    return dict(geometric_mean_s_lower=float(g),N64_lower=root(l,False),all_steps_upper=root(upper[-1],True),
        crossing_no_earlier_than=hit_earliest,crossing_by=hit_by,
        max_prefix_clock_upper=[root(u,True) for u in upper],
        prefix_clock_lower=[root(l,False) for _,l in lower],X=X,P=P)

def main():
    c=record()
    rng=np.random.default_rng(SEED)
    inv=readout(c)
    pairs=brackets()
    def lists(label):return [draw(rng,c,label,q,inv,pairs) for q in ('x','p')]
    Z,Q=lists(TAGS[1])
    out=dict(denominator=DEN,seed=SEED,eigenvalue_numerators=pairs,empty_X=Z,empty_P=Q,settings={})
    out['same_vacuum_counts_regrouped']=regroup_vacuum(c,inv,pairs)
    for tag,schedule in zip(TAGS,rebin(c,SEED)):
        r=bound(*lists(tag),Z,Q,schedule)
        print(tag,*(r[k] for k in tuple(r)[:5]))
        out['settings'][tag]=r
    (OUT/'batch_order.json').write_text(json.dumps(out,indent=1,allow_nan=False)+'\n')
if __name__=='__main__':main()
