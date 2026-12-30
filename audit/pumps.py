"""M221 and D104. Number-preserving brightness accounting, independently of the hardware runner.
One 13-qubit island contributes a Y-control on a four-pump, three-drain circuit.
"""
from math import sqrt,sin,cos,pi,comb
import json
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.stats import binom
from hardware import C,OUT,data,raw,bits

def control(alpha,g,s):
    psi=np.zeros(64,complex)
    # Two Bell pairs and two plus states, with a known relative phase on qubit 0.
    for m in range(16):
        psi[m+((m&6)<<3)]=np.exp(1j*alpha*(m&1))/4
    def pauli(p):
        x=np.arange(64)
        t=np.ones(64,complex)
        for i,letter in p.items():
            if letter in 'XY':x^=1<<i
            if letter in 'YZ':t*=((-1)**((np.arange(64)>>i)&1))*(1j if letter=='Y' else 1)
        out=np.zeros_like(psi)
        out[x]=psi*t
        return out
    def turn(a,p):
        nonlocal psi
        psi=cos(a)*psi-1j*sin(a)*pauli(p)
    for i,j in ((1,-1),(2,1)):turn(j*pi/12,{i:'X'})
    for q in 'YZ':turn(s*pi/4,{0:q,1:q})
    for i in (1,2):turn(s*pi/6,{i:'X'})
    turn(s*pi/4,{0:'Y',2:'Y'})
    for i in range(3):turn(-g,{i:'Z',i+3:'Z'})
    for q in 'XZ':turn(-s*pi/4,{3:q,5:q})
    turn(s*pi/6,{3:'X'})
    turn(-s*pi/8,{3:'Z'})
    for i in (4,5):turn(s*pi/4,{i:'X'})
    for a,l in [(-s*pi/4,'X'),(s*pi/2,'Z'),(s*pi/4,'Y')]:turn(a,{3:l,4:l})
    turn(s*pi/12,{3:'X'})
    assert abs(np.vdot(psi,psi)-1)<1e-13
    return float(np.vdot(psi,pauli({3:'Y'})).real)

def network(scale):
    # Column m is the output when the pumps start in configuration m.
    U=np.eye(128,16,dtype=complex)
    def hop(a,b,t,bright=False):
        u=np.array([i for i in range(128) if (i>>a)&1 and not (i>>b)&1])
        v=u^(1<<a)^(1<<b)
        r,h=cos(scale*t),sin(scale*t)
        U[u],U[v]=((r*U[u]-h*U[v],h*U[u]+r*U[v]) if bright else
                   (r*U[u]-1j*h*U[v],-1j*h*U[u]+r*U[v]))
    for i,j in [(3,0),(2,1),(3,2)]:hop(i,j,pi/4,True)
    for j in range(3):hop(j,4+j,pi/2)
    hop(4,6,0.6154797086703873)
    hop(5,6,pi/5.2)
    occ=((np.arange(128)[:,None]>>np.arange(7))&1)
    N=occ.sum(axis=1)
    assert np.max(abs(U.conj().T@U-np.eye(16)))<1e-14
    assert np.max(abs(N[:,None]*U-U*N[None,:16]))==0
    return U,occ

def exact(eta):
    # With the full swaps, the total in the first three pump sites before
    # swapping is the total that reaches drains. Final two hops preserve it.
    v=sp.Matrix([sp.Rational(eta**bin(i&10).count('1'),4) for i in range(16)])
    for a,b in [(3,0),(2,1),(3,2)]:
        for u in range(16):
            if (u>>a)&1 and not (u>>b)&1:
                w=u^(1<<a)^(1<<b)
                v[u],v[w]=(v[u]-v[w])/sp.sqrt(2),(v[u]+v[w])/sp.sqrt(2)
    z=sp.simplify(sum(bin(i&7).count('1')*a**2 for i,a in enumerate(v)))
    return str(z/3)

def bound():
    # In excitation sector k, outputs with j excited drains have multiplicity
    # choose(3,j)*choose(4,k-j). Sum the top eigenvalues for each input rank.
    maximum=[]
    for k in range(5):
        d=comb(4,k)
        multiplicities=[comb(3,j)*comb(4,k-j) if k>=j else 0 for j in range(4)]
        spectrum=sorted([j for j,r in enumerate(multiplicities) for _ in range(r)],reverse=True)
        assert len(spectrum)==comb(7,k)
        maximum.append(dict(k=k,rank_mixed=d,max_trace=sum(spectrum[:d]),max_pure_weighted=d*spectrum[0]))
    def mean(label):return str(Fraction(sum(r[label] for r in maximum),48))
    return dict(sectors=maximum,mixed=mean('max_trace'),pure=mean('max_pure_weighted'))

def compute():
    b=bound()
    out=dict(bound=b,positive=exact(1),negative=exact(-1),modes={})
    assert b['mixed']=='1/2' and b['pure']=='31/48'
    assert (out['positive'],out['negative'])==('5/8','3/8')
    states=[(pi/2,pi/4,1,1),(-pi/2,pi/4,1,1),(pi/2,-pi/4,1,1),
            (pi/2,0,1,1),(pi/2,pi/4,0,1),(pi/2,pi/4,1,9/16)]
    ref=data(C,'ym175_wormhole*ibm_live*results.json')['exact_truth']
    counts=raw('ym175_raw_counts*.json')
    for j,((a,g,s,f),label) in enumerate(zip(states,sorted(ref)),1):
        assert label.startswith('R%d_'%j)
        Y=control(a,g,s)
        U,occ=network(f)
        P=abs(U)**2
        dephased=(P@np.ones(16)/16)@occ
        plus=abs(U@np.full(16,.25))**2
        minus=abs(U@np.array([(-1)**bin(i&10).count('1')*.25 for i in range(16)]))**2
        z=(.5*(1+Y)*plus+.5*(1-Y)*minus)@occ
        assert abs(z.sum()-2)<1e-12 and abs(dephased.sum()-2)<1e-12
        if f==1:assert abs(z[4:].mean()-.5-Y/8)<1e-12
        ref0=ref[label]
        assert abs(Y-ref0['wormhole_mouth_Y_exact'])<5.1e-7
        assert max(abs(z[4:]-ref0['drains_6_brightness_exact'][:3]))<5.1e-7
        h=counts[label+'__B0_Z_ALL']
        n=bits(h); w=np.array(list(h.values()))
        def sample(pins):
            return np.array([[int(i[-1-q]) for q in pins] for i in h])
        P=sample([6,7,8,9,19,20,21,22])
        D=sample([10,11,12,23,24,25])
        total=P.sum(axis=1)+D.sum(axis=1)
        def estimate(x):
            u=(w@x)/n
            return dict(mean=u,se=sqrt(w@(x-u)**2/(n*(n-1))))
        successes=w@D
        out['modes'][label[:2]]=dict(y=Y,ideal_pump_and_drain=z.tolist(),mean_drain=z[4:].mean(),
             mean_drain_dephased=dephased[4:].mean(),raw_drain=estimate(D.mean(axis=1)),
             raw_total=estimate(total),per_drain_successes=successes.tolist(),n=n,
             max_one_sided_binomial_p=float(binom.sf(min(successes)-1,n,.5)),
             joint_six_count=int(w@(D.sum(axis=1)==6)))
    return out

if __name__=='__main__':
    q=compute()
    (OUT/'pumps.json').write_text(json.dumps(q,indent=2,allow_nan=False)+'\n')
    for k,d in q['modes'].items():
        print(k,*[round(d[v],6) for v in ('y','mean_drain','mean_drain_dephased')],d['raw_total'],
              d['max_one_sided_binomial_p'])
