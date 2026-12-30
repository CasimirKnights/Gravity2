"""Reconstruct the operators and state tests in YM148/149/153/154 from the sign law.
Use signed constraints on each XOR diagonal for the full real centralizer.
Hardware inputs are local histograms and the gate counts only.
"""
from math import sqrt, pi
from itertools import combinations
from functools import reduce
import json
import numpy as np
from scipy.linalg import expm
from hardware import raw,unroll,bits,OUT,C,data
from structure import sign

def left(a,n):
    j=np.arange(n)
    L=np.zeros((n,n),dtype=np.int64)
    L[j^a,j]=[sign(a,int(k)) for k in j]
    return L

def commutant(n,gen):
    """All j -> j xor s diagonals are invariant systems of scalar equations.
    Every compatible connected component gives exactly one free real value."""
    basis=[]
    for s in range(n):
        seen=set()
        for start in range(n):
            if start in seen:continue
            v={start:1}
            queue=[start];ok=True
            while queue:
                m=queue.pop();seen.add(m)
                for a in gen:
                    t=a^m
                    w=v[m]*sign(a,m)*sign(a,m^s)
                    if t not in v:
                        v[t]=w
                        queue.append(t)
                    elif v[t]!=w:ok=False
            if ok:
                M=np.zeros((n,n),dtype=np.int64)
                for j,x in v.items():M[j^s,j]=x
                basis.append((s,M))
    return basis

def combine(*ops):
    return reduce(lambda x,y:x@y,ops)
def undo(F,B):
    return B.conj().T@F.conj().T@B@F
def z(n,mask):
    return np.diag([(-1)**bin(i&mask).count('1') for i in range(n)])
def x(n,mask):
    return np.eye(n)[:,np.arange(n)^mask]
def ret(U,psi):return float(abs(np.vdot(psi,U@psi))**2)
def calculate():
    dims={}
    for n in (16,32,64):
        dims[n]=len(commutant(n,range(1,9)))
    assert list(dims.values())==[1,4,16]
    F32=expm(pi/2*(left(7,32)@left(8,32)))
    B32=expm(pi/4*(left(8,32)@left(16,32)))
    p5=ret(undo(F32,B32),np.eye(32)[0])
    assert np.array_equal(undo(x(32,16),z(32,16)),-np.eye(32))
    assert np.array_equal(undo(x(64,48),z(64,48)),np.eye(64))
    L={a:left(a,64) for a in range(1,64)}
    ten=[1,2,3,4,5,6,7,8,16,32]
    B=commutant(64,ten)
    (_,I),(_,J1),(_,J2),(_,J3)=B
    assert all(np.array_equal(M@L[a],L[a]@M) for _,M in B for a in ten)
    G=combine(*(L[i] for i in range(1,9)))
    T=[G@L[16],G@L[32],L[16]@L[32]]
    gammas=[J1]+[t@J2 for t in T]
    om=combine(*gammas)
    K=[om@t for t in T]
    assert all(np.array_equal(k.T,k) and np.array_equal(k@k,I) for k in K)
    shifts=[s for s,M in B]
    b=lambda i,j:L[i]@L[j]
    g9=om@G
    so10=[b(i,j) for i,j in combinations(range(1,9),2)]+[L[i]@g9 for i in range(1,9)]+[L[i] for i in range(1,9)]+[g9]
    comm=max(int(np.max(abs(a@h-h@a))) for a in T+K for h in so10)
    assert comm==0 and np.array_equal(om@om,-I)
    vv=[gammas[i]@gammas[j] for i,j in combinations(range(4),2)]
    pair=[[int(np.trace(om.T@p@q))//64 for q in vv] for p in vv]
    # Joint spectral projectors: all T,Y pairs distinguish the eight species here.
    col=b(1,6)+b(2,5)
    W=b(7,8);D=om@G
    R=-b(1,6)+b(2,5)+b(3,4)
    Y=-om@(3*(W-D)+2*R)
    T3=3*om@(W+D)
    assert np.array_equal(T3@Y,Y@T3)
    yvals=[-8,-6,0,2,4,12]; tvals=[-6,0,6]
    def proj(op,vals,x):
        return combine(*[(op-y*I)/(x-y) for y in vals if y!=x])
    ranks={}
    for ty,y in [(6,2),(-6,2),(6,-6),(-6,-6),(0,-8),(0,4),(0,0),(0,12)]:
        A=proj(T3,tvals,ty)@proj(Y,yvals,y)
        assert np.max(abs(A@A-A))<1.e-12
        if (ty,y)==(6,2):P=A
        ranks[str((ty,y))]=round(float(A.trace()))
    u=[]
    for value in (1,-1):
        m=next(j for j in range(64) if np.linalg.norm(P[:,j])>.1 and
               value*P[:,j]@K[2]@P[:,j]>.9*np.linalg.norm(P[:,j])**2)
        u.append(P[:,m]/np.linalg.norm(P[:,m]))
    psi=(u[0]+u[1])/sqrt(2)
    B64=expm((-1j*pi/4)*K[2])
    force={'SU3':expm(.73/sqrt(2)*col),'SU2':expm(.81/sqrt(2)*D)@expm(.81/sqrt(2)*W),
           'U1':expm(.67/6*R)@expm(-.67/4*D)@expm(.67/4*W),'broken':expm(pi/2*L[16])}
    checks={name:dict(return_probability=ret(undo(op,B64),psi),
                      max_commutator_entry=float(np.max(abs(op@B64-B64@op))),
                      state_overlap_after_force=ret(op,psi)) for name,op in force.items()}
    Gs=[col/sqrt(2),(W+D)/sqrt(2),(3*(W-D)+2*R)/sqrt(30)]
    stress=[.34*float(-np.trace(g@g))/64 for g in Gs]
    return dict(C8_commutant_dims=dims,commuting_XOR_diagonals_for_ten=shifts,omega_shift=int(np.argmax(abs(om[:,0]))),
                pair=pair,all_270_commutators_max=comm,projector_ranks=ranks,
                K3_is_Z5Z4=bool(np.array_equal(K[2],z(64,48))),K3_is_negative_Z5Z4=bool(np.array_equal(K[2],-z(64,48))),
                omega_is_X5X4=bool(np.array_equal(x(64,48),om)),pauli_group_commutators=['-I','I'],
                test5=p5,test6=checks,stress_input=stress,spin_support=list(map(int,np.flatnonzero(abs(psi)>1e-10))))

def records():
    h=raw('ym153_raw_counts_rank3_hardened*json')
    c=unroll(h)
    czs=data(C,'ym153_hardened_ibm_live_rank_3_results.json')['results']['Rank3_CayleyDickson_Staircase_And_HC_Join']['cz_counts']
    out={}
    rng=np.random.default_rng(32064)
    for k in sorted(c):
        if not k.startswith('r3_int_'):continue
        names=[k,k.replace('_int_','_echo_')]
        shots=[bits(c[t]) for t in names]
        dim=len(next(iter(c[k])))
        zeros=[c[t]['0'*dim] for t in names]
        a,b=np.array(zeros)/shots
        u=2.**(-dim)
        gatecounts={czs[tag] for tag in h if tag.startswith(tuple(names))}
        assert len(gatecounts)==1
        draws=[]
        for t,n in zip(names,shots):
            r=np.zeros(20000)
            for label,zs in sorted(h.items()):
                if label.startswith(t+'__tw'):
                    n0=bits(zs);r+=rng.binomial(n0,zs.get('0'*dim,0)/n0,len(r))
            draws.append(r/n)
        ratio=(draws[0]-u)/np.maximum(.012,draws[1]-u)
        out[k[7:]]=dict(zeros=zeros,shots=shots,cz=gatecounts.pop(),prob=[a,b],twin=(a-u)/max(.012,b-u),
           unclipped_percentile_interval=np.quantile(ratio,[.025,.975]).tolist())
    return out

if __name__=='__main__':
    r=calculate()
    print({k:v for k,v in r.items() if k not in ('pair','projector_ranks')})
    r['records']=records()
    for k,v in r['records'].items(): print(k,v['cz'],v['zeros'],v['shots'],v['unclipped_percentile_interval'])
    (OUT/'spin.json').write_text(json.dumps(r,indent=2,allow_nan=False)+'\n')
