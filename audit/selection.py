"""Selection in Euclidean and signed variables, including the original mixed blocks.
Read mean_cores only, with no pickle, and perform an exact horizon check.
"""
from pathlib import Path
from itertools import combinations,permutations
from math import sqrt
import hashlib,json
import numpy as np
import sympy as sp
from scipy.linalg import sqrtm
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
CHAINS=ROOT/'python_algos/sedenion_sm/cache_kernels/native_chains/settle/round_4/measure'
pairs=list(combinations(range(4),2))
def wedge(i,j):
    v=(*i,*j)
    if len(set(v))<4:return 0
    return (-1)**sum(a>b for k,a in enumerate(v) for b in v[k+1:])
J=np.array([[wedge(i,j) for j in pairs] for i in pairs])
W=np.diag([1j]*3+[1]*3); Wi=W.conj()
mag=lambda a:np.linalg.norm(a,axis=(-2,-1))
def transpose(a):
    return np.swapaxes(a,-2,-1)

def H(C):
    # Use a triangular factorization. No iteration of the author's matrix sign algorithm.
    L=np.linalg.cholesky(C)
    D,V=np.linalg.eigh(transpose(L)@J@L)
    B=np.linalg.solve(transpose(L),V)
    return (B*np.abs(D)[...,None,:])@transpose(B)

def stats(x):
    return dict(zip(('min','p10','median','p90','max'),np.quantile(x,[0,.1,.5,.9,1]).tolist()))

def diagnose(C):
    h=H(C)
    CL=Wi@C@Wi
    HL=W@h@W
    eig=np.linalg.eigvalsh(C)
    sh=.25*eig[:,0]
    seed=np.random.default_rng(4621)
    v=seed.normal(size=C.shape)
    v+=transpose(v);v/=mag(v)[:,None,None]
    dt=(eig[:,0]*.0001)[:,None,None]
    scale6=lambda X:np.trace(H(X)@X,axis1=1,axis2=2)
    fd=(scale6(C+dt*v)-scale6(C-dt*v))/(2*dt[:,0,0])
    direct=np.sum(h*v,axis=(1,2))
    ctr=C.copy()
    ctr[:,:3,3:]=0.;ctr[:,3:,:3]=0.
    alt=Wi@ctr@Wi
    ha=W@H(ctr)@W
    return dict(n=len(h),min_eigenvalue_C=float(eig.min()),frobenius=dict(
      one_cross_block_ratio=stats(mag(C[:,:3,3:])/mag(C)),wick_C_imag_ratio=stats(mag(CL.imag)/mag(CL)),
      wick_H_imag_ratio=stats(mag(HL.imag)/mag(HL)),wick_H_imag_above_1e_minus_9=int(np.sum(mag(HL.imag)/mag(HL)>1.e-9)),
      altered_zero_cross_control_H_imag_ratio=stats(mag(ha.imag)/mag(ha))),
      max_residual=dict(balance_relative=float((mag(h@C@h-J@C@J)/mag(C)).max()),
      constraint=float(mag(h@J@h-J).max()),determinant=float(abs(np.linalg.det(h)-1).max()),
      shift_H=float(mag(H(C+sh[:,None,None]*J)-h).max()),derivative6=float(abs(direct-fd).max()),
      wick_relative=float((mag(HL@CL@HL+J@CL@J)/mag(CL)).max()),
      altered_control_balance_relative=float((mag(ha@alt@ha+J@alt@J)/mag(alt)).max())))

def native():
    hashes={}; arrays=[]
    for f in sorted(CHAINS.glob('chain_*.npz')):
        with np.load(f,allow_pickle=False) as d:
            x=d['mean_cores']
            hashes[f.stem]=hashlib.sha256(x.tobytes(order='C')).hexdigest()
            arrays.append(x)
    data=np.array(arrays)
    C=data.mean(axis=0).reshape(-1,6,6)
    assert np.allclose(C,transpose(C),atol=1.e-13)
    a=diagnose(C)
    loo=[]
    for row in data:
        other=(C*len(data)-row.reshape(C.shape))/(len(data)-1)
        hl=W@H(other)@W
        loo.append(np.median(mag(hl.imag)/mag(hl)))
    return dict(shape=list(data.shape),mean_cores_sha256=hashes,average=a,
                leave_one_chain_out_median_imag_H=stats(loo))

def signed():
    rng=np.random.default_rng(527)
    # Signed test inputs obtained by symmetric perturbations of the signed vacuum.
    r=[]
    for _ in range(100):
        X=rng.normal(size=(6,6))
        C=np.diag([-1]*3+[1]*3)+.07*(X+X.T)
        A=C@J
        margin=np.min(abs(np.linalg.eigvals(A).imag))
        assert margin>1.e-3
        G=J@sqrtm(-A@A)@np.linalg.inv(A)
        r.append([margin,mag(G.imag),mag(G-G.T),mag(G@J@G+J),mag(G@C@G+J@C@J),
                  np.min(np.linalg.eigvals(G@C).real)])
    return dict(cases=len(r),min_imag_CJ=float(np.min(np.array(r)[:,0])),
           min_real_HC=float(np.min(np.array(r)[:,-1])),
           max_residuals=dict(zip(['imag_H','symmetry','constraint','balance'],np.max(np.array(r)[:,1:-1],axis=0).tolist())))

def horizon():
    f,s=sp.symbols('f s',positive=True)
    def comp(g):
        return sp.Matrix([[g[i,k]*g[j,l]-g[i,l]*g[j,k] for k,l in pairs] for i,j in pairs])
    j=sp.Matrix(J)
    g=sp.eye(4)
    g[0,0]=-f;g[0,1]=g[1,0]=1;g[1,1]=0
    h=comp(g.inv());c=s*comp(g)
    assert g.det()==-1 and g.inv()[1,1]==f and h*c==s*sp.eye(6)
    assert h*j*h==-j and (h*c*h+j*c*j).applyfunc(sp.simplify)==sp.zeros(6)
    assert sp.simplify(c.det()+s**6)==0 and c.subs(f,0).rank()==6
    # Ingoing chart and static chart are related off the horizon by dv=dt+dr/f.
    P=sp.eye(4);P[0,1]=1/f
    assert P.T*g*P==sp.diag(-f,1/f,1,1)
    static_e=s*comp(sp.diag(f,1/f,1,1))
    frozen_e=s*comp(sp.diag(f,1,1,1))
    assert static_e.det()==s**6 and frozen_e.det()==s**6*f**3
    return dict(signed_g_det=str(g.det()),inverse_rr=str(g.inv()[1,1]),
      signed_covariance_det=str(c.det()),rank_on_horizon=c.subs(f,0).rank(),
      static_positive_covariance_det=str(static_e.det()),frozen_spatial_det=str(frozen_e.det()),
      signed_H_at_f_zero=h.subs(f,0).tolist(),signed_C_over_s_at_f_zero=(c/s).subs(f,0).tolist(),
      signed_constraint_exact=True,signed_balance_exact=True)

if __name__=='__main__':
    out=dict(native=native(),real_inputs=signed(),horizon=horizon())
    print(out['native']['shape'],out['native']['average']['frobenius'])
    print(out['native']['leave_one_chain_out_median_imag_H'],out['native']['average']['max_residual'])
    print(out['real_inputs'])
    (HERE/'selection.json').write_text(json.dumps(out,indent=2,allow_nan=False,default=int)+'\n')
