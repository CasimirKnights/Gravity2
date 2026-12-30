"""M162-174 and D35-41. Frame-independent obstruction to a real continuation
of the *whole covariance* by the proposed Wick congruence. Work exactly on
the stored binary64 entries, before and after taking the 24-chain mean.
"""
from pathlib import Path
import json
from math import sqrt
import numpy as np
from selection import CHAINS, J, H, W, Wi, stats, transpose, mag, HERE, pairs

def exact_scaled(x):
    assert x.dtype==np.float64 and np.isfinite(x).all() and np.array_equal(x,transpose(x))
    # Every nonzero float is an integer times 2^(exponent-53).
    shift=max(0,53-int(np.frexp(x[x!=0])[1].min()))
    scaled=np.ldexp(x,shift)
    assert np.isfinite(scaled).all() and (scaled==np.trunc(scaled)).all()
    return shift,np.frompyfunc(int,1,1)(scaled)

def tr(A):
    return A.trace(axis1=-2,axis2=-1)

def cubic(C):
    # Return integer traces of A=CJ and B=6A-tr(A) I.
    assert C.dtype==object
    A=C@J.astype(object)
    t=tr(A)
    B=6*A-t[...,None,None]*np.eye(6,dtype=int)
    square=B@B
    return t,tr(square),np.sum(square*transpose(B),axis=(-2,-1))

def summary(C):
    t,q,r=cubic(C.reshape(-1,6,6))
    assert all(v>0 and type(v) is int for v in q)
    assert all(type(v) is int for v in r)
    # Integer certificate for |tr B^3|/(tr B^2)^(3/2) > 0.0449
    above=sum(10**8*y*y>449**2*x**3 for x,y in zip(q,r))
    ratio=np.array([float(b*b/(a**3))**.5 for a,b in zip(q,r)])
    return dict(n=len(q),trace_positive=int(np.count_nonzero(t>0)),
            centered_cubic_positive=int(np.count_nonzero(r>0)),
            centered_cubic_zero=int(np.count_nonzero(r==0)),above_0449=above,
            abs_normalized_cubic=stats(ratio))

def control(C):
    P=np.array([[1,2,0,0],[0,1,3,0],[0,0,1,0],[0,0,0,1]],dtype=object)
    U=np.array([[P[i,k]*P[j,l]-P[j,k]*P[i,l] for k,l in pairs] for i,j in pairs],dtype=object)
    assert np.array_equal(U.T@J@U,J)
    A=C.copy(); A[:,:3,3:]=0;A[:,3:,:3]=0
    assert np.all(cubic(U@(A+41*J)@U.T)[2]==0)
    base=cubic(C)
    transformed=cubic(U@(C+41*J)@U.T)
    assert all(np.array_equal(base[k],transformed[k]) for k in (1,2))
    return True

def flatten(C):
    f=H(C)
    d,Q=np.linalg.eigh(f)
    T=(Q*np.sqrt(d)[:,None,:])@transpose(Q)
    Tinv=np.linalg.inv(T)
    h=Tinv@f@transpose(Tinv)
    cp=T@C@transpose(T)
    hl=W@h@W
    cl=Wi@cp@Wi
    return dict(orthogonal_for_J_max_error=float(mag(T@J@T-J).max()),
        local_flattened_metric_max_error=float(mag(hl-W@W).max()),
        local_continued_covariance_imag_fraction=stats(mag(cl.imag)/mag(cl)),
        continued_balance_max_relative=float((mag(hl@cl@hl+J@cl@J)/mag(cl)).max()))

def main():
    a=[]
    for f in sorted(CHAINS.glob('chain_*.npz')):
        with np.load(f,allow_pickle=False) as r:a.append(r['mean_cores'])
    X=np.stack(a).reshape(len(a),-1,6,6)
    assert X.shape==(24,1575,6,6)
    shift,A=exact_scaled(X)
    total=A.sum(axis=0)
    d=dict(binary_scale_exponent=shift,mean_divisor=len(a)*2**shift,mean=summary(total),
           each_chain=summary(A),leave_one_out=summary(total[None,:,:,:]-A),
           zero_mixed_and_shear_controls=control(total),metric_only=flatten(X.mean(axis=0)))
    shift2,B=exact_scaled(X.mean(axis=0))
    d['floating_average_binary_scale_exponent']=shift2
    d['as_rounded_mean']=summary(B)
    for m in ['mean','as_rounded_mean']:
        assert d[m]['centered_cubic_positive']==d[m]['above_0449']==1575
    print(d)
    (HERE/'frame_test.json').write_text(json.dumps(d,indent=2,allow_nan=False)+'\n')
if __name__=='__main__':main()
