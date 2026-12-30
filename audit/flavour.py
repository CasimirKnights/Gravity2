"""D65, M112, M205 and M235. Compute the mass and mixing checks.
The running uses only four unchanged, hash-checked numerical functions from YM191.
C0 through C6, the error calculation, sensitivities and mixing are separate reconstructions.
"""
from __future__ import annotations
from types import SimpleNamespace
from typing import Any
import ast,hashlib,math,json
from math import sqrt,cos,sin,pi
import numpy as np
import sympy as sp
from scipy.integrate import quad, solve_ivp
from scipy.special import i0e,ive
from scipy.optimize import brentq
from model import OUT,ROOT,C0,P

D=ROOT/'python_algos/door1_horizon'
C=ROOT/'ym_closure_20261213'
MZ_GEV,V_EW_GEV,E_PLANCK_GEV=91.1876,246.22,1.220890e19
ABS_P0=abs(P)
RHO_STASIS=4*ABS_P0
MW_PDG,MH_PDG=80.3692,125.25
anchors={'t':168.26,'b':2.839,'tau':1.72856}
bt=SimpleNamespace(MASSES_MZ=anchors.copy())
PDG_PHYS={k:(m,) for k,m in zip(
    ['e_pole','mu_pole','tau_pole','u_2GeV','d_2GeV','s_2GeV','c_mc','b_mb','t_pole'],
    [.00051099895,.1056583755,1.77686,.00216,.00470,.0935,1.273,4.183,172.57])}
leptons=[PDG_PHYS[k][0] for k in list(PDG_PHYS)[:3]]
KOIDE_Q_OBS=sum(leptons)/sum(map(sqrt,leptons))**2

def two_loop_bij(n):
    return np.array([[199/50,27/10,44/5],[9/10,35/6,12],[11/10,9/2,-26]])+(
        n-1)*np.array([[9/50,9/10,0],[3/10,13/6,0],[0,0,0]])

def archived_running():
    f,=D.glob('ym191_*.py')
    source=f.read_bytes()
    assert hashlib.sha256(source).hexdigest()=='3025b8864e836fd14acd6cee647fda7b3b381e0ceb5456fd38926cff9bd16e45'
    keep={'D16','koide_q_from_masses','build_ym184_zero_input_gauge_background','evolve_9fermions_uv_to_physical'}
    t=ast.parse(source,filename=str(f))
    t.body=[p for p in t.body if isinstance(p,ast.FunctionDef) and p.name in keep]
    assert len(t.body)==4 and not any(isinstance(p,(ast.Import,ast.ImportFrom)) for p in ast.walk(t))
    env=globals().copy()
    exec(compile(t,str(f),'exec'),env)
    return env['build_ym184_zero_input_gauge_background'],env['evolve_9fermions_uv_to_physical']

def ratios(eta):
    # Lie exponential about the democratic axis by Rodrigues' formula.
    mu=1+sqrt(2)*np.cos(2/9-2*pi*np.arange(3)/3)
    ell=(mu[:-1]/mu[1:])**2
    w=np.array([1/256,1/16,1.])
    bb=np.sqrt((C0-w*P)/(C0+w*P))
    dress=(bb[1:]/bb[:-1])[::-1]
    u=np.array([256.,512.]); d=np.array([48.,64/3]); e=np.array([16.,192.])
    top_e=e*np.array([2*eta/(eta+1),(eta+1)/(5*eta-3)])
    top_d=d*np.array([2*eta/(3*eta-1),3*(3*eta-1)/(5*eta+1)])
    return [np.r_[u,d,e], np.r_[u*dress,d*dress,e*dress],
            np.r_[u*dress,top_d*dress,top_e*dress],np.r_[u*dress,d*dress,ell],
            np.r_[u*dress,np.array([32*sqrt(3),64/3])/dress,ell],
            np.r_[u*dress,top_d,ell],np.r_[u*dress,d*dress,ell*dress]]

def masses():
    build,evolve=archived_running()
    def calc(bg,e):
        yt,yb,ytau=bg['yuk3_M5'];ybt=(yb+ytau)*.5
        v=np.array([[y3/(i*j),y3/i,y3] for y3,(i,j) in zip((yt,ybt,ybt),e.reshape((3,2)))]).ravel()
        m=bg['M_5_GeV']
        res=evolve(m,bg['g_M5'],v,m,True,bg)
        y=res['masses_phys_GeV']
        err={k:100*(y[k]/t[0]-1) for k,t in PDG_PHYS.items()}
        rms=lambda v:sqrt(sum(x*x for x in v)/len(v))
        return dict(ratios_M5=e.tolist(),at_Z=res['masses_MZ_GeV'],physical=y,err_pct=err,
                  rms_pct=rms(list(err.values())),
                  first_two_generations_rms_pct=rms([err[k] for k in err if k not in ('t_pole','b_mb','tau_pole')]))
    file,=C.glob('ym198*results.json')
    d=json.loads(file.read_text())
    spec,=[v for k,v in d.items() if k.startswith('test_2_4C')]
    models=spec['models_comparison']
    bg=build()
    eta='eta_top_H10_vs_H126_MU_to_M5'
    rows={}
    for j,r in enumerate(ratios(bg[eta])):
        key='C'+str(j)
        row=calc(bg,r)
        target,=[v for k,v in models.items() if k.startswith(key+'_')]
        assert row['physical']==target['masses_phys_GeV'],key
        delta={k:v-target['masses_MZ_GeV'][k] for k,v in row['at_Z'].items()}
        # The reconstructed gauge matrix is grouped differently. Track the
        # last digits at MZ separately from the printed physical-scale masses.
        row['MZ_recomputed_minus_archive_GeV']=delta
        assert all(v==0 for k,v in delta.items() if k!='t')
        assert abs(delta['t']/row['at_Z']['t'])<1.e-9
        assert abs(row['rms_pct']-target['rms_9_masses_pct'])<.00051
        rows[key]=row
    slopes={}
    for leg,val in anchors.items():
        y=[]
        for sign in (-1,1):
            bt.MASSES_MZ[leg]=val*math.exp(sign*.001)
            u=build()
            y.append(calc(u,ratios(u[eta])[5])['physical'])
        bt.MASSES_MZ[leg]=val
        slopes[leg]={k:math.log(y[1][k]/y[0][k])/.002 for k in y[0]}
    return dict(models=rows,inputs_MZ_GeV=anchors,M5_GeV=bg['M_5_GeV'],eta=bg[eta],C5_log_derivatives=slopes,
                archived_masses_checked=7*9*2)

def pmns():
    # Exact doublet compression with the printed axes and the column convention in YM207.
    v1=sp.Matrix([2,-1,-1])/sp.sqrt(6)
    va=sp.Matrix([0,1,-1])/sp.sqrt(2)
    V=sp.Matrix.hstack(v1,va)
    Z=sp.diag(-679,121,545)/729
    K=sp.simplify(V.T*Z*V)
    tan=sp.simplify(2*K[0,1]/(K[0,0]-K[1,1]))
    assert tan==-53*sp.sqrt(3)/253
    alpha=math.atan(float(tan))*.5
    v=np.array(V,dtype=float)
    d=np.ones(3)/sqrt(3)
    nu=np.column_stack([cos(alpha)*v[:,0]+sin(alpha)*v[:,1],d,-sin(alpha)*v[:,0]+cos(alpha)*v[:,1]])
    assert abs((nu.T@np.array(Z,dtype=float)@nu)[0,2])<1e-14
    def lepton(z0=3072,z1=16,v12=1j):
        w=np.diag([1/sqrt(z0),1/sqrt(z1),1.])
        a=1j*np.exp(-2j*pi/3)/12
        E=w@np.array([[0,v12,a],[v12,-2/3+z1/z0,1/sqrt(3)],[a,1/sqrt(3),1-1/(3*z1)]])@w
        return np.linalg.eigh(E@E.conj().T)[1]
    g=lepton()
    def mixing(m):
        p=abs(m)**2
        return dict(sin2_13=p[0,2],sin2_12=p[0,1]/(1-p[0,2]),sin2_23=p[1,2]/(1-p[0,2]))
    full=g.conj().T@nu
    variants={k:mixing(u) for k,u in dict(bare=nu,YM207=full,opposite_doublet=full[:,[2,1,0]],
            uniform_column=full[:,[0,2,1]],real_v12=lepton(v12=1).conj().T@nu,
            YM198_C5_lepton_ratios=lepton(np.prod(ratios(1)[5][4:]),ratios(1)[5][4]).conj().T@nu,
            aligned=np.eye(3)).items()}
    # For fixed left and right unitary matrices the singular values are free.
    # Conversely, U_e=I or U_e=U_nu is compatible with the same three charged masses.
    for left in [np.eye(3),nu,g]:
        Y=left@np.diag(leptons)@left.T
        assert np.allclose(np.linalg.svd(Y,compute_uv=False),leptons[::-1])
    checks=[]
    for r in (13/439,.1,.5):
        M=nu@np.diag([1,1+r,2])@nu.T
        w,u=np.linalg.eigh(M)
        assert np.max(abs(abs(nu.T@u)-np.eye(3)))<1e-11
        checks.append((w[1]-w[0])/(w[2]-w[0]))
    return dict(K=str(K),tan2alpha=str(tan),omega=abs(2*alpha),variants=variants,
                independent_splitting_examples=checks,encoded_ratio=13/439)

if __name__=='__main__':
    a=pmns()
    print(a)
    b=masses()
    print([round(m['rms_pct'],4) for m in b['models'].values()])
    print(b['models']['C5']['first_two_generations_rms_pct'])
    print(b['C5_log_derivatives'])
    (OUT/'flavour.json').write_text(json.dumps(dict(mixing=a,masses=b),indent=2,allow_nan=False)+'\n')
