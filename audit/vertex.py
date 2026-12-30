"""Re-run the three YM192 computational functions and inspect intermediate matrices.
Only the four hash-matched sources listed here supply executable definitions.
Exclude entry points, device runners, owner output paths and sys.path edits.
Evaluate the V1 corrected scalar determinant independently near machine precision.
"""
from __future__ import annotations
import os
for var in ('OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS','OPENBLAS_NUM_THREADS'):
    os.environ.setdefault(var,'2')
import ast, hashlib, json, math, sqlite3, sys, time, itertools
from fractions import Fraction
from pathlib import Path
from types import SimpleNamespace as NS
import numpy as np
import scipy
import scipy.sparse as sps
from scipy.integrate import quad
from scipy.linalg import cho_factor, cho_solve, eigh, expm, solve_triangular
from scipy.optimize import brentq, minimize as scipy_minimize
from scipy.sparse.linalg import splu
from scipy.special import i0e
import sympy as _OPTIONAL_SYMPY
from model import KAPPA,M0

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
SM=ROOT/'python_algos/sedenion_sm'
D=ROOT/'python_algos/door1_horizon'
XI_SQLITE=SM/'cache_kernels/xi_network/xi_network.sqlite'
PHI=(1.+math.sqrt(5.))/2
INV_PHI=PHI-1.
PHI_CONJ=1.-PHI
_COXETER_GROUPS_CACHE=None
ym156=NS(A2G_AT_4=4*KAPPA,NSTAR_NAIVE=2*M0/KAPPA)
def definitions(path,digest,names=None,upto=2222):
    data=path.read_bytes()
    if hashlib.sha256(data).hexdigest()!=digest:
        raise ValueError('Reinspect changed source before execution: '+path.name)
    if '--extend' in sys.argv and path.name.startswith('ym192'):
        # Only for the explicitly separate sensitivity run. Four additional
        # frequencies allow a slope test for the directly relaxed spin-0 block.
        old=b'for k_mag in (0.16, 0.32):'
        assert data.count(old)==1
        data=data.replace(old,b'for k_mag in (0.16, 0.32, 0.08, 0.24, 0.40, 0.48):')
    if '--half' in sys.argv and path.name.startswith('ym192'):
        assert '--extend' in sys.argv and data.count(b'eps_d1 = 1.5e-4')==1
        data=data.replace(b'eps_d1 = 1.5e-4',b'eps_d1 = 7.5e-5')
    tree=ast.parse(data,filename=str(path))
    tree.body=[r for r in tree.body if isinstance(r,(ast.ClassDef,ast.FunctionDef)) and
               r.lineno <= upto and r.name!='main' and (names is None or r.name in names)]
    namespace=globals().copy()
    exec(compile(tree,str(path),'exec'),namespace)
    return NS(**{r.name:namespace[r.name] for r in tree.body})

def inputs():
    global ym186,ccr,reg_univ
    ccr=definitions(SM/'cell_complex_regulator.py','87275f21a1348a384636dbc9f380f2aa1f172e149d4214503d72548d3658a3cc',{'cochain_maps'})
    reg_univ=definitions(SM/'regulator_universality.py','29c90c04cd7f5e64ca163a0e4adb061d0004d87e5a2ff64355a221143037acd6',{'weights'})
    ym186=definitions(next(D.glob('ym186_*.py')),'c9b23d522c0e6d35830c64794847704d561e624ee7bb5e0c2bed505317dcb8a5',upto=1364)
    return definitions(next(D.glob('ym192_*.py')),'6581d6ae8422eede853ce48ef8826b63797a5210d1f5c1e9dfd299e2e8470409')

solutions=[]
phases=[]
basis={}
def minimize(*args,**kwargs):
    out=scipy_minimize(*args,**kwargs)
    val,grad=args[0](out.x)
    out['rechecked']=float(val)
    out['grad_at_return']=float(np.max(abs(grad)))
    solutions.append(out)
    print('L-BFGS-B',out.success,out.nit,out.fun,flush=True)
    return out

def trace(frame,event,value):
    # At returns only, keep computed quadratic forms. No changes to the calculation.
    if event!='call': return
    name=frame.f_code.co_name
    if name not in ('compute_phase_schur_geodesic','run_test_4c_variational_vertex_relaxation'):return
    frame.f_trace_lines=False
    def finish(f,ev,x):
        if ev=='return':
            if name=='compute_phase_schur_geodesic' and x is not None:phases.append(x)
            elif name.startswith('run_test_4c'):
                for k in ('k_unit','e1','Q0_pinned','interior_idx','outer_idx','eps_finite','k_lbfgs','s1_out'):
                    if k in f.f_locals:basis[k]=f.f_locals[k]
        return finish
    return finish

def log1pmx(x):
    y=np.log1p(x)-x
    small=abs(x)<1.e-3
    z=x[small]
    y[small]=sum(((-1.)**(k-1)/k)*z**k for k in range(2,10))
    return y

def pullback(g):
    """Evaluate the graph scalar objective by first removing its linear part algebraically.
    With delta = L^2/L0^2-1, the new conductance is w/(1+delta).
    Eigenvalues below are for the change whitened by the undeformed graph operator.
    """
    a=basis['eps_finite']/math.sqrt(2)
    n=basis['k_unit']; e=basis['e1']; k=basis['k_lbfgs']
    x=g.X0; i,j=g.ei,g.ej
    d=g.d0
    w=np.exp(-1.5*g.l0_sq/g.l0_sq.mean())
    K=(d.T@sps.diags(w)@d).toarray()+g.m_ir**2*np.eye(g.V)
    L=np.linalg.cholesky(K)
    U=solve_triangular(L,np.eye(len(K)),lower=True)
    b=np.sum((U[:,i]-U[:,j])**2,axis=0)
    def score(dist):
        delta=(dist-g.l0_sq)/g.l0_sq
        change=(d.T@sps.diags(-w*delta/(1+delta))@d).toarray()
        Z=U@change@U.T
        eig=np.linalg.eigvalsh((Z+Z.T)/2)
        val=.5*(log1pmx(eig).sum()+np.sum((w*b)*delta**2/(1+delta)))
        lower=-.5*np.dot(w*b,log1pmx(delta))
        upper=.5*np.sum(w*b*delta**2/(1+delta))
        assert 0<=lower<=val*(1+1.e-9) and val<=upper*(1+1.e-9)
        return dict(stable_objective=float(val),lower_bound=float(lower),upper_bound=float(upper),
                    max_abs_edge_fraction=float(np.max(abs(delta))))
    def shift(x):
        return (a/k)*np.sin(k*(x@n))[:,None]*e[None,:]
    exact=x-shift(x)
    opt=x.copy()
    opt[basis['interior_idx']]+=solutions[0].x[:480].reshape(-1,4)
    opt[basis['outer_idx']]+=basis['s1_out'][:,None]*solutions[0].x[-4:]
    D=x[j]-x[i]
    c=-a*k*np.sin(k*((x[i]+x[j])/2@n))*(D@n)**2
    nodes,weights=np.polynomial.legendre.leggauss(3)
    checks={}
    for title,y in [('pinned',x),('optimized',opt),('analytic_inverse',exact)]:
        chord=(y+shift(y))
        E=y[j]-y[i]
        f=np.zeros(len(i))
        for t,wgt in zip((nodes+1)/2,weights/2):
            # Integrate Euclidean speed AFTER applying the shear.
            phase=k*(y[i]@n+t*(E@n))
            speed=E+(((.5-t)*c+a*np.cos(phase)*(E@n))[:,None])*e
            f+=wgt*np.linalg.norm(speed,axis=1)
        checks[title]=dict(max_displacement_error=float(abs(y-exact).max()),
                         exact_geodesic=score(np.sum((chord[j]-chord[i])**2,axis=1)),
                         three_point_curve=score(f**2))
    checks['optimizer']=[dict(success=bool(o.success),message=str(o.message),value=float(o.fun),
        reevaluated=o.rechecked,gradient_at_return=o.grad_at_return,
        gradient_linf=float(abs(o.jac).max()),iterations=int(o.nit),max_inner=float(abs(o.x[:480]).max()),
        max_outer=float(abs(o.x[480:]).max())) for o in solutions]
    pin=checks['pinned']['three_point_curve']['stable_objective']
    opt_value=checks['optimized']['three_point_curve']['stable_objective']
    checks['ratios']=dict(direct_abs=float(abs(pin/solutions[0].fun)),stable=float(pin/opt_value),
                          pinned=float(pin),raw_at_opt=float(solutions[0].fun),stable_at_opt=float(opt_value),
                          constant_origin=float(g.gamma0_slogdet['scalar']))
    return checks

def schur(g):
    """Compare the reconstructed scalar projection with direct elimination, per phase."""
    out={}
    ks=(.16,.32,.08,.24,.40,.48) if '--extend' in sys.argv else (.16,.32)
    assert len(phases)==2*len(ks)
    for tag,zero in basis['Q0_pinned'].items():
        rows=[]
        for k,(C,S) in zip(ks,zip(phases[::2],phases[1::2])):
            pinned=[]; relaxed=[]; parts={}
            for name,(hh,uu,hu) in zip(('cos','sin'),(C,S)):
                A=uu[tag]
                p=hh[tag]
                q=p-np.diag(hu[tag]@np.linalg.pinv(A,rcond=1e-10)@hu[tag].T)
                pinned.append(p); relaxed.append(q)
                parts[name]=dict(hh=p.tolist(),hu=hu[tag].tolist(),uu=A.tolist(),
                                 displacement_spectrum=np.linalg.eigvalsh(A).tolist(),schur=q.tolist())
            raw=np.sum(pinned,axis=0)
            eff=np.sum(relaxed,axis=0)
            norm=2*g.V*k**2
            cp=(raw-zero)/norm
            cv=eff[1]/norm
            inferred=cp[0]-1.5*(cp[1]-cv)
            tt=(eff[2:].mean()-zero[2:].mean())/norm
            rows.append(dict(k=k,pinned_coeff=cp.tolist(),V=cv,TT=tt,inferred_scalar=inferred,
                         phases=parts,hh0=zero.tolist(),scalar_relaxed=eff[0],scalar_pinned=raw[0],
                         scalar_Schur_subtract_full_Q0=(eff[0]-zero[0])/norm))
        # Apply two-point extrapolation to cancel the homogeneous intercept of the direct S response.
        # This is a separate diagnostic. A derivative in k^2 from two points retains O(k^2) bias.
        a,b=rows[:2]
        slope=(b['scalar_relaxed']-a['scalar_relaxed'])/(2*g.V*(b['k']**2-a['k']**2))
        ex=lambda key:(4*a[key]-b[key])/3
        pin_v=(4*a['pinned_coeff'][1]-b['pinned_coeff'][1])/3
        out[tag]=dict(rows=rows,V_to_TT=ex('V')/ex('TT'),inferred_S_to_TT=ex('inferred_scalar')/ex('TT'),
                      V_suppression=abs(pin_v/ex('V')),direct_S_first_slope_to_TT=slope/ex('TT'))
        if len(rows)>2:
            fit=[]
            for points,degree in [(2,1),(3,2),(4,2),(4,3),(6,2),(6,3)]:
                selected=sorted(rows,key=lambda t:t['k'])[:points]
                p=np.array([x['k']**2 for x in selected])
                poly=lambda key:np.polynomial.polynomial.polyfit(p,[x[key] for x in selected],degree)
                tt=poly('TT')[0]; ss=poly('scalar_relaxed')/(2*g.V)
                fit.append(dict(count=points,degree=degree,max_k=selected[-1]['k'],
                           direct_intercept=ss[0],direct_slope_over_TT=ss[1]/tt,
                           fitted_S_over_TT=poly('inferred_scalar')[0]/tt,
                           V_over_TT=poly('V')[0]/tt))
            out[tag]['sensitivity']=fit
    return out

def main():
    src=inputs()
    result=dict(versions=[sys.version.split()[0],np.__version__,scipy.__version__])
    qc=ym186.build_e8_to_h4_quasicrystal_complex()
    eng=ym186.SingleGraphThreeSpeciesEngine(qc,m_ir=.45)
    print('graph',eng.V,eng.E,flush=True)
    result['graph']=dict(vertices=int(eng.V),edges=int(eng.E))
    for name in sorted(k for k in vars(src) if k.startswith('run_test_4')):
        if '--kd-only' in sys.argv and not name.startswith('run_test_4a'):continue
        print('replaying',name,flush=True)
        if name.startswith('run_test_4c'):sys.settrace(trace)
        try:
            result[name]=getattr(src,name)(*(() if name.startswith('run_test_4b') else (qc,eng)))
        except AssertionError as exc:
            tb=exc.__traceback__
            while tb.tb_next:tb=tb.tb_next
            env=tb.tb_frame.f_locals
            details=dict(assertion_at_line=tb.tb_lineno)
            for k in ('kd_h4_sq_diff','dd_h4_exact_int_norm','dd_h4_norm','xv_orth_diff'):
                if k in env:details[k]=float(env[k])
            if 'block_diag_h4' in env:
                details['relative_difference']=float(env['kd_h4_sq_diff']/sps.linalg.norm(env['block_diag_h4']))
            result[name]=details
            print('STOP within',name,details,flush=True)
            if name.startswith('run_test_4c') and len(phases)!=12:raise
            continue
        finally:sys.settrace(None)
        print('done',round(result[name]['runtime_seconds'],3),flush=True)
    if '--kd-only' in sys.argv:
        (HERE/'vertex_kd.json').write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
        return
    result['schur_check']=schur(eng)
    if solutions:
        result['pullback']=pullback(eng)
        print(result['pullback']['ratios'],flush=True)
    print('mixed',[(k,v) for k,v in result['schur_check']['rung16_SM_content'].items() if k!='rows'],flush=True)
    dest='vertex_extended.json' if '--extend' in sys.argv else 'vertex_modern.json' if '--modern' in sys.argv else 'vertex.json'
    if '--half' in sys.argv:dest='vertex_half.json'
    (HERE/dest).write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')

if __name__=='__main__':main()
