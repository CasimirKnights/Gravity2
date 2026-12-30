"""Audit the matter count under the T181/T183 conventions.

Reconstruct first-curvature moments and the gauge sunset separately. Integrate logarithmic
proper times for the band and a transformed tail. The vector calculation integrates its
longitudinal heat time in one variable and contracts antisymmetric vertices by determinants.
Only compare to SQL after deriving all coefficients. No project module imports or writes.
"""
from pathlib import Path
from math import pi,sqrt,log
from itertools import product
from functools import lru_cache
import json,sqlite3
import numpy as np
import sympy as sp
from scipy.special import roots_legendre
from model import gravity

HERE=Path(__file__).resolve().parent
CACHE=HERE.parents[1]/'python_algos/sedenion_sm/cache_kernels'

def gauss(n,l=0.,h=1.):
    x,w=roots_legendre(n)
    return l+(h-l)*.5*(1+x),w*(h-l)*.5

def logarithmic(n,a):
    z,w=gauss(n,log(a),0)
    return np.exp(z),w*np.exp(z)

def sunset_polynomial():
    """Compress the two cubic vertices to a scalar in radial Green functions.
    N and M denote the radial unit vectors at the two ends. P parallel-transports.
    Corner entry is differentiated at both vertices. All contractions with
    repeated undifferentiated row/column indices vanish before quadrature.
    """
    a,ad,add,b,bd,bdd,A,Ap,C,Cp,Q,Qp=syms=sp.symbols('a a1 a2 b b1 b2 A Ap C Cp Q Qp')
    u=sp.Symbol('u')
    d=lambda i,j:int(i==j)
    n=lambda i:d(i,0)
    @lru_cache(None)
    def deriv(m,i,j,c):
        z=u if c>=0 else 0
        N=lambda k:n(k)+z*C*(d(k,c)-n(k)*n(c))
        M=lambda k:-n(k)+z*A*(d(k,c)-n(k)*n(c))
        P=lambda k,l:d(k,l)+z*Q*(d(c,k)*n(l)-n(k)*d(c,l))
        v=lambda t,dt:t-z*n(c)*dt
        F=v(ad,add)*N(m)*P(i,j)-v(a,ad)*v(Q,Qp)*(d(m,i)*M(j)+P(m,j)*N(i))
        G=v(bd,bdd)*N(m)*N(i)*M(j)+v(b,bd)*v(A,Ap)*(d(m,i)-N(m)*N(i))*M(j)
        G+=v(b,bd)*v(C,Cp)*N(i)*(P(m,j)+N(m)*M(j))
        return (F-G).diff(u).subs(u,0) if c>=0 else F-G
    V=lambda i,j:a*d(i,j)+b*n(i)*n(j)
    total=0
    for m,i,c,j in product(range(4),repeat=4):
        if m==i or c==j: continue
        # First row from dx, first column from dy. dy is -dx with ends exchanged.
        mat=sp.Matrix([[deriv(m,i,j,c),deriv(m,i,c,-1),deriv(m,i,j,-1)],
                       [-deriv(c,j,m,-1),V(m,c),V(m,j)],
                       [-deriv(c,j,i,-1),V(i,c),V(i,j)]])
        total-=mat.det()/2
    total=sp.expand(total)
    return sp.lambdify(syms,total,'numpy',cse=True)

def vector_sunset(w,n,polynomial):
    # Integrate over finite radii and the algebraic far tail with a separate rule.
    a=1/w**2
    r,dr=gauss(3*n,0.,14.)
    z,p=gauss(n); dr=np.r_[dr,14*p/z**2]; r=np.r_[r,14/z]
    r=r[:,None]
    h=1.e-16j
    def heat(t,weights,slope):
        # Flat Gaussian derivatives through degree four by a 2-step recurrence.
        g=[np.exp(-r*r/(4*t))/t**2]
        g.append(-r/(2*t)*g[0])
        for i in range(1,4):
            g.append(-(r*g[i]+i*g[i-1])/(2*t))
        out=[]
        for j in range(5):
            curv=(r*r/48+slope*t)*g[j]
            if j: curv+=j*r*g[j-1]/24
            if j>1:curv+=j*(j-1)*g[j-2]/48
            out.append(np.sum((g[j]+h*curv)*weights,axis=1)/(16*pi*pi))
        return np.array(out)
    t,p=logarithmic(n,a)
    F=heat(t,p,-1/12)
    W=heat(t,p*(t-a),1/6)
    # For t>1 the integrated weight is constant. Map with t=1/z² and
    # raise order to resolve the region z~1/r on the extended radial tail.
    z,p=gauss(2*n)
    W+=heat(1/z**2,(1-a)*p*2/z**3,1/6)
    r=r.ravel()
    A=1/r-h*r/36; Ap=-1/r**2-h/36
    C=-1/r-h*r/72; Cp=1/r**2-h/72
    Q=-h*r/24; Qp=-h/24
    corr=np.array([C*W[1],Cp*W[1]+C*W[2],-2*W[1]/r**3+2*Cp*W[2]+C*W[3]])
    left=F[:3]-corr; right=W[2:]+corr
    integrand=polynomial(*left,*right,A,Ap,C,Cp,Q,Qp)
    curved=2*pi*pi*r**3*(1-h*r*r/24)*integrand
    rate=np.dot(dr,curved.imag/h.imag)
    return float(rate*16*pi*pi*48*pi*pi/(w*w-1))

def band_integrands():
    """T181 and T183 moments at xi=1/6, before integration over proper times."""
    s,t,u,r,k=sp.symbols('s t u r k',positive=True)
    D=s*t+u*(s+t)
    def moment(q):
        # Radial volume of S^3 and Gaussian have been divided by their flat value.
        raw=sp.diff(q*(1-k*r**2/24),k).subs(k,0)
        poly=sp.Poly(sp.cancel(raw),r)
        assert all(i[0]%2==0 for i in poly.monoms())
        parts=[b*sp.factorial(1+m//2)*(4*s*t*u/D)**(m//2) for (m,),b in poly.terms()]
        return sp.factor(sum(parts)/D**2)
    def diff(q,t):
        return sp.diff(q,r)-r*q/(2*t)
    def H(t,weight=0):
        return 1+k*(r*r/48+weight*t)
    def dirac(t):
        return -r*H(t)/(2*t)+k*r/48
    V=H(u,-sp.Rational(1,12)); C=-1/r-k*r/72
    spin=H(s,-sp.Rational(1,12))*H(t,-sp.Rational(1,12))
    ferm=dirac(s)*dirac(t)
    st=diff(H(t),t); rad=H(s)*diff(st,t)-diff(H(s),s)*st
    mini=sp.Rational(1,6)
    ghost=diff(H(s,mini),s)*diff(H(t,mini),t)/2
    u1=diff(H(u,mini),u); u2=diff(u1,u)
    terms={'fb':-4*ferm*V,'fe':8*spin*V,'yb':-2*ferm*H(u),'ye':2*spin*H(u),
           's':V*(rad-3*C*H(s)*st),'ghost':V*ghost,'long':-u2*ghost,
           'ward':-u2*rad-3*C*C*u1*H(s)*st}
    return {label:sp.lambdify((s,t,u),moment(e),'numpy',cse=True) for label,e in terms.items()}

def coef(w,n,F,sun):
    a=1/(w*w); L=w*w-1; ell=log(w*w)
    r,p=logarithmic(n,a)
    # Use two panels near the endpoints of the share integral.
    z,b=gauss(n//2,0,.5)
    z=np.r_[z,1-z]; b=np.r_[b,b]
    def integration(tag,slice_time=None):
        x,wx=(r,r*p) if slice_time is None else (np.array([slice_time]),np.array([slice_time]))
        s=x[:,None,None]*z[None,:,None]
        t=x[:,None,None]*(1-z[None,:,None])
        if tag in ('long','ward'):
            q,wt=gauss(n)
            U=np.r_[r,1/q]
            pw=np.r_[p*(r-a),(1-a)*wt/q**2]
        else: U,pw=r,p
        total=0.
        for u,wt in zip(np.array_split(U,4),np.array_split(pw,4)):
            val=F[tag](s,t,u[None,None,:])
            total+=np.sum(val*wx[:,None,None]*b[None,:,None]*wt[None,None,:])
        return float(total)
    sectors=[integration(t+'b')+integration(t+'e',a)-integration(t+'e',1) for t in ('f','y')]
    contact=-27*ell/16; ghost=3*(integration('ghost')-integration('long'))/L
    sunset=vector_sunset(w,n,sun)
    return dict(a_f=-6*sectors[0]/L,a_s=-6*integration('s')/L+2*ell,c_bare=-72*sectors[1]/(L*16*pi*pi),
                a_v=contact+ghost+sunset,contact=contact,ghost=ghost,sunset=sunset,ward=integration('ward')+L*ell/6)

def count(s,n,h,couplings,y):
    k=(1/(160*pi),)*3 if couplings=='equal, 1/40' else (np.array([.489**2,.543**2,.6*.657**2])/(16*pi*pi))
    k3,k2,kY=k
    return float(16*n-48+s['a_f']*n*(16*k3+6*k2+(10/3)*kY)-4*s['a_v']*(24*k3+6*k2)
                 +h*s['a_s']*(3*k2+kY)+s['c_bare']*y)

def main():
    fn=band_integrands(); sun=sunset_polynomial()
    coefs={}
    for w in (2,4,8):
        coefs[w]={n:coef(w,n,fn,sun) for n in (64,112,160)}
        print('window',w,coefs[w][160],flush=True)
    f=CACHE/'xi_network/xi_network.sqlite'
    with sqlite3.connect(f.as_uri()+'?mode=ro&immutable=1',uri=True) as con:
        fields=('a_f','a_v','a_s','c_bare','ward')
        coeffs=con.execute("SELECT name,b,value FROM value WHERE test='T183' and abs(a-1./6.)<1.e-12 and b IS NOT NULL").fetchall()
        reference={(name,int(w)):val for name,w,val in coeffs if name in fields}
        rows=con.execute("select n,h,couplings,window,y2,total from n_of where abs(xi-1./6.)<1.e-12 order by n,h,couplings,window,y2").fetchall()
    err=[(field,w,coefs[w][160][field]-value) for (field,w),value in reference.items()]
    print('deltas',err,flush=True)
    d=[count(coefs[w][160],n,h,b,y)-old for n,h,b,w,y,old in rows]
    checks={n:dict(max_abs_count_error=max(abs(count(coefs[w][n],ng,h,b,y)-old) for ng,h,b,w,y,old in rows),
               max_abs_coefficient_error=max(abs(coefs[w][n][f]-v) for (f,w),v in reference.items()))
            for n in (64,112,160)}
    assert len(rows)==840 and len(reference)==15
    print(checks,flush=True)
    ranges={}
    for ng in sorted(set(r[0] for r in rows)):
        subset=[count(coefs[w][160],n,h,b,y) for n,h,b,w,y,old in rows if n==ng]
        ranges[ng]=dict(N_range=[min(subset),max(subset)],rows=len(subset))
    gr=gravity()
    cases=[]
    for h,b,w in sorted({(h,b,w) for n,h,b,w,y,old in rows if n==3}):
        left,right=(count(coefs[w][160],3,h,b,y) for y in (0.,1.))
        cases.append(dict(h=h,couplings=b,window=w,N0=left,N1=right))
    intervals={}
    merged=[]
    for a,b in sorted(sorted([v['N0'],v['N1']]) for v in cases):
        if merged and a<=merged[-1][1]:
            merged[-1][1]=max(merged[-1][1],b)
        else:
            merged.append([a,b])
    length=sum(t-s for s,t in merged)
    coverage=length/(merged[-1][1]-merged[0][0])
    for name,r in gr['closures'].items():
        target=r['N_star']
        q=[]
        for v in cases:
            y=(target-v['N0'])/(v['N1']-v['N0'])
            if 0<=y<=1:q.append(dict(**v,Y_squared=y))
        distance=min(max(a-target,0.,target-b) for a,b in merged)
        intervals[name]=dict(Nstar=target,closed_intervals=q,min_distance_to_union=distance)
    print('roots',intervals)
    assert max(map(abs,d))<1.e-6
    (HERE/'stiffness.json').write_text(json.dumps(dict(coefficients=coefs,vs_T183=checks,conformal_rows=len(rows),
            n_ranges=ranges,n3_intervals_for_y2_0_to_1=cases,union=merged,union_length=length,
            fraction_of_span=coverage,targets=intervals),indent=2,allow_nan=False)+'\n')

if __name__=='__main__':
    main()
