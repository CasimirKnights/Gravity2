"""Independent exact checks for the finite algebra in both papers. Standard library only."""
from functools import lru_cache
from itertools import combinations,permutations,product
from math import comb,factorial,prod,log2,sqrt,cos,pi
from fractions import Fraction as F
from collections import defaultdict,Counter
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent


@lru_cache(None)
def sign(i,j):
    # e_i e_j = sign(i,j) e_(i xor j) directly by the displayed product.
    if not i or not j: return 1
    high=1<<(max(i,j).bit_length()-1)
    if i<high: return sign(j-high,i)
    if j<high: return -sign(i-high,j)
    return (-1 if j==high else 1)*sign(j-high,i-high)


def breaks(i,j,k,l):
    return sign(i,k)*sign(i,l)*sign(j,k)*sign(j,l)==1


def zeroes(n):
    groups=defaultdict(list)
    for i,j in combinations(range(1,2**n),2):
        groups[i^j].append((i,j))
    count=sum(2 for choices in groups.values() for (i,j),(k,l) in combinations(choices,2) if breaks(i,j,k,l))
    assert count==(2**n-8)*(2**(n-1)-1)*(2**(n-2)-1)
    return count


def plane(a,b,c):
    return (0,a,b,a^b,c,c^a,c^b,c^a^b)


def whole(p):
    # For arbitrary left input, L^T L is scalar iff the mixed terms vanish.
    # Test all row pairs and all column pairs mapping to the same outputs.
    return not any(breaks(i,j,k,k^i^j) for i,j in combinations(p,2) for k in p)


def enumerate_planes(n):
    spaces={}
    for a,b,c in combinations(range(1,2**n),3):
        if a^b!=c:
            p=plane(a,b,c)
            spaces.setdefault(frozenset(p),(a,b,c))
    assert len(spaces)==((2**n-1)*(2**n-2)*(2**n-4))//168
    torn=Counter(); num=0
    for p,basis in spaces.items():
        if not whole(p):
            torn.update(p-{0});num+=1
        lifts=[f for f in range(8) if whole(plane(*(e+((f>>j)&1)*(2**n) for j,e in enumerate(basis))))]
        assert len(lifts)==1
    return dict(planes=len(spaces),torn=num,whole=len(spaces)-num,
                checked_lifts=len(spaces)*8,broken_through=[torn[i] for i in range(2**n)])


def sign_degrees(n):
    # A signed XOR permutation is Clifford iff its Boolean phase is at most quadratic.
    deg=[]
    for i in range(2**n):
        a=[int(sign(i,j)<0) for j in range(2**n)]
        for k in range(n):
            for j in range(2**n):
                if j&(1<<k): a[j]^=a[j^(1<<k)]
        deg.append(max([bin(j).count('1') for j,v in enumerate(a) if v]+[0]))
    return deg


# Exact arithmetic pairs a+b sqrt(d) for the two quadratic fields used below.
def mul(x,y,d):
    a,b=x; c,e=y
    return a*c+d*b*e,a*e+b*c


def power(x,n,d):
    y=1,0
    for _ in range(n): y=mul(y,x,d)
    return y


def add(xs):
    a=b=0
    for j,k in xs: a+=j;b+=k
    return a,b


def magic(phi):
    # Fourth moments of all Hermitian Paulis. 2 cos(k pi/4) in Z[sqrt(2)].
    cc=[(2,0),(0,1),(0,0),(0,-1),(-2,0),(0,-1),(0,0),(0,1)]
    d=len(phi)
    moments=[]
    for x,z in product(range(d),repeat=2):
        y=bin(x&z).count('1')
        total=add(cc[(phi[i]-phi[i^x]+2*y+4*bin(i&z).count('1'))%8] for i in range(d))
        moments.append(power(total,4,2))
    a,b=add(moments)
    u=F(a,d*(2*d)**4);v=F(b,d*(2*d)**4)
    return dict(scaled_collision_Qsqrt2=[str(u),str(v)],M2=-log2(float(u)+float(v)*sqrt(2)))


def h4():
    # The same 120 vectors, scaled to norm 4, constructed without the Lean objects.
    z=(0,0)
    v=[tuple((s*4,0) if k==i else z for k in range(4)) for i,s in product(range(4),(-1,1))]
    v+=[tuple((2*s,0) for s in sg) for sg in product((-1,1),repeat=4)]
    for a,b,c in product((-1,1),repeat=3):
        w=[(a,a),(2*b,0),(-c,c),z]
        for p in permutations(range(4)):
            if sum(i>j for i,j in combinations(p,2))%2==0:
                v.append(tuple(w[i] for i in p))
    assert len(v)==len(set(v))==120
    assert all(add(power(x,2,5) for x in w)==(16,0) for w in v)
    # Test all even coordinate monomials through degree 12. Odd coordinate powers vanish by sign symmetry.
    assert all(tuple(((-x[0],-x[1]) if i==j else x) for i,x in enumerate(w)) in v
               for j in range(4) for w in v)
    @lru_cache(None)
    def moment(exps):
        total=[]
        for w in v:
            term=(1,0)
            for x,e in zip(w,exps): term=mul(term,power(x,e,5),5)
            total.append(term)
        return add(total)
    def df(n):
        return prod(range(n,0,-2))
    counts={}
    for k in range(1,7):
        n=miss=0
        for p in product(range(k+1),repeat=4):
            if sum(p)!=k:continue
            n+=1
            observed=moment(tuple(2*j for j in p))
            wanted=F(120*16**k*prod(df(2*j-1) for j in p),prod(range(4,4+2*k,2)))
            miss+=observed!=(wanted,0)
        counts[2*k]=dict(even_tests=n,unequal=miss)
        assert k>5 or miss==0
    def rational(exps):
        a,b=moment(exps)
        assert b==0
        return a
    axis=F(rational((12,0,0,0)),4**12)
    diagonal=F(sum(comb(12,i)*rational((i,12-i,0,0)) for i in range(0,13,2)),(4**12)*(2**6))
    assert axis!=diagonal
    # Count unordered orthogonal quadruples of unoriented axes.
    axes=[w for w in v if next(x for x in w if x!=z)>z]
    links={i:{j for j,b in enumerate(axes) if j>i and add(mul(x,y,5) for x,y in zip(a,b))==z}
           for i,a in enumerate(axes)}
    nf=sum(len(links[i]&links[j]&links[k]) for i in links for j in links[i] for k in links[i]&links[j])
    assert len(axes)==60 and nf==75
    return dict(four_axis_frames=nf,tests=counts,unit_vertex_sum_projection_12th_axis=str(axis),
                unit_vertex_sum_projection_12th_diagonal=str(diagonal))


def main():
    planes={i:enumerate_planes(i) for i in (3,4,5,6)}
    p=planes[4]['broken_through']
    assert p==[0]+[3]*7+[0]+[4]*7
    coarse=2**6
    for a,b in product(range(64),repeat=2):
        assert [sign(a,b+coarse*k) for k in range(4)]==[
            sign(a,b),sign(b,a),sign(b,a),(-1 if a else 1)*sign(b,a)]
    out=dict(ordered_support_zero_products={n:zeroes(n) for n in range(2,8)},planes=planes,
             left_unit_boolean_degrees={k:sign_degrees(k) for k in range(1,6)},
             block_relations_checked=coarse*coarse*4,
             magic_by_phase_multiplier={j:magic([j*n for n in p]) for j in range(5)},
             frame_test=h4())
    print(out['left_unit_boolean_degrees'][4],out['magic_by_phase_multiplier'])
    print(out['frame_test'])
    print([(i,o['whole'],o['torn']) for i,o in planes.items()])
    (HERE/'structure.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')


if __name__=='__main__':
    main()
