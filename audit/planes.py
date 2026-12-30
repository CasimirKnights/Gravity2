"""M71-90 and M201. Markings, the exact count per torn plane and CSS support checks."""
from collections import Counter
from itertools import combinations,permutations
import json
from structure import HERE,sign,plane,whole

def parity(x):return bin(x).count('1')%2

def span(checks):
    rows={0}
    for r in checks:
        if r not in rows:rows|={s^r for s in rows}
    return rows

def css(N,hx,hz):
    X=span(hx);Z=span(hz)
    assert not any(parity(a&b) for a in hx for b in hz)
    def distance(checks,stabilizers):
        # A pure Pauli fault lies in the centralizer iff its binary support
        # is orthogonal to every opposite-type check.
        wt=Counter(bin(w).count('1') for w in range(1<<N) if w not in stabilizers and
                     not any(parity(w&a) for a in checks))
        return min(wt),dict(sorted(wt.items()))
    dx,wx=distance(hz,X)
    dz,wz=distance(hx,Z)
    rx=len(X).bit_length()-1
    rz=len(Z).bit_length()-1
    assert (1<<rx)==len(X) and (1<<rz)==len(Z)
    return dict(length=N,X_checks=len(hx),Z_checks=len(hz),rank_X=rx,rank_Z=rz,
                logical_qubits=N-rx-rz,d_X=dx,d_Z=dz,logical_X_weights=wx,logical_Z_weights=wz)

def lines():
    def bits(p):return sum(1<<(j-1) for j in p if j)
    fano={bits([i,j,i^j]) for i,j in combinations(range(1,8),2)}
    dual=[127^m for m in fano]
    assert len(dual)==7
    a=css(7,dual,dual)
    assert (a['rank_X'],a['rank_Z'],a['d_X'],a['d_Z'])==(3,3,3,3)
    hyper=[{j for j in range(16) if not parity(m&j)} for m in range(1,16)]
    masks=[32767^bits(p) for p in hyper]
    normals=[k for k,p in enumerate(hyper,1) if whole(p)]
    x=[masks[k-1] for k in normals]
    z=set(x)|{a&b for a,b in combinations(x,2)}
    assert len(x)==8 and len(z)==36
    b=css(15,x,z)
    assert (b['rank_X'],b['rank_Z'],b['d_X'],b['d_Z'])==(4,10,7,3)
    c=span(masks)
    assert set(span(z))==span([a&b for a in masks for b in masks])
    basis_count=sum(span(sub)==c for sub in combinations(masks,8))
    assert basis_count==6435
    return dict(fano=a,rm15=b,whole_hyperplane_normals=normals,all_eight_subsets_same_X=basis_count)

def markings(n):
    # A basis per 3-space. Local indices 1,2,4 denote the three basis vectors.
    spaces={}
    for a,b,c in combinations(range(1,2**n),3):
        if a^b!=c:
            p=plane(a,b,c)
            spaces.setdefault(frozenset(p),p)
    statistics=Counter();sample={};total=0
    for p in spaces.values():
        broken=set()
        marked=[]
        examples={}
        for a,b in combinations(range(1,8),2):
            w,v=p[a],p[b]
            splits=set()
            for u in (p[i] for i in range(1,8) if i not in (a,b,a^b)):
                t=w^v^u
                O=sign(v,u)*sign(w,v^u)+sign(w,u)*sign(v,w^u)
                for c in (1,-1):
                    squared=(sign(w,u)+c*sign(v,t))**2+(sign(v,u)+c*sign(w,t))**2
                    assert squared==4-2*c*O
                splits.add(bool(O))
                examples.setdefault(bool(O),[w,v,u,O])
                total+=2 # both orders of w,v since O is symmetric
            assert len(splits)==1
            if splits.pop():broken.add((a,b))
        for f in range(8):
            bipartite={(a,b) for a,b in combinations(range(1,8),2) if parity(f&(a^b))}
            lifted=[value+(parity(j&f)<<n) for j,value in enumerate(p)]
            if bipartite==broken:marked.append(f)
            assert whole(lifted)==(bipartite==broken)
        f,=marked
        statistics[len(broken)]+=1
        if n==4 and f and not sample:
            sample=dict(points=p[1:],marked=[p[j] for j in range(1,8) if parity(j&f)],
                        nonzero_O=examples[True],zero_O=examples[False])
    assert set(statistics)<={0,12}
    N=1<<n
    assert statistics[12]*24==(N-8)*(N//2-1)*(N//4-1)
    assert statistics[0]*1344==(N-2)*(N-4)*(N+48)
    return dict(planes_by_broken_pair_count=dict(statistics),ordered_triples_covered=total,example=sample)

if __name__=='__main__':
    results=dict(codes=lines(),markings={1<<n:markings(n) for n in range(3,7)})
    print(results['codes'])
    print(results['markings'][16])
    (HERE/'planes.json').write_text(json.dumps(results,indent=2,allow_nan=False)+'\n')
