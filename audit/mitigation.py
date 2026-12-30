"""Audit of the 104-qubit YM153 rank-one result, without IBM software.
Infer a candidate logical graph from twin correlations. Check it against BFS ordering,
bipartiteness, edge colors and the independently recorded summary. No physical map inferred.
Recompute the ideal signed path coefficients and compare to independent state vectors.
"""
from collections import Counter
from itertools import combinations
from math import pi
import json
import numpy as np
from hardware import raw,bits,data,C,OUT

N=104


def moments(hist):
    z=1.-2*np.array([list(s.replace(' ','')[::-1]) for s in hist],float)
    w=np.array(list(hist.values()))/bits(hist)
    assert z.shape[1]==N
    return w@z,z.T@(w[:,None]*z)


def recolor(edges):
    """Independent implementation of the sorted greedy/Kempe coloring used in YM146."""
    assignment={}
    slots=[{} for _ in range(N)]
    def paint(e,k):
        i,j=e
        assignment[e]=k
        slots[i][k]=j
        slots[j][k]=i
    for u,v in edges:
        free_u=sorted(set(range(3))-slots[u].keys())
        free_v=sorted(set(range(3))-slots[v].keys())
        shared=sorted(set(free_u)&set(free_v))
        if shared:
            paint((u,v),shared[0]); continue
        left,right=free_u[0],free_v[0]
        node=v; k=left; chain=[]
        while k in slots[node]:
            nxt=slots[node].pop(k)
            del slots[nxt][k]
            k=left+right-k
            chain.append((tuple(sorted([node,nxt])),k))
            node=nxt
        for e,k in chain: paint(e,k)
        paint((u,v),left)
    return assignment


def graph(stats):
    # In each color class three twins correlate a matched pair, the fourth anticorrelates it.
    def centered(k):
        z,zz=stats[k]
        return zz-np.outer(z,z)
    z=np.array([sum((1 if t!='D' else -1)*centered('r1_twin_'+t+str(c)) for t in 'ABCD')/4
                for c in range(3)])
    candidates=[(a,b) for a,b in combinations(range(N),2) if max(abs(z[:,a,b]))>.04]
    # The archived 896 two-qubit gates imply 112 edges (YM153, lines 385-391).
    assert len(candidates)==113
    colors={e:int(np.argmax(abs(z[:,e[0],e[1]]))) for e in candidates}
    options=[]
    for skip in candidates:
        edges=[e for e in candidates if e!=skip]
        # The logical layout follows BFS, so each non-root vertex has an earlier neighbor.
        if set(e[1] for e in edges)!=set(range(1,N)): continue
        if any(len(set(colors[e] for e in edges if i in e))!=sum(i in e for e in edges)
               for i in range(N)): continue
        options.append((skip,edges))
    (skip,edges),=options
    layer=[0]
    for i in range(1,N):
        layer.append(1+min(layer[u] for u,v in edges if v==i))
    assert sorted(layer)==layer and all(layer[b]==layer[a]+1 for a,b in edges)
    color=recolor(edges)
    print('color differences',[(e,colors[e],color[e]) for e in edges if colors[e]!=color[e]])
    return edges,color,[d%2 for d in layer],dict(threshold=.04,candidates=len(candidates),omitted=skip,
        smallest_selected=min(max(abs(z[:,i,j])) for i,j in edges),
        largest_below_threshold=max(max(abs(z[:,i,j])) for i,j in combinations(range(N),2)
                                    if (i,j) not in candidates))


def cone(target,edges):
    near=set().union(*(set(e) for e in edges if set(e)&set(target)))
    return [e for e in edges if set(e)&near]


def paths(target,edges,color,angles=None,twin=None,side=None):
    """Backward Pauli propagation, grouped by two-body traversals k.
    Qiskit cost unitary exp(+i g ZZ) and mixer exp(-i b X) per YM152.
    Scalar, or evaluate every candidate angle at once.
    """
    local=cone(target,edges)
    qubits=sorted(set().union(*local))
    masks={q:1<<i for i,q in enumerate(qubits)}
    mask=lambda e:masks[e[0]]|masks[e[1]]
    states={(0,mask(target),0):1.}
    def move(states,m,spin,angle):
        if spin and np.all(angle==0.): return states
        out={}
        c=np.cos(angle); s=np.sin(angle)
        def add(key,val):
            if key in out: out[key]=out[key]+val
            else: out[key]=val
        for (x,z,k),val in states.items():
            if not spin and (x|z)&m: k+=1
            if spin:
                mix=bool(z&m); u=x^m; v=z
            else:
                mix=0<(x&m)<m; u=x; v=z^m
            if mix:
                sign=-1 if x&z&m else 1
                add((x,z,k),val*c)
                add((u,v,k),sign*val*s)
            else:
                add((x,z,k),val)
        return out
    for j in (1,0):
        for q in qubits:
            if twin:
                on=(j==int(twin=='C') and side[q]==int(twin=='B'))
                a=-pi/2 if on else 0.
            else: a=2*angles[2*j+1]
            states=move(states,masks[q],True,a)
        for e in sorted(local,key=color.get,reverse=True):
            if twin:
                on=j==int(twin=='C') and color[e]==color[target]
                a=pi/2 if on else 0.
            else: a=2*angles[2*j]
            states=move(states,mask(e),False,a)
    shape=() if twin else np.shape(angles[0])
    result=np.zeros((2*len(local)+1,)+shape)
    for (x,z,k),val in states.items():
        if not z: result[k]+=val
    return result


def statevector(target,edges,angles):
    """Check the ideal answer on the entire local circuit with direct state evolution."""
    local=cone(target,edges)
    qubits=sorted(set().union(*local))
    idx=np.arange(2**len(qubits))
    z={q:1-2*((idx>>i)&1) for i,q in enumerate(qubits)}
    energy=sum(z[u]*z[v] for u,v in local)
    psi=np.ones(len(idx),complex)/np.sqrt(len(idx))
    for g,b in zip(angles[::2],angles[1::2]):
        psi*=np.exp(1j*g*energy)
        for j in range(len(qubits)):
            psi=np.cos(b)*psi-1j*np.sin(b)*psi[idx^(1<<j)]
    u,v=target
    return np.abs(psi)**2@(z[u]*z[v])


def angles_A(edges,color):
    # YM152 lines 172-215. Search before using the hardware targets.
    grid=np.random.default_rng(1520).uniform(.18,1.42,(700,4))
    measures=[]
    for e in edges[:14]:
        a=paths(e,edges,color,angles=grid.T)
        k=np.arange(len(a))[:,None]
        p=np.where(a>1.e-12,a,0.); n=np.where(a< -1.e-12,-a,0.)
        x=p.sum(0); y=n.sum(0)
        vel=(x-y)/np.maximum(x+y,1e-15)
        dk=(p*k).sum(0)/np.maximum(x,1e-15)-(n*k).sum(0)/np.maximum(y,1e-15)
        ok=(x>.08)&(y>.08)&(abs(vel)>=.07)&(abs(vel)<=.24)&(abs(x-y)>=.055)&(vel*dk>.25)
        measures.append(np.c_[ok,abs(x-y),abs(dk)])
    scores={}
    for i,m in enumerate(np.stack(measures).transpose(1,0,2)):
        selected=m[m[:,0]>0]
        if len(selected)>=4:
            scores[i]=len(selected)*np.median(selected[:,2])*np.sqrt(np.median(selected[:,1]))
    return grid[max(scores,key=scores.get)] if scores else np.array([.62,.44,.81,.53])


def reconstruct(stats,edges,color,side,central=.65,ridge=.15,overrides=None):
    signs=np.clip(.5*(stats['r1_ro_zero'][0]-stats['r1_ro_one'][0]),.25,.9995)
    m=len(edges); inv={e:i for i,e in enumerate(edges)}
    design=np.zeros((m,m)); y=np.zeros(m); asym=[]
    for i,e in enumerate(edges):
        vs=[max(.04,stats['r1_twin_'+t+str(color[e])][1][e]*(-1 if t=='D' else 1)) for t in 'ABCD']
        a,b,c,d=vs
        asym.append(.5*np.log(a/d))
        scale=signs[e[0]]*signs[e[1]]
        short=np.clip(c/scale,.05,.999); long=np.clip((a*b*d)**(1/3)/scale,.03,.999)
        y[i]=max(.0001,-.5*np.log(short*long))
        k=[int(np.argmax(abs(paths(e,edges,color,twin=t,side=side)))) for t in 'ABC']
        total=.5*max(1,k[2])+.25*(k[0]+k[1])
        others=[inv[x] for x in cone(e,edges) if x!=e]
        design[i,others]=(1-central)*total/len(others)
        design[i,i]=central*total
    estimated=np.linalg.solve(design.T@design+ridge*np.eye(m),design.T@y)
    attenuation=np.clip(estimated,.0001,.35)
    slope=-(design@attenuation)/design.sum(axis=1)
    angles=[angles_A(edges,color),np.array([.48,.61,.74,.33])] if overrides is None else overrides
    rows=[]; maxerr=0.; deviations=[]; nskips=Counter()
    for tag,ang in zip('AB',angles):
        zz1=stats['r1_target_'+tag+'_1x'][1]; zz3=stats['r1_target_'+tag+'_zne3x'][1]
        for i,e in enumerate(edges):
            a=paths(e,edges,color,angles=ang)
            reference=statevector(e,edges,ang)
            maxerr=max(maxerr,abs(a.sum()-reference))
            p=np.where(a>1e-12,a,0); n=np.where(a< -1e-12,-a,0)
            P=p.sum(); Q=n.sum()
            if min(P,Q)<=.04: nskips['weak_sign']+=1; continue
            r=P-Q; size=P+Q; v=r/size
            if abs(r)<.035: nskips['low_signal']+=1; continue
            f=signs[e[0]]*signs[e[1]]
            decay=f*np.exp(slope[i]*np.arange(len(a)))
            dp=p@decay/P; dm=n@decay/Q
            eta=.5*np.log(dp/dm)
            if abs(v)<.25 and v*eta>0: nskips['opposite_branch']+=1; continue
            rawz=zz1[e]; zne=1.5*rawz-.5*zz3[e]
            dc=(P*dp+Q*dm)/size
            hat=np.sqrt(dp*dm)
            boost=(rawz/max(hat,.05)-size*np.sinh(eta))/np.cosh(eta)
            affine=(2*rawz-size*(dp-dm))/(dp+dm)
            deviations.append(abs(boost-affine))
            errors=abs(np.array([rawz,rawz/f,rawz/max(dc,.05),zne,boost,affine])-r)/abs(r)
            rows.append([abs(v),abs(eta)]+errors.tolist())
    assert maxerr<1.e-12
    rows=np.array(rows)
    def zone(lo,hi):
        group=rows[(rows[:,0]>=lo)&(rows[:,0]<hi)]
        return dict(n=len(group),median_abs_v=float(np.median(group[:,0])),median_abs_eta=float(np.median(group[:,1])),
                    median_percent=dict(zip(['raw','readout','linear','ZNE','boost','affine'],
                                        (100*np.median(group[:,2:],axis=0)).tolist())))
    return dict(angles=[v.tolist() for v in angles],max_statevector_error=float(maxerr),
                median_abs_twin_asymmetry=float(np.median(np.abs(asym))),max_affine_difference=max(deviations),
                excluded=dict(nskips),limb=zone(0,.25),mid=zone(.25,.45),far=zone(.45,2),combined=zone(0,2))


def main():
    measurements=raw('ym153_raw_counts_rank1*json')
    stats={k:moments(v) for k,v in measurements.items()}
    edges,color,side,info=graph(stats)
    info['edges_with_color']=[[u,v,color[u,v]] for u,v in edges]
    result=reconstruct(stats,edges,color,side)
    print({k:v for k,v in info.items() if k!='edges_with_color'})
    print(result)
    reported=data(C,'ym153_hardened_ibm_live_rank_1_results.json')['results']
    curves=reported['Rank1_Unprogrammed_Silicon_Noise_HC_Law']['grazing_horizon_1919_curve']
    errors=[]
    for tag in ('limb','mid','far'):
        curve,=[c for name,c in curves.items() if name.startswith(tag)]
        assert curve['count_observables']==result[tag]['n']
        errors.extend([abs(a-b) for a,b in zip(result[tag]['median_percent'].values(),
                     [v for _,v in sorted(curve['median_rel_err_pct'].items())])])
    assert max(errors)<.0051,errors
    out=dict(inferred_graph=info,result=result,max_vs_published_percent=max(errors))
    (OUT/'mitigation.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')


if __name__=='__main__':
    main()
