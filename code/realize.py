"""Turn mixtures into a single joint marker placement and actual arm scores.

This audit materializes the existential interval step and checks the original
constraints. It uses neither the support solver nor its candidate risk means.
"""
from source import F, CELLS, groups, Path
from collections import defaultdict
from math import lcm
from bisect import bisect_left
import json,sys

def place(intervals,h):
    # Only the sorted height profile is needed, never animal identifiers.
    end=sorted(set(v for a in intervals for v in a))
    ranks={v:i for i,v in enumerate(end)}
    H=[F() for _ in end]
    for j,(l,u) in enumerate(intervals):
        H[ranks[u]]=max(H[ranks[u]],h[j])
    for j in range(1,len(H)): H[j]=max(H[j],H[j-1])
    places=[None]*len(h);segments=defaultdict(list)
    for j,(l,u) in enumerate(intervals):
        L,R=ranks[l],ranks[u]
        assert H[L]<=h[j]<=H[R]
        if L==R:places[j]=l
        else:
            k=max(L+1,bisect_left(H,h[j]))
            assert k<=R and H[k-1]<=h[j]<=H[k]
            segments[k].append(j)
    for k,grp in segments.items():
        for t,i in enumerate(sorted(grp,key=lambda i:(h[i],i)),1):
            places[i]=end[k-1]+(end[k]-end[k-1])*F(t,len(grp)+1)
    assert all(l<=z<=u for (l,u),z in zip(intervals,places))
    return places

def actual(rec,spec):
    cert=rec['cert'];m=len(rec['labels'])
    b=F(cert['b']);e=F(cert['e'])
    a=min(1-b,e);c=1-a-b
    weights=cert['mixture']
    lo,hi=[list(map(F,rec[k]))for k in ('lo','hi')]
    offset=[b*sum(F(w)for w,v in weights if v[j]>0) for j in range(m)]
    if cert['kind']=='drift':
        assert b==a==0
        b=F(cert['upper']);c=1-b
    strata=[]
    avg=[F() for _ in range(m)]
    for panel in spec:
        group=[];bounds=[];totals=defaultdict(list)
        ns=[len(arm)for arm in panel]
        den=lcm(*ns)
        for j,pts in enumerate(panel):
            for l,u in pts:
                if l==u:totals[l].append(len(bounds))
                bounds.append((l,u));group.append(j)
        n=len(bounds);h=[F()for _ in bounds];q=h.copy()
        for frac,d in weights:
            w=F(frac)
            v=[d[i]*(den//ns[i])for i in group]
            selected=[u if k>0 else l for k,(l,u)in zip(v,bounds)]
            values=defaultdict(int)
            for key,s in zip(selected,v):values[key]+=s
            top=acc=0;cut=None
            for key in sorted(values,reverse=True):
                acc+=values[key]
                if acc>top:top,cut=acc,key
            if cut is not None:
                for i,loc in enumerate(selected):
                    if loc>=cut:h[i]+=w
            if a>0:
                for i,(l,u) in enumerate(bounds):
                    if l==u:
                        if sum(v[k]for k in totals[l])>0:q[i]+=w
                    elif v[i]>0:q[i]+=w
        places=place(bounds,h)
        ordered=sorted(range(n),key=places.__getitem__)
        # Common part, plus a constant for each arm. Ties give one value.
        f=[c*p+a*s for p,s in zip(h,q)]
        peak=F()
        for j,i in enumerate(ordered):
            assert 0<=f[i]<=1-b and f[i]+e>=peak
            peak=max(peak,f[i])
            if j>0 and places[i]==places[ordered[j-1]]:assert f[i]==f[ordered[j-1]]
            if j>0:assert h[i]>=h[ordered[j-1]]
            avg[group[i]]+=f[i]/(len(spec)*ns[group[i]])
        strata.append((f,places,group,ns))
    if cert['kind']=='drift':
        offset=[max(0,l-z)for z,l in zip(avg,lo)]
    assert min(offset)>=0 and max(offset)<=b
    # Linear interpolation of the points within each arm preserves the box, all
    # ordered drop bounds and the constant offsets. Evaluate the achieved means.
    means=[F() for _ in range(m)]
    for f,places,group,ns in strata:
        for v,j in zip(f,group):
            means[j]+=(v+offset[j])/(len(spec)*ns[j])
    gap=max([F(0)]+[max(l-x,x-u)for l,x,u in zip(lo,means,hi)])
    if cert['kind']=='drift':assert gap==0
    else:assert F(cert['lower'])<=gap<=F(cert['upper'])
    return means

def main(dest):
    n=0;flex=0;pts=0
    for fn in ('proof_fit.json','proof_years.json'):
        cache={}
        for v in json.loads((dest/fn).read_text()):
            tag=v.get('sample','paired')
            key=(v['year'],tag,tuple(v['labels']))
            if key not in cache:
                group=groups(v['year'],v['labels'],landmark=760 if tag=='day760'else 730,
                             missing=tag in ('both','alive'))
                def iv(r):
                    if tag in ('bin5','bin10'):
                        k=20 if tag=='bin5'else 10
                        q=F(r.loss()*k//1,k)
                        return q,q
                    return r.bounds(F(1,2)if tag in ('both','round')else F())
                cache[key]=[[[iv(r)for r in arm]for arm in panel]for panel in group]
            spec=cache[key]
            actual(v,spec)
            n+=1;pts+=sum(len(arm)for panel in spec for arm in panel)
            flex+=sum(int(l<u)for panel in spec for arm in panel for l,u in arm)
    print('PASS: explicitly realized',n,'mixtures,',pts,'row occurrences,',flex,'nondegenerate intervals')
    assert n==428
    # Deliberately violate the order at a shared endpoint.
    try:place([(F(0),F(1)),(F(1),F(2))],[F(1),F(0)])
    except AssertionError:pass
    else:raise AssertionError('touching-endpoint error not detected')
if __name__=='__main__':main(Path(sys.argv[1]))
