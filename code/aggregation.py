"""Design criterion. Finite enumeration uses weak orders and whole score curves.
The measured-data implementation uses exact proportionality of summary columns.
Nothing in the design criterion uses a mortality outcome.
"""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from itertools import product,combinations
from functools import lru_cache
from pathlib import Path
import sys
from row_region import orders,realized
from source import SAMPLES,save
from check_rows import build,rows

def design(A,L,U,P,W):
    """P is a list of strata. Every sparse row of W is supported on one arm."""
    out=[]
    weights=[defaultdict(Q) for _ in A]
    for k,w in enumerate(W):
        assert len({A[i]for i in w})==1 and all(v>0 for v in w.values())
        for i,v in w.items():
            weights[i][k]+=v
    assert all(weights)
    for ids in P:
        tie=defaultdict(list)
        for i in ids:
            tie[(A[i],L[i],U[i],None if L[i]==U[i] else i)].append(i)
        reps={}
        for group in tie.values():
            v=defaultdict(Q)
            for i in group:
                for k,m in weights[i].items():
                    v[k]+=m
            size=sum(v.values())
            reps[group[0]]={k:m/size for k,m in v.items()}
        order=[]
        for i,j in combinations(reps,2):
            if U[i]<=L[j] or U[j]<=L[i]:
                if A[i]==A[j]:
                    order.append((i,j,reps[i]==reps[j]))
                elif U[i]==L[j]==L[i]==U[j]:
                    out.append(('cross',i,j))
        out.extend(('within',i,j)for i,j,ok in order if not ok)
    return out

def vector(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])

def dot(a,b):return sum(x*y for x,y in zip(a,b))

def hull(z):
    """Andrew's monotone chain, integer arithmetic."""
    def det(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    vs=sorted(set(z))
    def chain(points):
        q=[]
        for t in points:
            while len(q)>=2 and det(q[-2],q[-1],t)<=0:q.pop()
            q.append(t)
        return q
    return tuple(chain(vs)[:-1]+chain(vs[::-1])[:-1])

@lru_cache(maxsize=None)
def image(rows,grid):
    """Linear projection of the integral vertices, raw row normalizers suppressed."""
    a=rows[0]
    b=next((x for x in rows if any(vector(a,x))),None)
    if not b:return min(dot(a,z)for z in grid),max(dot(a,z)for z in grid)
    n=vector(a,b)
    if all(dot(n,w)==0 for w in rows):
        return hull((dot(a,z),dot(b,z))for z in grid)
    # Full column rank, so the projection is injective. Attainable lattice points
    # here are all lattice points in the feasible hull (also directly tested).
    return grid

def test():
    # Endpoint orderings on a 3-point grid, all two-arm labellings, every
    # additional binary subgroup, and a nonproportional positive weighting.
    levels=[(i,j)for i in range(3)for j in range(i,3)]
    # Units of 1/2, every allocation for totals 1/2 and 1. Include saturated cases.
    totals=[[(1,0),(0,1)],[(2,0),(1,1),(0,2)],[(2,1),(1,2),(2,2)]]
    sizes=Counter()
    raw_matrices=set();normalized_matrices=set()
    designs=0
    for A in product(range(2),repeat=3):
        def separate(w):
            return tuple(tuple((a==c)*v for a,v in zip(A,w))for c in sorted(set(A))
                         if any(a==c and v for a,v in zip(A,w)))
        base=(2,3,5)
        extras=[tuple(x*y for x,y in zip(base,m)) for m in product(range(2),repeat=3)]
        extras += [(1,1,1),(7,3,0)]
        for I in product(levels,repeat=3):
            L,U=zip(*I)
            outcomes={}
            for b,e in (p for grp in totals for p in grp):
                literal=frozenset().union(*(realized(o,A,b,e)for o in orders(I)))
                assert literal
                outcomes[b,e]=literal
            for w in extras:
                W=tuple(dict.fromkeys(separate(base)+separate(w)))
                raw_matrices.add((A,I,W))
                norm=tuple(tuple(Q(x,sum(row))for x in row)for row in W)
                normalized_matrices.add((A,I,norm))
                sparse=[{i:q for i,q in enumerate(row)if q} for row in W]
                issues={q[0]for q in design(A,L,U,[range(3)],sparse)}
                sizes[tuple(sorted(issues))]+=1
                for group in totals[:2]:
                    for p,q in combinations(group,2):
                        eq=image(W,outcomes[p])==image(W,outcomes[q])
                        assert eq==(not issues),(I,A,W,p,q,issues,eq)
                        designs+=1
                if not issues:
                    assert len({image(W,outcomes[p])for p in totals[1]+totals[2]})==1
    assert len(sizes)==4 and sum(sizes.values())==17280 and designs==69120
    assert len(raw_matrices)==10368 and len(normalized_matrices)==9936
    print('Comparisons with repeats:',designs,'generated cases:',sum(sizes.values()),dict(sizes))
    print('Distinct arm, interval and ordered matrix tuples:',len(raw_matrices),'raw,',
          len(normalized_matrices),'after row normalization.')
    # Coverage, arm purity and merging repeated records all matter.
    for wrong in [[{0:1}],[{0:1,1:1}]]:
        try:design((0,1),(0,0),(0,0),[[0,1]],wrong)
        except AssertionError:continue
        raise AssertionError('outside-domain input accepted')
    assert not design((0,0),(1,1),(1,1),[[0,1]],[{0:1},{1:1}])
    assert not design((0,0),(1,1),(2,2),[[0,1]],[{0:1},{1:1}])
    assert design((0,0),(0,1),(1,2),[[0,1]],[{0:1},{1:1}])
    assert not design((0,0),(0,1),(1,2),[[0],[1]],[{0:1},{1:1}])
    # If the single statistic combines both arms, a tie need not matter.
    assert image(((1,1,0),),frozenset([(0,0,0),(2,2,0)]))==image(((1,1,0),),frozenset(product(range(3),repeat=3)))
    print('Coverage, pure arms, collapsed singleton, overlap, touch, separate-stratum and mixed-mean controls passed.')

def measured():
    for year,arm in SAMPLES:
        for uncertain in [0,1]:
            _,A,w,_,m,z,P,L,U,_=build(year,uncertain)
            for name in ['all','loss','overlap','site']:
                W=rows(A,w,m,z,P,name)
                issues=Counter(a for a,i,j in design(A,L,U,P,W))
                assert (issues['cross']>0)==(not uncertain)
                assert (issues['within']>0)==(name in ('loss','overlap'))
                yield dict(year=year,split=uncertain,design=name,targets=len(W),
                   tied_pairs=issues['cross'],nonparallel_pairs=issues['within'],sum_only=int(not issues))

def bin_support():
    for year,arm in SAMPLES:
        _,A,w,_,_,loss,panels,L,U,_=build(year,1)
        for a in [0,1]:
            p=[i for i in range(len(A))if A[i]==a]
            low=[i for i in p if loss[i]<Q(1,10)]
            high=[i for i in p if loss[i]>=Q(1,10)]
            w0=sum(w[i]for i in low);w1=1-w0
            assert w1==sum(w[i]for i in high) and 0<w0<1
            common=0
            exact=0
            for cell in panels:
                left=sum((w[i]for i in cell if i in low),Q())/w0
                right=sum((w[i]for i in cell if i in high),Q())/w1
                common+=min(left,right)
                # Support of a shared monotone score, by enumerating the best upper tail.
                weights={i:(w[i]/w0 if i in low else -w[i]/w1)for i in cell if A[i]==a}
                net=defaultdict(Q)
                for i,v in weights.items():net[U[i] if v>0 else L[i]]+=v
                best=q=Q()
                for k in sorted(net,reverse=True):
                    q+=net[k]
                    best=max(best,q)
                exact+=best
            assert 1-exact==common and 0<common<=1
            diff=common/20
            yield dict(year=year,arm=arm if a else 'Control',shared=str(common),
                       common=float(common),b_only=float(exact),e_only=float(exact+diff),
                       diff_exact=str(diff),difference=float(diff))

if __name__=='__main__':
    assert __debug__
    test()
    folder=Path(sys.argv[1])
    save(folder/'aggregation.csv',measured())
    save(folder/'support_bins.csv',bin_support())
