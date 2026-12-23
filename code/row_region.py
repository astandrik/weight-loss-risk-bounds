"""Compatibility of one predicted value per record. Exact arithmetic. Independent of
region.py and the original projection algorithms. Each call handles one stratum.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from functools import lru_cache

def check_cost(B):
    A = range(len(B))
    return (all(len(row)==len(B) for row in B)
            and all(B[i][i]==0 for i in A)
            and all(0<=B[i][j]<=B[i][k]+B[k][j] for i,j,k in product(A,repeat=3)))

def conditions(intervals, arms, B, e):
    """Directed constraints (i,j,c) mean v_i - v_j <= c. Tighten forced ties."""
    assert len(intervals)==len(arms) and e>=0 and check_cost(B)
    for i,(l,u)in enumerate(intervals):
        assert l<=u
        for j,(a,b)in enumerate(intervals):
            if i!=j and u<=a:
                yield i,j,B[arms[i]][arms[j]]+(0 if l==u==a==b else e)

def place(I, arms, v, B, e):
    """Realize free marker locations satisfying all score-implied strict precedences."""
    n=len(I)
    assert len(v)==len(arms)==n and e>=0 and check_cost(B)
    lo=[x[0] for x in I]; high=[x[1] for x in I]
    assert all(l<=u for l,u in I)
    for j,(l,u) in enumerate(I):
        for i in range(n):
            if v[j]-v[i] > e+B[arms[j]][arms[i]]:
                assert I[i][0]<u
                lo[j]=max(lo[j],I[i][0])
    points=sorted(set(lo+high))
    # Use a finite common mesh, (n+1) equal subintervals per gap, to realize ties.
    after=dict(zip(points,points[1:]))
    out=list(lo)
    for t in set(lo):
        single=[i for i in range(n) if lo[i]==high[i]==t]
        assert all(I[i][0]==t for i in single)
        ids=sorted((i for i in range(n) if lo[i]==t<high[i]),key=lambda i:(v[i],i))
        for k,i in enumerate(ids,1):
            out[i]=t+(after[t]-t)*Q(k,n+1)
    assert all(l<=z<=u for z,(l,u)in zip(out,I))
    return out

def functions(z,arms,v,B,e):
    # One value for every arm at every chosen abscissa. Interpolate linearly between them.
    levels=sorted(set(z))
    scores=[]
    for a in range(len(B)):
        at={}; peak=0
        for x in levels:
            at[x]=max([0]+[v[i]-B[k][a]-(e if z[i]<x else 0)
                           for i,k in enumerate(arms) if z[i]<=x])
            assert 0<=at[x]<=1 and peak-at[x]<=e
            peak=max(peak,at[x])
        scores.append(at)
    for x in levels:
        for i,j in product(range(len(B)),repeat=2):
            assert scores[i][x]-scores[j][x]<=B[i][j]
    assert all(scores[k][z[i]]==v[i] for i,k in enumerate(arms))
    return scores

def witness(I,arms,v,B,e):
    assert all(0<=p<=1 for p in v)
    assert all(v[i]-v[j]<=c for i,j,c in conditions(I,arms,B,e))
    z=place(I,arms,v,B,e)
    return z,functions(z,arms,v,B,e)

# Independent exhaustive enumeration of attainable vectors on a 3-point probability grid.
@lru_cache(None)
def orders(I,discrete=False):
    # Three rows need at most three interior values per gap.
    grid=range(0,9,4 if discrete else 1)
    choices=[[x for x in grid if 4*l<=x<=4*u] for l,u in I]
    def key(z):
        k={x:i for i,x in enumerate(sorted(set(z)))}
        return tuple(k[t]for t in z)
    return tuple(sorted(set(key(z)for z in product(*choices))))

@lru_cache(None)
def feasible_maps(levels,b,e):
    vals=range(3)
    return tuple(x for x in product(vals,repeat=2*levels)
        if all(abs(x[2*i]-x[2*i+1])<=b for i in range(levels))
        and all(x[2*i+a]-x[2*j+a]<=e for i,j in combinations(range(levels),2)
                for a in [0,1]))

@lru_cache(None)
def realized(order,arms,b,e):
    return frozenset(tuple(g[2*i+a]for i,a in zip(order,arms))
                     for g in feasible_maps(1+max(order),b,e))

def test():
    grid=range(3);sets=[(i,j)for i in grid for j in grid if i<=j]
    vectors=set(product(grid,repeat=3))
    checked=accepted=0
    for I in product(sets,repeat=3):
        names=orders(I)
        for arms,b,e in product(product(range(2),repeat=3),grid,grid):
            B=((0,b),(b,0))
            cons=list(conditions(I,arms,B,e))
            implied={v for v in vectors if all(v[i]-v[j]<=c for i,j,c in cons)}
            literal=set().union(*(realized(name,arms,b,e)for name in names))
            assert literal==implied,(I,arms,b,e,literal^implied)
            checked+=27;accepted+=len(implied)
    print('direct weak-order enumeration:',checked,'triples,',accepted,'feasible')
    assert checked==419904
    # Full construction with non-symmetric costs: difference of offsets plus a metric.
    import random
    rng=random.Random(371)
    total=0;amb=0
    for _ in range(2000):
        n=rng.randint(2,11);m=rng.randint(1,5)
        I=tuple(rng.choice(sets) for i in range(n))
        A=tuple(rng.randrange(m)for i in range(n))
        offsets=[rng.randrange(4)for j in range(m)]
        B=tuple(tuple(Q(4+offsets[i]-offsets[j],10) if i!=j else 0 for j in range(m))for i in range(m))
        e=Q(rng.randrange(6),10)
        cons=list(conditions(I,A,B,e))
        v=[Q(rng.randrange(11),10)for i in range(n)]
        # Lower the largest conflicting entries to produce a feasible vector.
        original=list(v)
        for i,j,t in cons:v[i]=min(v[i],original[j]+t)
        z,maplist=witness(I,A,v,B,e)
        total+=1;amb+=sum(int(l<u)for l,u in I)
    print('verified actual continuous placements:',total,'systems,',amb,'flexible rows')
    # Without free positions, or without triangle inequalities, pairwise constraints can fail.
    I=((0,0),(1,1),(0,1));A=(0,0,0);v=(0,2,1)
    assert not any(v in realized(r,A,0,0) for r in orders(I,True))
    assert any(v in realized(r,A,0,0) for r in orders(I))
    B=((0,0,1),(0,0,0),(1,0,0))
    assert not check_cost(B)
    # At a common point scores of 0 and 1 in arms 0 and 2 obey their pairwise
    # bound, but no extension to arm 1 (tied with each) exists.
    print('Discrete and nonmetric controls passed.')
if __name__=='__main__':test()
