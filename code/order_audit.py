"""Independent small checks for interval positions and two-coordinate witnesses.

Run with ordinary Python, no scientific dependencies and no patient-level records.
Integer scaling only. The first check enumerates full functions. The second uses
all bounded fitted lattice vectors on each selected finite order.
"""
from functools import lru_cache
from itertools import combinations, product
from collections import Counter
from fractions import Fraction as Q
from random import Random
from pathlib import Path
import csv
import sys

@lru_cache(None)
def rankings(I):
    # Endpoints at 0,4,8. Three slots between consecutive endpoints suffice.
    def order(z):
        return tuple(sorted(set(z)).index(t) for t in z)
    positions=(range(4*l,4*r+1) for l,r in I)
    return set(map(order,product(*positions)))

@lru_cache(None)
def fullmaps(levels,B,e):
    arms=range(len(B))
    layer=[z for z in product(range(3),repeat=len(B))
           if all(z[a]-z[b]<=B[a][b] for a in arms for b in arms)]
    return [x for x in product(layer,repeat=levels)
            if all(x[l][a]-x[r][a]<=e for a in arms for l,r in combinations(range(levels),2))]

@lru_cache(None)
def image(order,A,B,e):
    return {tuple(f[t][a]for t,a in zip(order,A)) for f in fullmaps(max(order)+1,B,e)}

def directional():
    # Asymmetry, a pair at zero cost in both directions and a three-node path.
    matrices=[((0,0,1),(1,0,2),(2,1,0)), ((0,0,2),(0,0,2),(1,1,0)),
              ((0,1,2),(1,0,1),(2,1,0))]
    inp=[(s,t) for s in range(3) for t in range(s,3)]
    count=ok=0
    for B in matrices:
        assert all(B[i][j]<=B[i][k]+B[k][j] for i,j,k in product(range(3),repeat=3))
        for e,A in product(range(3),[(0,1,2),(0,1,0),(0,0,0)]):
            for I in product(inp,repeat=3):
                possible=set().union(*(image(k,A,B,e) for k in rankings(I)))
                rule=[(i,j,B[A[i]][A[j]]+(e if I[i]!=I[j] else 0))
                      for i,j in product(range(3),repeat=2)if I[i][1]<=I[j][0]]
                theory={v for v in product(range(3),repeat=3)
                        if all(v[i]-v[j]<=d for i,j,d in rule)}
                assert possible==theory,(B,e,A,I,possible^theory)
                count+=27
                ok+=len(possible)
    print('Directed full-curve checks:',count,'feasible',ok)
    assert count==157464

@lru_cache(None)
def vectors(n,edges):
    return tuple(x for x in product(range(5),repeat=n)
                 if all(x[i]-x[j]<=d for i,j,d in edges))

def transfer(x,edges,delta):
    # Return twice the new vector, in the same units as the original grid.
    y=[max(0,2*z-delta)for z in x]
    for i,j,d in edges:
        y[j]=max(y[j],2*x[i]-2*d-delta)
    assert all(abs(z-2*r)<=delta and 0<=z<=8 for z,r in zip(y,x))
    assert all(y[i]-y[j]<=2*d for i,j,d in edges)
    return max(abs(z-2*r)for z,r in zip(y,x))

def test_case(A,I,S,W,T):
    # All columns here have positive mass. Equal singletons of one arm have
    # already been combined. Raw rows are unnormalized positive integer counts.
    n=len(A)
    idx=range(n)
    pairs=[(i,j) for i in idx for j in idx if i!=j and S[i]==S[j] and I[i][1]<=I[j][0]]
    assert all(sum(w)>0 and len({a for a,z in zip(A,w)if z})==1 for w in W)
    assert all(any(w[i]for w in W)for i in idx)
    def codes(b):
        return tuple((i,j,b*(A[i]!=A[j])+(T-b)*((j,i)not in pairs))for i,j in pairs)
    feasible=[vectors(n,codes(b))for b in range(T+1)]
    witnesses=set()
    for i,j in pairs:
        if A[i]!=A[j]:
            if (j,i)not in pairs:continue
            for r in W:
                if not r[i]:continue
                for s in W:
                    if not s[j]:continue
                    weight=tuple(sum(s)*u-sum(r)*v for u,v in zip(r,s))
                    witnesses.add(('cross',weight))
        else:
            assert (j,i)not in pairs
            for r,s in product(W,repeat=2):
                det=r[i]*s[j]-r[j]*s[i]
                if det<=0:continue
                weight=tuple((s[i]+s[j])*u-(r[i]+r[j])*v for u,v in zip(r,s))
                assert weight[i]==det and weight[j]==-det
                witnesses.add(('within',weight))
    results=Counter()
    for case,w in witnesses:
        def support(V):
            return max(sum(c*v for c,v in zip(w,x)) for x in V)
        h=[support(V)for V in feasible]
        diff=h[1]-h[0]
        assert all(y-x==diff for x,y in zip(h,h[1:]))
        assert (diff>0 if case=='cross' else diff<0)
        if case=='cross':
            overlap=sum(min(w[i],-w[j])for i,j in pairs
                       if (j,i) in pairs and w[i]>0 and w[j]<0)
            assert diff==overlap
        else:
            assert -diff>=max(min(w[i],-w[j])for i,j in pairs)
        results[case]+=1
    for b,c in combinations(range(T+1),2):
        assert b<c
        for old,new in ((b,c),(c,b)):
            edges=codes(new)
            for v in feasible[old]:
                deviation=transfer(v,edges,c-b)
                results['transfers']+=1
                if deviation==c-b:results['contact']+=1
    if not witnesses:results['invariant']+=1
    return results

def certificates():
    # Include explicit extremal designs, disjoint strata and random four-point designs.
    tests=[]
    ident=[[1,0],[0,1]]
    for A,I in [([0,0],[(0,0),(1,1)]),([0,1],[(0,0),(0,0)])]:
        tests.append((A,I,[1,1],ident,4))
    tests.append(([0,0],[(0,0),(1,1)],[0,1],ident,4))
    tests.append(([0,0],[(0,1),(1,2)],[0,0],[[2,3],[4,6]],4))
    rng=Random(20261223)
    while len(tests)<100:
        n=4
        A=[rng.randrange(3)for _ in range(n)]
        S=[rng.randrange(2)for _ in range(n)]if len(tests)%3==1 else [0]*n
        I=[tuple(sorted(rng.choices(range(3),k=2)))for _ in range(n)]
        if any(A[i]==A[j] and S[i]==S[j] and I[i]==I[j] and I[i][0]==I[i][1]
               for i,j in combinations(range(n),2)):continue
        W=[]
        for a in sorted(set(A)):
            W.append([rng.randrange(1,7)if a==x else 0 for x in A])
            row=[rng.randrange(5)if a==x else 0 for x in A]
            if sum(row):W.append(row)
        tests.append((A,I,S,W,rng.randrange(1,5)))
    totals=Counter()
    for case in tests:totals.update(test_case(*case))
    assert all(totals[k]>0 for k in ('within','cross','invariant','transfers'))
    # Sharp bound in both classes: a forced gap of four must be reduced to zero.
    for A in ([0,0],[0,1]):
        witness=(4,0)
        edge=((0,1,0),) if A[0]==A[1] else ((0,1,0),(1,0,0))
        assert transfer(witness,edge,4)==4
        assert all(max(4-x,y)>=2 for x,y in vectors(2,edge))
    print('One hundred designs. Two-summary affine support and envelope controls:',dict(totals))

def observed(folder):
    # Two rows in the same treatment arm after ties are split. A signed contrast
    # with norm two gives a *lower* bound on separation of the projected sets.
    with (folder/'support_bins.csv').open()as f: data=list(csv.DictReader(f))
    assert len(data)==4
    for x in data:
        lower=Q(x['diff_exact'])/2
        assert 0<lower<=Q(1,40)
        assert lower==Q(x['shared'])/40
        print(x['year'],x['arm'],'distance lower %.5f upper 2.50000 pp'%(100*lower))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    directional()
    certificates()
    observed(Path(sys.argv[1]))
