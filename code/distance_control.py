"""Small independent Hausdorff calculations by convex hull membership.

The two-arm regions use only direct enumeration of whole score curves and
latent ranks from row_region. The right side uses single-arm order cones.
Heights are scaled by two. Fixed-position difference inequalities have
integer vertices at this scale. We project, take the hull and solve nearest-
point problems directly, avoiding the proof's mixture and support formula.
"""
from itertools import product
from random import Random
import numpy as np
from scipy.optimize import linprog
from row_region import orders,realized

def projected(W,X):
    x=np.array(sorted(X),dtype=float)/2
    y=x@W.T
    return np.unique(y,axis=0)

def distance(larger,smaller):
    k=len(smaller)
    a=np.vstack([smaller.T,-smaller.T])
    a=np.column_stack([a,-np.ones(len(a))])
    answer=0
    for q in larger:
        if np.any(np.all(smaller==q,axis=1)):continue
        sol=linprog([0.]*k+[1.],A_ub=a,b_ub=np.r_[q,-q],
                   A_eq=np.array([[1.]*k+[0.]]),b_eq=[1.],bounds=(0,None),method='highs')
        assert sol.success
        answer=max(answer,sol.fun)
    return answer

def calc(I,A,W,b,e):
    def region(u,v):
        vectors=set().union(*(realized(x,A,u,v)for x in orders(I)))
        return projected(W,vectors)
    full=region(0,b+e)
    restricted=region(b,e)
    observed=distance(full,restricted)
    contained=distance(restricted,full)
    scales=[]
    for h in sorted(set(A)):
        ix=[i for i in range(3)if A[i]==h]
        sub=W[:,ix];sub=sub[sub.sum(axis=1)>0]
        def forced(i,j):
            return I[ix[i]][1]<=I[ix[j]][0]
        rel=[(i,j)for i,j in product(range(len(ix)),repeat=2)if forced(i,j)]
        free={v for v in product([0,2],repeat=len(ix))
              if all(v[i]==v[j]for i,j in rel if forced(j,i))}
        ordered={v for v in free if all(v[i]<=v[j]for i,j in rel)}
        scales.append(distance(projected(sub,free),projected(sub,ordered)))
    return observed,contained,max(scales)*b/2

def cases():
    rand=Random(6083)
    for _ in range(60):
        while True:
            a=tuple(rand.randrange(2)for _ in range(3))
            I=tuple(tuple(sorted(rand.choices(range(3),k=2))) for _ in a)
            if len(set(a))==2 and not any(i!=j and a[i]!=a[j] and
               I[i][0]==I[i][1]==I[j][0]==I[j][1]for i,j in product(range(3),repeat=2)):break
        weights=[]
        for h in [0,1]:
            row=np.array([int(v==h)*rand.randint(1,4)for v in a])
            weights.append(row/row.sum())
            if rand.randrange(4):
                row=np.array([int(v==h)*rand.randint(0,4)for v in a])
                if row.sum()>0: weights.append(row/row.sum())
        yield I,a,np.stack(weights)

if __name__=='__main__':
    assert __debug__
    n=nonzero=0
    for I,A,W in cases():
        for b,e in ((1,0),(1,1),(2,0)):
            actual,wrong,expected=calc(I,A,W,b,e)
            assert wrong<1e-8 and abs(expected-actual)<1e-8
            n+=1;nonzero+=int(actual>1e-8)
    assert 0<nonzero<n
    # Removal of the no-cross-tie assumption changes containment.
    r,s,t=calc(((0,0),(0,0),(1,1)),(0,1,1),np.eye(3),2,0)
    assert s>.49
    print('PASS:',n,'direct hull comparisons,',nonzero,'positive, cross-arm tie control rejected.')
