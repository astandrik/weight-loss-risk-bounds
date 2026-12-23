"""Independent checks suggested by the external review.

Exact witnesses for the six-arm example, a reconstruction of the Brier weighting
and the alternative proof with a single curve at interval endpoints. No optimizer
is imported. The old solver supplies six directions only, not their vertices or
the claimed six-arm error.
"""
import csv,json,sys
from pathlib import Path
from collections import Counter
from fractions import Fraction as Q
from itertools import product,combinations
from source import groups,SAMPLES,CELLS,save

def solve(A,b):
    a=[[Q(v)for v in r]+[Q(t)]for r,t in zip(A,b)]
    n=len(a)
    assert all(len(row)==n+1 for row in a)
    for j in range(n):
        k=next(i for i in range(j,n) if a[i][j])
        a[j],a[k]=a[k],a[j]
        pivot=a[j][j]
        a[j]=[v/pivot for v in a[j]]
        for i in range(n):
            if i!=j:
                a[i]=[z-a[i][j]*w for z,w in zip(a[i],a[j])]
    return [v[-1] for v in a]

def dot(x,y):
    assert len(x)==len(y)
    return sum(v*w for v,w in zip(x,y))

def point(panels,d):
    result=[Q()for k in d]
    cuts=[]
    for cell in panels:
        atoms=[Counter(r.loss() for r in arm) for arm in cell]
        order=sorted(set().union(*atoms),reverse=True)
        # List of all possible upper tails. The zero vector is the empty selection.
        tally=[0 for k in d]
        x=[Q() for k in d]; cap=Q(); cut='never'
        for t in order:
            tally=[k+c[t] for k,c in zip(tally,atoms)]
            vec=[Q(k,len(arm))for k,arm in zip(tally,cell)]
            if dot(vec,d)>cap:
                x=vec;cut=str(t);cap=dot(vec,d)
        result=[a+b/len(panels)for a,b in zip(result,x)]
        cuts.append(cut)
    return result,cuts

def six(folder):
    arms=['Control','Cur','GTE','MCTO','OAA','Res']
    key=[x for x in json.loads((folder/'proof_years.json').read_text())
         if x['year']==2007 and x['labels']==arms]
    assert len(key)==1
    cert=key[0]['cert']
    panels=groups(2007,arms)
    assert all(t.outcome()!=None for q in panels for a in q for t in a)
    targets=[sum(Q(sum(i.outcome()for i in g),len(g))for g in x)/6 for x in zip(*panels)]
    points,cuts=zip(*(point(panels,d)for _,d in cert['mixture']))
    signs=[1 if d>0 else -1 for d in cert['direction']]
    assert len(points)==len(signs)==len(targets)==6
    # Solve primal (weights, delta) and dual (direction, support) systems.
    primal=[list(x)+[k]for x,k in zip(zip(*points),signs)]+[[1]*6+[0]]
    dual=[list(x)+[-1]for x in points]+[signs+[0]]
    *alpha,delta=solve(primal,targets+[1])
    *d,h=solve(dual,[0]*6+[1])
    exact,_=point(panels,d)
    assert sum(alpha)==1 and min(alpha)>0
    assert sum(map(abs,d))==1 and all(a*b>0 for a,b in zip(d,signs))
    assert all(dot(x,d)==h for x in points) and h==dot(exact,d)
    assert 0<delta==dot(d,targets)-h
    assert all(t-dot(col,alpha)==s*delta for t,col,s in zip(targets,zip(*points),signs))
    assert Q(cert['lower'])<=delta<=Q(cert['upper'])
    out={'arms':arms,'target':list(map(str,targets)),'delta':str(delta),'dual':list(map(str,d)),
         'support':str(h),'vertices':[dict(weight=str(a),cuts=c,point=list(map(str,v)))
             for a,c,v in zip(alpha,cuts,points)]}
    return out

def brier():
    for y,g in SAMPLES:
        train=groups(4024-y,['Control'])
        test=groups(y,['Control',g])
        stats=[[],[]]
        for (ref,),(ctrl,_) in zip(train,test):
            def estimate(k):
                v=[t.outcome()for t in ref if t.outcome()is not None and
                   (k is None or (t.loss()>=Q(1,10))==k)]
                return Q(2*sum(v)+1,2*len(v)+2) if v else estimate(None)
            ans=[estimate(0),estimate(1)]
            base=estimate(None)
            vv=[[],[]]
            for mouse in ctrl:
                p=ans[mouse.loss()>=Q(1,10)]
                labels=(0,1) if mouse.outcome() is None else [mouse.outcome()]
                risks=[(p-label)**2-(base-label)**2 for label in labels]
                vv[0].append(min(risks));vv[1].append(max(risks))
            for k in (0,1):stats[k].append((len(ctrl),sum(vv[k])))
        for endpoint,x in zip(['low','high'],stats):
            a=sum(s/n for n,s in x)/6
            b=sum(s for n,s in x)/sum(n for n,s in x)
            yield dict(year=y,bound=endpoint,standardized=str(a),pooled=str(b),
                       standardized_value=float(a),pooled_value=float(b))

def alternative(I,A,B,e,v):
    # Make all nontrivial intervals strictly interior while preserving the strict
    # reverse inequalities. The common shift is a quarter of the smallest gap.
    end=sorted(set(x for interval in I for x in interval))
    eps=min([Q(y-x,4)for x,y in zip(end,end[1:])]or [Q(1)])
    boxes=[(a,b)if a==b else (a+eps,b-eps)for a,b in I]
    levels=sorted(set(x for interval in boxes for x in interval))
    def G(a,z):
        return max([Q()]+[v[i]-B[A[i]][a]-(e if y<z else int(y>z))
                           for i,(_,y)in enumerate(boxes)])
    fit={(a,z):G(a,z)for a,z in product(range(len(B)),levels)}
    success=all(fit[a,l]<=t<=fit[a,r]for t,a,(l,r)in zip(v,A,boxes))
    if not success:return False
    # Locate one abscissa in each interval by interpolation.
    def loc(a,l,r,t):
        if fit[a,l]==t:return Q(l)
        for x,y in zip(levels,levels[1:]):
            if l<=x<y<=r and fit[a,x]<t<=fit[a,y]:
                return x+(y-x)*(t-fit[a,x])/(fit[a,y]-fit[a,x])
        raise ArithmeticError('crossing not found')
    pts=[loc(a,l,r,t)for a,(l,r),t in zip(A,boxes,v)]
    for z in pts:
        if z in levels:continue
        x=max(k for k in levels if k<z);y=min(k for k in levels if k>z)
        for a in range(len(B)):
            fit[a,z]=((y-z)*fit[a,x]+(z-x)*fit[a,y])/(y-x)
    assert all(fit[a,z]==t and l<=z<=r for a,z,t,(l,r)in zip(A,pts,v,I))
    allx=sorted(set(pts+levels))
    for a in range(len(B)):
        high=Q()
        for z in allx:
            g=fit[a,z]
            assert 0<=g<=1 and high-g<=e
            high=max(g,high)
            assert all(g-fit[c,z]<=B[a][c] for c in range(len(B)))
    return True

def cases():
    from random import Random
    rng=Random(12976)
    tested=passed=0
    for _ in range(800):
        n=rng.randrange(2,8);m=rng.randrange(2,6)
        A=[rng.randrange(m)for i in range(n)]
        I=[tuple(sorted(rng.choices(range(5),k=2)))for i in A]
        B=[[Q(0 if i==j else rng.randrange(6),5)for i in range(m)]for j in range(m)]
        for h,i,j in product(range(m),repeat=3):B[i][j]=min(B[i][j],B[i][h]+B[h][j])
        e=Q(rng.randrange(5),4)
        v=[Q(rng.randrange(8),7)for i in A]
        target=all(v[i]-v[j]<=B[A[i]][A[j]]+(e if I[i]!=I[j] else 0)
                   for i,j in product(range(n),repeat=2)if I[i][1]<=I[j][0])
        assert target==alternative(I,A,B,e,v)
        tested+=1;passed+=target
    print('Alternative endpoint construction:',tested,'cases,',passed,'attainable')
    # Before shrinking, touching endpoints can be incorrectly treated as one point.
    assert alternative([(0,1),(1,2)],[0,0],[[Q()]],Q(1),[Q(1),Q()])
    assert not alternative([(1,1),(1,1)],[0,0],[[Q()]],Q(1),[Q(1),Q()])

if __name__=='__main__':
    assert __debug__
    folder=Path(sys.argv[1])
    cert=six(folder)
    print('C2007 exact optimum:',cert['delta'])
    with (folder/'C2007_joint.json').open('x')as f:
        json.dump(cert,f,sort_keys=True,indent=2)
        f.write('\n')
    v=save(folder/'brier_weights.csv',brier())
    with (folder/'binary.csv').open()as f:
        out={int(r['year']):r for r in csv.DictReader(f)}
    for x in v:
        assert float(out[x['year']]['change_brier_'+x['bound']])==x['standardized_value']
    print('C2009 Brier:',v[0]['standardized_value'],v[0]['pooled_value'])
    cases()
