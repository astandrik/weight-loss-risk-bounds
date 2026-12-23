"""Independent tests against alternative formulations of the envelope and projection."""
from source import *
from region import Region,ordinary,observed,solve
from itertools import combinations,product
from scipy import sparse
from scipy.optimize import linprog
import numpy as np
import random,math
from collections import defaultdict

def direct(gs):
    # Fit sorted scores on actual fixed supports with no access to support-function code.
    m=len(gs[0])
    n=sum(len({p.loss()for arm in s for p in arm}) for s in gs)
    a=[];b=[];w=[];tar=np.zeros((m,n))
    lo=np.zeros(m);hi=np.zeros(m)
    base=0;ns=len(gs)
    for panel in gs:
        z=sorted({t.loss()for arm in panel for t in arm})
        index={v:i+base for i,v in enumerate(z)}
        for g,arm in enumerate(panel):
            for t in arm:
                tar[g,index[t.loss()]]+=1/(ns*len(arm))
                lo[g]+=int(t.age<=1000 and t.death)/(ns*len(arm))
                hi[g]+=int(t.age<1000 or (t.age==1000 and t.death))/(ns*len(arm))
        for j in range(base,base+len(z)-1):
            l=len(w)//2
            a.extend([l,l]);b.extend([j,j+1]);w.extend([1.,-1.])
        base+=len(z)
    A=sparse.csr_matrix((w,(a,b)),shape=(n-ns,n+1))
    c=np.zeros(n+1);c[-1]=1.
    B=np.column_stack([np.vstack([tar,-tar]),-np.ones(2*m)])
    M=sparse.vstack([A,B],format='csr')
    rhs=np.r_[np.zeros(A.shape[0]),hi,-lo]
    sol=linprog(c,A_ub=M,b_ub=rhs,bounds=(0,1),method='highs-ipm',options={'primal_feasibility_tolerance':1e-9})
    assert sol.success and max(M@sol.x-rhs)<1e-7
    return sol.fun

def brute(v,inter,b,e,unique,antichain):
    # For a fixed order of all realized marker values, variables are all group-by-rank scores.
    # Enumerate every feasible weak order when markers have a finite number of locations.
    m=len(v);points=[q for a in inter for q in a]
    z=sorted({k for x in points for k in x})
    grid=z+[x+(y-x)*F(i,len(points)+1) for x,y in zip(z,z[1:])for i in range(1,len(points)+1)]
    if unique=='discrete':grid=z
    pool=[tuple(t for t in grid if l<=t<=u) for l,u in points]
    if antichain:
        # When same-cell observations are exact, a single observed order is enough.
        assert all(len(seq)==1 for seq in pool)
    weights=[u/len(a)for u,a in zip(v,inter)for _ in a]
    arm=[j for j,a in enumerate(inter)for _ in a]
    orders=set()
    for values in product(*pool):
        rank={val:i for i,val in enumerate(sorted(set(values)))}
        orders.add(tuple(rank[x]for x in values))
    val=-np.inf
    for order in orders:
        n=1+max(order)
        obj=np.zeros(n*m)
        for j,t,wt in zip(arm,order,weights):obj[n*j+t]-=wt
        A=[];B=[]
        def constraint(i,j,const):
            v=np.zeros(n*m)
            v[i]=1.;v[j]=-1.
            A.append(v);B.append(float(const))
        for i in range(m):
            for x,y in combinations(range(n),2):constraint(i*n+x,i*n+y,e)
        for i,j in combinations(range(m),2):
            for k in range(n):
                constraint(i*n+k,j*n+k,b);constraint(j*n+k,i*n+k,b)
        res=linprog(obj,A_ub=A,b_ub=B,bounds=(0,1),method='highs-ipm')
        assert res.success
        val=max(val,-res.fun)
    return val,len(orders)

def models():
    rng=random.Random(692327)
    num=0;nn=0;err=0.
    for typ in ['exact','uncertain']:
        for _ in range(52):
            m=rng.choice([2,3])
            points=tuple(tuple((F(x),F(x))for x in rng.choices(range(3),k=1+(j==0 or (j==1 and m==2))))for j in range(m))
            if typ=='uncertain':
                points=tuple(tuple((a,b+1)if j==0 else (a,b)for j,(a,b)in enumerate(arm))for arm in points)
            region=Region([points])
            w=tuple(rng.choice([-4,-2,-1,1,2,3])for _ in range(m))
            b=rng.choice([F(0),F(1,3),F(1,2),F(1)])
            e=rng.choice([F(0),F(1,5),F(2,3),F(1)])
            val,n=brute(w,points,b,e,'continuous',typ=='exact')
            ref=sum(j*q for j,q in zip(w,region.maximum(w,b,e)))
            err=max(err,abs(val-ref));num+=1;nn+=n
    assert err<1e-9
    print('Full score LP:',num,'tests and',nn,'feasible orders. Max gap %.3g'%err)
    # Endpoints alone fail to give the unrestricted part when a free interior point matters.
    iv=(((F(0),F(1)),),((F(0),F(0)),(F(1),F(1))))
    full=brute((1,-1),iv,0,1,'continuous',False)[0]
    disc=brute((1,-1),iv,0,1,'discrete',False)[0]
    assert (full,disc)==(1,.5)
    print('Continuous vs discrete interval counterexample',full,disc)
    # Pairwise checks can all be exact while no common score exists.
    pts=(((0,0),),((1,1),),((0,0),(1,1)))
    y=(F(1,5),F(4,5),F(3,5))
    for h in combinations(range(3),2):
        z=tuple(y[i] for i in h)
        assert F(solve(Region([[pts[i]for i in h]]),z,z)['upper'])<F(1,10**9)
    tr=Region([pts])
    for k,b,e,want in [('error',0,0,F(1,20)),('drift',0,0,F(1,10)),('error',0,1,F(1,20))]:
        z=solve(tr,y,y,b=b,e=e,kind=k)
        assert F(z['lower'])<=want<=F(z['upper'])
    print('Three-arm counterexample verified.')
    # Dependence can inflate an incorrectly factorized product under a fixed null.
    # Verify AM-GM and expectation for arbitrary within-pair dependence under a fixed null.
    # Null: either (+1,-1) or (-1,+1), or (+1,+1)/(-1,-1) equiprobable.
    for a in [F(1,4),F(1,2),F(3,4)]:
        def one(t,u,k):return ((1+k*a*t/2)*(1+k*a*u/2))
        assert sum(one(i,i,1)for i in [1,-1])/2>1
        assert abs(sum(math.sqrt(float(one(i,i,2)))for i in [1,-1])/2-1)<1e-12
        assert math.sqrt(float(one(1,-1,2)))<=1
    print('Dependence example rejected incorrect unit independence.')

def direct_data(dest):
    table=[]
    with open(dest/'allpairs.csv')as f:
        for r in csv.DictReader(f):
            if r['mode']=='all' or r['year']=='2007':
                table.append((int(r['year']),r['arms'].split('|'),float(r['low']),float(r['high'])))
    with open(dest/'fit.csv')as f:
        for r in csv.DictReader(f):
            if r['sample']=='paired'and r['criterion']=='error'and r['outcomes']=='box':
                y=int(r['year']);ar=SCHEDULES[y]
                table.append((y,ar[:2] if r['arms']=='primary'else ar,float(r['lower']),float(r['upper'])))
    worst=0.
    for y,ar,l,h in table:
        val=direct(groups(y,ar))
        worst=max(worst,l-val,val-h)
    assert worst<1e-7 and len(table)==33
    print('Direct primal without support formulas:',len(table),'comparisons, max deviation %.3g'%worst)
if __name__=='__main__':
    models()
    direct_data(Path(sys.argv[1]))
