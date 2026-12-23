"""Finite attainable vectors and certified L-infinity projection. No data are loaded on import."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import lcm,gcd
from functools import reduce
from scipy.optimize import linprog

def dot(u,v):
    assert len(u)==len(v)
    return sum(a*b for a,b in zip(u,v))

def unit(digits):
    q=reduce(gcd,digits)
    return tuple(i//q for i in digits) if q else tuple(digits)

def rounded(d):
    return unit([round(float(a)*10**13)for a in d])

def ordinary(gs,precision=F(0),coarsen=0):
    def interval(r):
        if coarsen:
            assert not precision
            l=r.loss()
            # Assign to half-open bins of width 1 / coarsen, anchored at zero.
            k=l*coarsen//1
            return F(k,coarsen),F(k,coarsen)
        return r.bounds(precision)
    return tuple(tuple(tuple(interval(r)for r in g)for g in s)for s in gs)

def observed(gs,T=1000):
    low=[];high=[]
    for arm in zip(*gs):
        low.append(sum(F(sum(r.outcome(T)==1 for r in cell),len(cell))for cell in arm)/len(arm))
        high.append(sum(F(sum(r.outcome(T)!=0 for r in cell),len(cell))for cell in arm)/len(arm))
    return tuple(low),tuple(high)

class Region:
    """Strata -> arms -> finite, real-valued closed marker intervals, equal stratum weights."""
    def __init__(self,intervals):
        self.m=len(intervals[0]);self.S=len(intervals);self.data=intervals
        self.n=[];self.table=[];self.atoms=[];self.free=[];self.cache={}
        for g in intervals:
            assert len(g)==self.m and all(len(a)>0 for a in g)
            sizes=tuple(map(len,g))
            self.n.append(sizes)
            self.table.append({})
            points=defaultdict(lambda:[0]*self.m);flex=[0]*self.m
            for j,a in enumerate(g):
                for l,u in a:
                    assert l<=u
                    if l==u:points[l][j]+=1
                    else:flex[j]+=1
            self.atoms.append(tuple(tuple(v)for v in points.values()));self.free.append(tuple(flex))

    def boundaries(self,s,sign):
        if sign not in self.table[s]:
            table=defaultdict(lambda:[0]*self.m)
            for j,arm in enumerate(self.data[s]):
                for l,u in arm:table[u if sign[j] else l][j]+=1
            self.table[s][sign]=[(k,tuple(table[k]))for k in sorted(table,reverse=True)]
        return self.table[s][sign]

    def vertices(self,d):
        assert len(d)==self.m and all(type(x)==int for x in d)
        if d in self.cache:return self.cache[d]
        sign=tuple(j>0 for j in d)
        total=[F(0)]*self.m;zono=[F(0)]*self.m
        for s,n in enumerate(self.n):
            w=lcm(*n)
            coeff=tuple(d[j]*(w//n[j])for j in range(self.m))
            best=running=0
            current=[0]*self.m;keep=tuple(current)
            for k,v in self.boundaries(s,sign):
                running+=dot(coeff,v)
                for j,h in enumerate(v):current[j]+=h
                if running>best:keep=tuple(current);best=running
            assert tuple(current)==n
            free=[self.free[s][j] if sign[j] else 0 for j in range(self.m)]
            for v in self.atoms[s]:
                if dot(coeff,v)>0:
                    for j,h in enumerate(v):free[j]+=h
            for j in range(self.m):
                total[j]+=F(keep[j],self.S*n[j])
                zono[j]+=F(free[j],self.S*n[j])
        val=tuple(map(int,sign)),tuple(total),tuple(zono)
        self.cache[d]=val
        return val

    def maximum(self,d,b=F(0),e=F(0)):
        b,e=F(b),F(e)
        assert 0<=b<=1 and e>=0
        eta=min(e,1-b)
        return tuple(b*a+(1-b-eta)*c+eta*t for a,c,t in zip(*self.vertices(d)))

def target_min(d,lo,hi):
    return sum(u*(l if u>0 else h)for u,l,h in zip(d,lo,hi))

def dist(r,lo,hi):
    return max([F()]+[max(l-v,v-u)for v,l,u in zip(r,lo,hi)])

def combine(pts,weights,m):
    return tuple(sum(w*v[j]for v,w in zip(pts,weights))for j in range(m))

def lp(c,A,b):
    r=linprog(c,A_ub=A,b_ub=b,method='highs-ds',options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
    if not r.success:raise ArithmeticError(r.message)
    return r

def solve(region,lo,hi,b=F(0),e=F(0),kind='error',tol=F(1,10**8)):
    """LP proposes a separator and a primal mixture. Only exact rational checks accept output."""
    m=region.m
    assert len(lo)==len(hi)==m and all(0<=l<=u<=1 for l,u in zip(lo,hi))
    assert kind=='error' or (kind=='drift' and b==e==0)
    seen={}
    def add(d):
        x=region.maximum(d,b,e)
        if x in seen:return False
        seen[x]=d
        return True
    for d in [(-1,)*m,(1,)*m]+[tuple(1 if j==i else -1 for j in range(m))for i in range(m)]:add(d)
    for it in range(1,351):
        pts=list(seen.keys())
        z=[list(map(float,x))for x in pts]
        if kind=='error':
            # max inf_box d.r - h(d), norm1(d)<=1. t=h(d) is nonnegative.
            c=[-float(x) for x in lo]+[float(x)for x in hi]+[1.]
            A=[[1.]*(m*2)+[0.]]+[x+[-y for y in x]+[-1.]for x in z]
            r=lp(c,A,[1.]+[0.]*len(pts))
            d=rounded(r.x[:m]-r.x[m:2*m])
            weights=[max(0,round(-v*10**14))for v in r.ineqlin.marginals[1:]]
            # The multiplier of the implicit t>=0 constraint is the zero vertex.
            assert not any(pts[0])
            weights[0]+=max(0,10**14-sum(weights))
            normalized=[F(i,sum(weights))for i in weights]
            avg=combine(pts,normalized,m)
            upper=dist(avg,lo,hi)
            h=dot(d,region.maximum(d,b,e))
            lower=max(F(),(target_min(d,lo,hi)-h)/max(1,sum(map(abs,d))))
        else:
            # largest k with some k*x in [lo-(1-k),hi], x a convex combination.
            c=[float(x) for x in hi]+[float(1-x)for x in lo]
            A=[[-a for a in x]+[a-1 for a in x]for x in z]
            r=lp(c,A,[-1.]*len(pts))
            d=rounded(r.x[m:2*m]-r.x[:m])
            weights=[max(0,round(-v*10**14))for v in r.ineqlin.marginals]
            if not any(weights):weights[0]=1
            normalized=[F(i,sum(weights))for i in weights]
            avg=combine(pts,normalized,m)
            upper=1-min([F(1)]+[u/q for q,u in zip(avg,hi)if q>0]+[(1-l)/(1-q)for q,l in zip(avg,lo)if q<1])
            h=dot(d,region.maximum(d))
            denom=sum(max(j,0)for j in d)-h
            lower=max(F(),(target_min(d,lo,hi)-h)/denom)if denom else F()
        assert 0<=lower<=upper<=1,(lower,upper,kind)
        if upper-lower<=tol:
            rec=dict(kind=kind,b=str(b),e=str(e),lower=str(lower),upper=str(upper),
                     direction=d,iterations=it,
                     mixture=[(str(w),seen[v]) for v,w in zip(pts,normalized)if w])
            return rec
        if not add(d):raise ArithmeticError(('stalled',it,float(lower),float(upper),d))
    raise ArithmeticError('nonconvergence')

def witness(region,lo,hi,rec):
    b,e=F(rec['b']),F(rec['e'])
    pts=[region.maximum(tuple(d),b,e) for w,d in rec['mixture']]
    weights=[F(w)for w,d in rec['mixture']]
    assert min(weights)>0 and sum(weights)==1
    avg=combine(pts,weights,region.m)
    if rec['kind']=='drift':
        b=F(rec['upper'])
        avg=tuple(max(q*(1-b),l)for q,l in zip(avg,lo))
        assert dist(avg,lo,hi)==0
    return avg
