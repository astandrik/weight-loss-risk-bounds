"""Post-screen challenges using resolution and global Lipschitz constraints."""
from source import *
from region import Region,observed,solve,dot
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import numpy as np
import json
from fractions import Fraction as F
from itertools import combinations,pairwise

def problem(g,both):
    cells=[];nodes=[];edges=[]
    control=[];treated=[]
    for k,(c,t) in enumerate(g):
        begin=len(nodes)
        ca=Counter(r.loss()for r in c)
        ta=Counter(r.loss()for r in t)
        pos=sorted(ca.keys()|ta.keys())
        for j,z in enumerate(pos):
            nodes.append((k,z))
            control.append(F(ca[z],len(g)*len(c)))
            treated.append(F(ta[z],len(g)*len(t)))
            if j:edges.append((begin+j-1,z-pos[j-1]))
    lo,hi=observed(g)
    C,T=lo[0],hi[1];assert C>T
    if both:A=[control,treated];r=[C,T]
    else:A=[[x-y for x,y in zip(control,treated)]];r=[C-T]
    return A,r,edges

def reconstruct(obj,rec):
    A,t,edges=obj
    f=list(map(F,rec['f']));a=list(map(F,rec['a']));v=list(map(F,rec['v']))
    assert len(f)==len(A[0]) and len(v)==len(edges)and len(a)==len(A)
    assert min(f)>=0 and max(f)<=1 and [dot(row,f)for row in A]==t
    upper=max(abs(f[i+1]-f[i])/dz for i,dz in edges)
    res=[dot(col,a) for col in zip(*A)]
    for (i,gap),d in zip(edges,v):
        res[i]+=d;res[i+1]-=d
    denom=sum(abs(d)*gap for d,(_,gap)in zip(v,edges))
    lower=(dot(a,t)-sum(max(x,0)for x in res))/denom
    assert 0<lower<=upper and upper-lower<F(1,10**6),(float(lower),float(upper))
    return lower,upper

def fit(obj):
    A,t,edges=obj
    n=len(A[0]);m=len(edges)
    rr=[];cc=[];vals=[]
    for j,(i,gap) in enumerate(edges):
        for s in [1,-1]:
            rr.extend([j if s==1 else j+m]*3)
            cc.extend([i,i+1,n]);vals.extend([-s,s,-float(gap)])
    ub=coo_matrix((vals,(rr,cc)),shape=(2*m,n+1)).tocsr()
    eq=np.array([row+[F()] for row in A],dtype=float)
    out=linprog([0]*n+[1],A_ub=ub,b_ub=np.zeros(2*m),A_eq=eq,b_eq=list(map(float,t)),
                bounds=[(0,1)]*n+[(0,None)],method='highs-ds',
                options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
    assert out.success,out.message
    f=[F(str(max(0.,min(1.,float(j)))))for j in out.x[:-1]]
    rem=[x-dot(row,f)for row,x in zip(A,t)]
    # Enforce exact means by correcting a nonsingular set of free coordinates.
    free=[i for i,z in enumerate(f)if F(1,100)<z<F(99,100) and all(j not in (i,i-1)or gap>F(1,100000) for j,gap in edges)]
    if len(A)==1:
        j=max(free,key=lambda i:abs(A[0][i]))
        f[j]+=rem[0]/A[0][j]
    else:
        x,y=A
        def det(pair):
            i,j=pair
            return x[i]*y[j]-y[i]*x[j]
        i,j=max(combinations(free,2),key=lambda pair:abs(det(pair)))
        val=det((i,j));assert val
        f[i]+=(rem[0]*y[j]-x[j]*rem[1])/val
        f[j]+=(x[i]*rem[1]-rem[0]*y[i])/val
    mu=out.ineqlin.marginals
    rec=dict(f=list(map(str,f)),a=[str(float(z))for z in out.eqlin.marginals],
             v=[str(float(v))for v in mu[m:]-mu[:m]])
    lo,hi=reconstruct(obj,rec)
    return rec,lo,hi

def limit(g):
    r=min(y-x for cell in g for x,y in pairwise(sorted(set(p.loss()for arm in cell for p in arm))))/4
    z=[[[ (p.loss()-r,p.loss()+r) for p in a]for a in row]for row in g]
    obj=Region(z);v=obj.maximum((1,-1));d=v[0]-v[1]
    target=observed(g)
    eq=F(0)
    for c,t in g:
        eq+=max(F(sum(p.loss()>=x for p in c),len(c))-F(sum(p.loss()>x for p in t),len(t))
                for x in {p.loss()for p in c+t})/len(g)
    assert d==eq
    for u in [(1,-1),(1,1),(-2,3),(-1,-1)]:
        assert obj.maximum(u,b=F(1,20))==obj.maximum(u,e=F(1,20))
    fit=solve(obj,*target)
    free=solve(obj,*target,b=F(1,20))
    relax=solve(obj,*target,e=F(1,20))
    assert free['lower']==relax['lower']and free['upper']==relax['upper']
    return dict(radius=float(r),limit_cap=float(d),gap=float(target[0][0]-target[1][1]-d),
        error=float(F(fit['upper'])),slack5=float(F(free['upper'])))

def run(out):
    certs=[];lips=[];limits=[]
    for y,n in SAMPLES:
        g=groups(y,['Control',n])
        limits.append(dict(year=y,**limit(g)))
        for both in (False,True):
            cert,l,h=fit(problem(g,both))
            certs.append(dict(year=y,levels=both,witness=cert,low=str(l),high=str(h)))
            lips.append(dict(year=y,criterion='levels' if both else 'contrast',lower=float(l),upper=float(h)))
    save(out/'slope.csv',lips)
    save(out/'ties.csv',limits)
    (out/'proof_slope.json').write_text(json.dumps(certs,separators=(',',':'))+'\n')
    print('Four optimal slopes bracketed by feasible and dual rational witnesses')
    for j in certs:
        rec=json.loads(json.dumps(j['witness']))
        rec['f'][0]=str(F(rec['f'][0])+1)
        try:reconstruct(problem(groups(j['year'],SCHEDULES[j['year']][:2]),j['levels']),rec)
        except AssertionError:pass
        else:raise ArithmeticError('tampering was not detected')
if __name__=='__main__':run(Path(sys.argv[1]))
