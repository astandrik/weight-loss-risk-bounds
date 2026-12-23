"""Exploratory subgroups defined after the two main comparisons, before the subgroup fits."""
import csv,sys,math,statistics,itertools,json
from pathlib import Path
from functools import lru_cache
from collections import namedtuple
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
from source import F, groups, SAMPLES, CELLS, save

Row = namedtuple("Row", "arm stratum z weight death baseline above")
def sample(year):
    records=[]
    control,treated=['Control',dict(SAMPLES)[year]]
    for k,cell in enumerate(groups(year,[control,treated])):
        med=statistics.median(x.a for xs in cell for x in xs)
        for a,data in enumerate(cell):
            for obj in data:
                records.append(Row(a,k,obj.loss(),F(1,len(CELLS)*len(data)),obj.outcome(),
                                   obj.a,int(obj.a>=med)))
    return records

def markers(records,uncertain):
    per=[]
    for s in range(len(CELLS)):
        levels=sorted({x.z for x in records if x.stratum==s})
        per.extend([b-a for a,b in itertools.pairwise(levels)])
    # The resulting order is identical to the quarter-spacing probe in response.py.
    r=min(per)/5 if uncertain else F()
    return [(x.z-r,x.z+r)for x in records]

def contrasts(people,mode):
    def predicates(x):
        yield 'all'
        if mode in ('loss','overlap'):
            yield 'loss10' if x.z>=F(1,10) else 'under10'
        if mode=='overlap':yield 'heavier' if x.above else 'lighter'
        if mode=='site':yield CELLS[x.stratum].split('_')[1]
    members={}
    for i,r in enumerate(people):
        for name in predicates(r):
            members.setdefault(str(r.arm)+'_'+name,[]).append(i)
    means=[];names=[]
    for name,rows in sorted(members.items()):
        denom=sum(people[j].weight for j in rows)
        w={j:people[j].weight/denom for j in rows}
        assert sum(w.values())==1 and min(w.values())>0
        means.append(w);names.append(name)
    assert len(names)=={'all':2,'loss':6,'overlap':10,'site':8}[mode]
    return means,names

def responses(people):
    free=[i for i,r in enumerate(people) if r.death is None]
    assert len(free) in (0,2)
    for states in itertools.product([0,1],repeat=len(free)):
        d=[i.death for i in people]
        for j,h in zip(free,states):d[j]=h
        yield ''.join(map(str,states))or 'observed',d

def targets(w,d):
    return [sum(mass*d[i]for i,mass in u.items())for u in w]

def comparisons(records,pp):
    for s in range(len(CELLS)):
        rows=[i for i,x in enumerate(records)if x.stratum==s]
        for i,j in itertools.permutations(rows,2):
            l,u=pp[i];a,b=pp[j]
            if u<=a:
                yield (i,j,int(records[i].arm!=records[j].arm),int(not l==u==a==b))

def matrix(w,n,edges):
    u=[];v=[];c=[]
    for k,(a,b,_,__)in enumerate(edges):
        u.extend([k,k]);v.extend([a,b]);c.extend([1.,-1.])
    for j,row in enumerate(w):
        for sign in (1,-1):
            k=len(edges)+2*j+int(sign<0)
            for i,p in row.items():
                u.append(k);v.append(i);c.append(float(p)*sign)
            u.append(k);v.append(n);c.append(-1.)
    return sparse.csr_matrix((c,(u,v)),shape=(len(edges)+2*len(w),n+1))

def rational_bounds(v,payoff,edges,w,t,b,e):
    """Weak dual certificate plus a clipped primal certificate, both rational."""
    scale=10**12
    n=len(v)
    # Costs for these tests are multiples of 1/20. Integer ceiling via one min-plus pass.
    b20,e20=int(b*20),int(e*20)
    assert F(b20,20)==b and F(e20,20)==e
    work=[max(0,min(scale,int(round(x*scale))))for x in v]
    a=work[:]
    den=0;rhs=0;left=[0]*n
    unit=scale//20
    active=[]
    for k,(i,j,kb,ke)in enumerate(edges):
        price=kb*b20+ke*e20
        a[i]=min(a[i],work[j]+price*unit)
        if payoff[k]:
            coeff=max(0,int(round(payoff[k]*scale)))
            if coeff:
                active.append((k,coeff))
                left[i]+=coeff;left[j]-=coeff
                rhs+=coeff*price
    assert all(a[i]<=a[j]+unit*(kb*b20+ke*e20) for i,j,kb,ke in edges)
    xx=[F(val,scale)for val in a]
    upper=max(abs(ti-r)for ti,r in zip(t,targets(w,xx)))
    dual=F(-rhs,20)
    for ix,(row,target)in enumerate(zip(w,t)):
        k=len(edges)+2*ix
        first,second=(max(0,int(round(x*scale)))for x in payoff[k:k+2])
        den+=first+second
        if first:active.append((k,first))
        if second:active.append((k+1,second))
        diff=first-second
        if diff:
            dual-=diff*target
            for i,weight in row.items():left[i]+=diff*weight
    dual+=sum(min(0,q)for q in left)
    low=max(0,dual/den) if den else F()
    assert low<=upper and upper-low<F(1,10**7),(float(low),float(upper))
    return F(low),upper,dict(f=a,multipliers=active)

def fit(A,w,n,edges,t,b,e):
    rhs=[float(kb*b+ke*e)for _,__,kb,ke in edges]
    for q in t:rhs.extend([float(q),-float(q)])
    sol=linprog([0]*n+[1],A_ub=A,b_ub=rhs,bounds=(0.,1.),method='highs-ds',
             options=dict(primal_feasibility_tolerance=1e-9,dual_feasibility_tolerance=1e-9))
    assert sol.success,sol.message
    return rational_bounds(sol.x[:-1],-sol.ineqlin.marginals,edges,w,t,b,e)

def tasks():
    for year in [2009,2015]:
        people=sample(year);n=len(people)
        for uncertain in [False,True]:
            pos=markers(people,uncertain)
            edges=list(comparisons(people,pos))
            for mode in ['all','loss','overlap','site']:
                w,names=contrasts(people,mode)
                A=matrix(w,n,edges)
                for bb,ee in [(0,0),(1,0),(0,1),(4,0),(0,4),(20,0),(0,20)]:
                    b=F(bb,20);e=F(ee,20)
                    info=dict(year=year,uncertain=int(uncertain),mode=mode,b=float(b),e=float(e))
                    yield info,A,w,names,n,edges,b,e,people

def main(dest):
    table=[];cert=[];summary=[]
    for info,A,w,names,n,edges,b,e,people in tasks():
        lows=[];highs=[]
        for label,d in responses(people):
            t=targets(w,d)
            low,up,key=fit(A,w,n,edges,t,b,e)
            rec=dict(**info,completion=label,lo=float(low),hi=float(up))
            table.append(rec)
            cert.append(dict(**rec,values=key))
            lows.append(low);highs.append(up)
        summary.append(dict(**info,count=len(w),lowest=float(min(lows)),best_hi=float(min(highs)),worst_lo=float(max(lows)),highest=float(max(highs))))
        if b==e==0:print(info,round(float(min(lows)),8),flush=True)
    assert len(table)==280
    save(dest/'subgroups.csv',summary)
    save(dest/'subgroup_all.csv',table)
    (dest/'proof_subgroups.json').write_text(json.dumps(cert,sort_keys=True,separators=(',',':'))+'\n')
    print('Checked',len(table),'record-level solutions.')
if __name__=='__main__':main(Path(sys.argv[1]))
