"""Check every certificate with rational arithmetic, without SciPy, the original oracle or any LP solver.

The package proof_* files contain dual directions and weights on supporting points.
Evaluation here uses signs, sorted cumulative sums and fixed-point collisions only.
"""
from source import CELLS,population,SCHEDULES,F,Path,csv,json
from collections import defaultdict
from pathlib import Path
from functools import lru_cache
from itertools import product,combinations
from math import lcm,floor
import sys

def frac(v):
    return F(str(v))

def accounting(g,setting):
    # Re-derive interval endpoints and projected mortality targets for this arm.
    eps=F(1,2) if setting in ('round','both')else F()
    u,v=[],[]
    for a in g:
        age=a.age
        if not a.good(): u.append((F(-100),F(1)))
        elif setting in ('bin5','bin10'):
            k=20 if setting=='bin5'else 10
            x=F(floor(k*(a.a-a.b)/a.a),k)
            u.append((x,x))
        else:
            bottom=(a.a-a.b-2*eps)/(a.a-eps)
            top=(a.a-a.b+2*eps)/(a.a+eps)
            u.append((bottom,top))
        v.append((int(age<=1000 and a.death),int(age<1000 or (age==1000 and a.death))))
    return tuple(u),tuple(v)

@lru_cache(maxsize=256)
def data(y,setting,labels):
    slots=defaultdict(list)
    for r in population():
        if r.year==y and r.arm in labels and r.age>(760 if setting=='day760'else 730):
            if setting not in ('alive','both') and not r.good():continue
            slots[r.cell,r.arm].append(r)
    m=len(labels);lo=[F()for _ in labels];hi=lo.copy();sets=[];codes=[]
    for s in CELLS:
        small=[accounting(slots[s,k],setting)for k in labels]
        sizes=[len(records)for records,z in small]
        den=lcm(*sizes)
        events=defaultdict(list);atoms=defaultdict(list);flex=[]
        for j,(records,own) in enumerate(small):
            for (a,b),(u,v)in zip(records,own):
                w=den//sizes[j]
                lo[j]+=F(u*w,len(CELLS)*den)
                hi[j]+=F(v*w,len(CELLS)*den)
                if u!=v:codes.append((j,F(w,len(CELLS)*den)))
                events[a].append((j,-1,w))
                events[b].append((j,1,w))
                if a==b:atoms[a].append((j,w))
                else:flex.append((j,w))
        sets.append(([events[k]for k in sorted(events)],list(atoms.values()),flex,len(CELLS)*den))
    return sets,lo,hi,codes

def point(dat,d,b,e):
    # Pick the smallest winning prefix of large ranks by removing the low ranks.
    # The start includes all, the end none. The last maximizer in this scan breaks ties.
    n=len(d);ordv=[F()]*n;free=ordv.copy()
    for cells,atoms,flex,den in dat:
        present=[den//len(CELLS)]*n
        v=[0]*n
        top=sum(a*j for a,j in zip(d,present))
        choice=present.copy()
        for group in cells:
            for idx,sign,w in group:
                if (d[idx]>0)==(sign==1):present[idx]-=w
            z=sum(r*i for r,i in zip(d,present))
            if z>=top:choice=present.copy();top=z
        assert max(map(abs,present))==0
        for k,w in flex:
            if d[k]>0:v[k]+=w
        for collision in atoms:
            if sum(d[k]*w for k,w in collision)>0:
                for k,w in collision:v[k]+=w
        for i in range(n):
            ordv[i]+=F(choice[i],den)
            free[i]+=F(v[i],den)
    eta=min(e,1-b)
    return [(1-b-eta)*x+eta*y+b*int(j>0)for x,y,j in zip(ordv,free,d)]

def test(job):
    c=job['cert'];p=c['direction'];a=list(map(F,job['lo']));z=list(map(F,job['hi']))
    assert all(type(x)==int for x in p)
    b,e=map(F,[c['b'],c['e']]);k=c['kind']
    assert 0<=b<=1 and e>=0
    groups=tuple(job['labels'])
    assert len(set(groups))==len(groups)==len(a)==len(z)==len(p)
    dat,lo,hi,changes=data(job['year'],job.get('sample','paired'),groups)
    if job.get('outcomes','box')=='box':
        assert lo==a and hi==z
    else:
        assert a==z and all(l<=v<=u for v,l,u in zip(a,lo,hi))
        assert any(all(v==l+sum(bit*w for bit,(j,w)in zip(mask,changes)if j==i)for i,(v,l)in enumerate(zip(a,lo)))
                   for mask in product([0,1],repeat=len(changes)))
    low=F(c['lower']); high=F(c['upper'])
    assert 0<=low<=high<=1 and high-low<=F(1,10**8)
    value=sum(v*t for t,v in zip(p,point(dat,p,b,e)))
    worst=sum(min(v*l,v*h)for v,l,h in zip(p,a,z))
    if k=='error':
        denom=sum(map(abs,p))
    else:
        assert k=='drift'and not b and not e
        denom=sum(max(0,j)for j in p)-value
        assert denom>=0
    if low>0:assert denom>0 and worst-value>=low*denom
    out=[F()]*len(p)
    mass=F()
    for weight,vec in c['mixture']:
        assert len(vec)==len(p)and all(type(x)==int for x in vec)
        q=F(weight);assert q>0;mass+=q
        for j,v in enumerate(point(dat,vec,b,e)):out[j]+=q*v
    assert mass==1
    if k=='error':
        assert all(u-high<=v<=h+high for v,u,h in zip(out,a,z))
    else:
        assert all((1-high)*v<=h and (1-high)*v+high>=u for v,u,h in zip(out,a,z))
    return low,high

def main(dest):
    from copy import deepcopy
    def load(name):return json.loads((dest/name).read_text())
    def rows(name):
        with (dest/name).open()as f:return list(csv.DictReader(f))
    jobs=load('proof_fit.json');r=rows('fit.csv')
    assert len(r)==len(jobs)==168
    tight=F()
    for j,t in zip(jobs,r):
        assert all(str(j[h])==t[h]for h in ['year','sample','arms','outcomes','criterion'])
        assert j['labels']==SCHEDULES[j['year']][:2 if j['arms']=='primary'else 4]
        l,h=test(j);tight=max(tight,h-l)
        assert float(l)==float(t['lower'])and float(h)==float(t['upper'])
        cc=j['cert']
        assert cc['kind']==('drift' if t['criterion']=='drift'else 'error')
        assert F(cc['b'])==(F(1,20)if t['criterion']in ['both','shift']else 0)
        assert F(cc['e'])==(F(1,20)if t['criterion']in ['both','epsilon']else int(t['criterion']=='free'))
    yr=load('proof_years.json');r=rows('allpairs.csv')
    assert len(yr)==len(r)==260
    for j,t in zip(yr,r):
        l,h=test(j);tight=max(tight,h-l)
        assert t['arms'].split('|')==j['labels']and int(t['year'])==j['year']and t['mode']==j['mode']
        assert float(l)==float(t['low'])and float(h)==float(t['high'])
    for row in rows('years.csv'):
        group=[p for p in yr if p['year']==int(row['year'])]
        full=group[-1]
        assert full['mode']=='all'
        assert set(tuple(p['labels'])for p in group[:-1])==set(combinations(full['labels'],2))
        assert float(F(full['cert']['lower']))==float(row['simultaneous_lower'])
        assert float(max(F(p['cert']['upper'])for p in group[:-1]))==float(row['pair_upper'])
    bad=[]
    for label in ('sign','weight','arm','window','numerator'):
        x=deepcopy(jobs[0])
        if label=='sign':x['cert']['direction']=[-v for v in x['cert']['direction']]
        if label=='weight':x['cert']['mixture'][0][0]='0'
        if label=='arm':x['labels'].reverse()
        if label=='window':x['sample']='day760'
        if label=='numerator':x['lo'][0]=str(F(x['lo'][0])+F(1,100000))
        try:test(x)
        except AssertionError:bad.append(label)
    assert len(bad)==5
    print('Exact dual and primal bounds:',len(jobs)+len(yr),'max width %.3g'%float(tight))
    print('Rejected:',', '.join(bad))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    main(Path(sys.argv[1]))
