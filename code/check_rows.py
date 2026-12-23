"""Read back subgroup witnesses without calling the optimizer or importing its code.
Check the original cross-arm restrictions at all knots and weak duality by exact sums.
"""
from pathlib import Path
from fractions import Fraction as Q
import json,csv,itertools,sys
from collections import defaultdict,Counter
from source import population,CELLS,SAMPLES
from functools import lru_cache
S=10**12

@lru_cache(maxsize=None)
def build(year,uncertain):
    pop=population()
    labels=['Control',dict(SAMPLES)[year]]
    subject=[];before=[];post=[];weight=[];arm=[];dead=[];panel=[]
    for key in CELLS:
        cell=[]
        for a,label in enumerate(labels):
            valid=[r for r in pop if r.year==year and r.cell==key and r.arm==label
                   and r.a is not None and r.b is not None and r.age>730]
            for r in valid:
                cell.append(len(subject))
                subject.append(r.row);arm.append(a);before.append(r.a);post.append(r.b)
                weight.append(Q(1,6*len(valid)))
                dead.append(None if (r.age<1000 and not r.death)else int(r.age<=1000 and r.death))
        panel.append(cell)
    assert len(set(subject))==len(subject)==(573 if year==2009 else 531)
    value=[(x-y)/x for x,y in zip(before,post)]
    # Only relative order is relevant. Positive radii used in the experiment
    # split ties and preserve the relative order of distinct recorded values.
    lb=[];ub=[];arc=[]
    for cell in panel:
        m=sorted(set(value[i]for i in cell))
        for i in cell:
            point=3*m.index(value[i])
            lb.append(point-uncertain);ub.append(point+uncertain)
        for i in cell:
            for j in cell:
                if i!=j and ub[i]<=lb[j]:arc.append((i,j))
    return subject,arm,weight,dead,before,value,panel,lb,ub,arc

def rows(arm,w,before,x,panel,mode):
    labs=defaultdict(dict)
    for s,ids in zip(CELLS,panel):
        med=sorted(before[i] for i in ids)
        center=(med[(len(med)-1)//2]+med[len(med)//2])/2
        for i in ids:
            key=str(arm[i])+'_'
            labs[key+'all'][i]=w[i]
            if mode in ('loss','overlap'):
                labs[key+('under10' if x[i]*10<1 else 'loss10')][i]=w[i]
            if mode=='overlap':
                labs[key+('heavier' if before[i]>=center else 'lighter')][i]=w[i]
            if mode=='site':labs[key+s.split('_')[1]][i]=w[i]
    return [{k:v/sum(row.values()) for k,v in row.items()}for _,row in sorted(labs.items())]

def construct(ids,arm,L,U,f,b,e):
    # A lexicographic pair denotes an actual point just above the first coordinate.
    p=defaultdict(list)
    for i in ids:
        high=f[i]
        start=max([L[i]]+[L[j]for j in ids if high>f[j]+e+b*(arm[j]!=arm[i])])
        k=(start,0 if L[i]==U[i] else high+1)
        assert (L[i],0)<=k<=(U[i],0)
        p[k].append(i)
    # Independently use an upper envelope from the right. Between adjacent nodes
    # linear interpolation preserves the global fall and common-arm constraints.
    floor=[S,S]
    for key in sorted(p,reverse=True):
        seen=[S,S]
        for i in p[key]:
            seen[arm[i]]=min(seen[arm[i]],f[i])
        target=[min(seen[a],seen[1-a]+b,floor[a]+e)for a in range(2)]
        assert abs(target[0]-target[1])<=b
        assert all(0<=target[a]<=S and target[a]-floor[a]<=e for a in range(2))
        for i in p[key]:assert target[arm[i]]==f[i]
        floor=[min(floor[a],target[a]) for a in range(2)]
    return len(p)

def verify(t):
    y,u,mode=t['year'],t['uncertain'],t['mode']
    I,arm,w,deaths,base,z,panel,l,r,arc=build(y,u)
    W=rows(arm,w,base,z,panel,mode)
    missing=[int(d)for d in t['completion']] if t['completion']!='observed' else []
    assert len(missing)==sum(d is None for d in deaths)
    label=[v if v is not None else missing.pop(0)for v in deaths]
    b=Q(str(t['b']))*S;e=Q(str(t['e']))*S
    assert b.denominator==e.denominator==1
    b=int(b);e=int(e)
    f=t['values']['f']
    assert len(f)==len(I) and all(type(v)==int and 0<=v<=S for v in f)
    knots=sum(construct(ids,arm,l,r,f,b,e)for ids in panel)
    target=[sum(label[i]*v for i,v in a.items())for a in W]
    upper=max(abs(sum(f[i]*v for i,v in a.items())/S-m)for a,m in zip(W,target))
    # Any nonnegative multipliers for the inequalities give a lower bound.
    linear=[0]*len(I);money=Q(0);mass=0
    for j,m in t['values']['multipliers']:
        assert type(m)==int and m>0 and 0<=j<len(arc)+2*len(W)
        if j<len(arc):
            a,d=arc[j];assert r[a]<=l[d]
            linear[a]+=m;linear[d]-=m
            c=b*(arm[a]!=arm[d])+e*int(not(l[a]==r[a]==l[d]==r[d]))
            assert f[a]-f[d]<=c
            money-=Q(m*c,S)
        else:
            q,parity=divmod(j-len(arc),2)
            mass+=m
            sign=m*(1-2*parity)
            money-=target[q]*sign
            for i,wgt in W[q].items():linear[i]+=wgt*sign
    low=max(Q(),(money+sum(min(a,0)for a in linear))/mass) if mass else Q()
    assert float(low)==t['lo'] and float(upper)==t['hi'] and 0<=upper-low<Q(1,10**7)
    return knots

def main(dest):
    data=json.loads((dest/'proof_subgroups.json').read_text())
    group=defaultdict(list);n=0;tests=0
    for r in data:
        key=tuple(r[k]for k in ['year','uncertain','mode','b','e'])
        group[key].append(r)
        n+=verify(r)
    assert len(group)==112 and len(data)==280
    with (dest/'subgroups.csv').open()as f:
        for rec in csv.DictReader(f):
            y=int(rec['year']);u=int(rec['uncertain']);m=rec['mode']
            b=float(rec['b']);e=float(rec['e'])
            v=group[(y,u,m,b,e)]
            assert set(j['completion']for j in v)==({'observed'}if y==2009 else {'00','01','10','11'})
            assert float(rec['lowest'])==min(q['lo']for q in v) and float(rec['highest'])==max(q['hi']for q in v)
            if m=='all'and u==0 and (b,e)in [(0,0),(0.05,0),(0,0.05),(0,1)]:
                with open(dest/'fit.csv')as g:
                    obj='error' if b==e==0 else 'shift' if b else 'free' if e==1 else 'epsilon'
                    other=next(p for p in csv.DictReader(g)if p['criterion']==obj and p['year']==str(y)and p['arms']=='primary'and p['sample']=='paired'and p['outcomes']=='box')
                    assert abs(float(other['lower'])-float(rec['lowest']))<1e-7
                    tests+=1
    print('Verified',len(data),'primal and dual solutions,',n,'knots,',tests,'links to arm projection.')
    import copy
    for k in ('value','price','arm','lower'):
        r=copy.deepcopy(data[0])
        if k=='value':r['values']['f'][0]=S+1
        if k=='price':r['values']['multipliers'][0][1]=-1
        if k=='arm':r['year']=2015
        if k=='lower':r['lo']+=.02
        try:verify(r)
        except AssertionError:continue
        raise RuntimeError('bad certificate accepted')
    print('Four rejected perturbations.')
if __name__=='__main__':main(Path(sys.argv[1]))
