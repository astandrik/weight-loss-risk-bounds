"""Signed contrast bounds by exact survival counts. No IX5 analysis or estimates imported."""
from source import *
from collections import defaultdict
from itertools import product

def threshold(up,down):
    # Max over a single upper set. Down contributes negatively. Ties move together.
    na,nb=len(up),len(down)
    lhs=Counter(up);rhs=Counter(down)
    tally=best=0;cut='never'
    for v in sorted(lhs.keys() | rhs.keys(),reverse=True):
        tally+=nb*lhs[v]-na*rhs[v]
        if tally>best:best=tally;cut=str(v)
    assert tally==0
    return F(best,na*nb),cut

def binary(c,t,age=1000):
    def means(xs):
        ds=Counter(x.outcome(age)for x in xs)
        return F(ds[1],len(xs)),F(len(xs)-ds[0],len(xs))
    return (*means(c),*means(t))

def one(c,t,error=F(0),age=1000):
    # Largest positive control-minus-treated difference for the score.
    ab=[i.bounds(error)for i in c];cd=[i.bounds(error)for i in t]
    ks,cut=threshold([b for a,b in ab],[a for a,b in cd])
    rev,_=threshold([b for a,b in cd],[a for a,b in ab])
    ca=Counter(a for a,b in ab if a==b)
    ta=Counter(a for a,b in cd if a==b)
    tv=1-sum(min(F(ca[v],len(c)),F(ta[v],len(t)))for v in ca.keys()&ta.keys())
    cl,cu,tl,tu=binary(c,t,age)
    return dict(c_lo=cl,c_hi=cu,t_lo=tl,t_hi=tu,cap=ks,neg=rev,tv=tv,
                excess=cl-tu-ks,reverse=tl-cu-rev,cut=cut)

def meanpair(gs,err=F(0),age=1000):
    parts=[one(*g,err,age)for g in gs]
    d={k:sum(v[k]for v in parts)/len(parts)for k in parts[0]if k!='cut'}
    d.update(gap_lo=d['c_lo']-d['t_hi'],gap_hi=d['c_hi']-d['t_lo'])
    d['distance']=max(d['excess'],d['reverse'],F(0))
    d['arm_slack']=d['distance']/(1-d['cap'])if d['excess']>0 else None
    d['fall_slack']=d['distance']/(d['tv']-d['cap'])if d['excess']>0 and d['tv']>d['cap'] else None
    return d

def nums(d):
    return {k:float(v) if isinstance(v,F)else v for k,v in d.items()}

def screen(pop,landmark=730):
    cohort=defaultdict(set)
    for r in pop:cohort[r.year].add(r.arm)
    for y,arms in sorted(cohort.items()):
        for a in sorted(arms-{'Control'}):
            z=[r for r in pop if r.year==y and r.arm==a]
            h={r.start for r in z}
            gs=groups(y,['Control',a],pop,landmark)
            min_n=min(len(v)for g in gs for v in g)
            date_ok=bool(h) and None not in h and max(h)<=min(24,landmark*12//365)
            skip='no_start' if not date_ok else ('thin' if min_n<5 else '')
            tag='single' if a.lower().startswith('rapa')else ('mixed' if a in ['MetRapa','RaAc_9','RaAc_16']else 'other')
            if not skip:r=meanpair(gs)
            else:r={}
            yield dict(year=y,arm=a,family=tag,starts='|'.join(map(str,sorted(h,key=str))),min_n=min_n,
                nC=sum(len(g[0])for g in gs),nT=sum(len(g[1])for g in gs),omitted=skip,
                **{k:float(r[k]) if r else '' for k in ['cap','neg','gap_lo','gap_hi','excess','reverse','distance']})

def complete():
    for y,a in SAMPLES:
        for tag,missing,err,day in [
           ('paired',False,0,730),('rounding',False,F(1,2),730),
           ('alive',True,0,730),('alive_round',True,F(1,2),730),
           ('day760',False,0,760),('day800',False,0,800)]:
            gs=groups(y,['Control',a],landmark=day,missing=missing)
            for drop in ['none','TJL','UM','UT','f','m'] if tag in ['alive','paired','alive_round'] else ['none']:
                h=[g for g,s in zip(gs,CELLS) if drop not in s.split('_')]
                z=meanpair(h,err)
                yield dict(year=y,scenario=tag,drop=drop,nC=sum(len(g[0])for g in h),nT=sum(len(g[1])for g in h),**nums(z),
                           exact_cap=str(z['cap']),exact_excess=str(z['excess']))

def binaryfit():
    # A plug-in comparison with the original 10% indicator and Jeffreys smoothing.
    for y,a in SAMPLES:
        tr=2015 if y==2009 else 2009
        base=groups(tr,['Control']);cases=groups(y,['Control',a])
        gap=F();brierlo=F();brierhi=F()
        for (control,),(c,x) in zip(base,cases):
            def label(r):return r.loss()>=F(1,10)
            def smoothed(k):
                obs=[v.outcome() for v in control if (k is None or label(v)==k)and v.outcome()!=None]
                return F(2*sum(obs)+1,2*len(obs)+2) if obs else smoothed(None)
            table={k:smoothed(k)for k in [0,1,None]}
            def pred(g):return sum(table[label(r)]for r in g)/len(g)
            gap+=(pred(c)-pred(x))/6
            for r in c:
                costs=[(table[label(r)]-o)**2-(table[None]-o)**2 for o in ([r.outcome()]if r.outcome()is not None else [0,1])]
                brierlo+=min(costs)/len(c)/6;brierhi+=max(costs)/len(c)/6
        yield dict(training=tr,year=y,predicted=float(gap),prediction_fraction=str(gap),change_brier_low=float(brierlo),change_brier_high=float(brierhi))

def run(dest):
    rows=save(dest/'screen.csv',screen(population()))
    save(dest/'pairs.csv',complete())
    save(dest/'binary.csv',binaryfit())
    save(dest/'strata.csv',(dict(year=y,cell=s,nC=len(c),nT=len(t),**nums(one(c,t)))for y,a in SAMPLES for s,(c,t) in zip(CELLS,groups(y,['Control',a]))))
    print('screen',len(rows),'included',sum(not x['omitted'] for x in rows))

if __name__=='__main__':run(Path(sys.argv[1]))
