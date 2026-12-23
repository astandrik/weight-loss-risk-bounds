"""Checks prompted by the manuscript-only independent report."""
from source import *
from region import Region,solve,observed
from pairs import one,meanpair,screen
from stress import early
from collections import Counter,defaultdict
from fractions import Fraction as Q
from math import log,log1p,exp,sqrt
from itertools import pairwise,product
from pathlib import Path

def tie_probe():
    for y,a in SAMPLES:
        gs=groups(y,['Control',a]);lo,hi=observed(gs)
        r=min(t-s for c in gs for s,t in pairwise(sorted({p.loss()for g in c for p in g})))/4
        for mode in ['exact','split','percent','5pp','10pp']:
            def limits(x):
                z=x.loss()
                if mode=='exact':return z,z
                if mode=='split':return z-r,z+r
                scale={'percent':100,'5pp':20,'10pp':10}[mode]
                bucket=Q(z*scale//1,scale)
                return bucket,bucket
            R=Region([[[limits(p)for p in arm]for arm in panel]for panel in gs])
            h=R.maximum((1,-1))
            f=R.maximum((1,-1),e=Q(1))
            rec=dict(year=y,mode=mode,marker_radius=str(r if mode=='split'else 0),
                     cap=float(h[0]-h[1]),V=float(f[0]-f[1]))
            for name,b,e in [('ideal',0,0),('arm10',2,0),('fall10',0,2),('each5',1,1)]:
                v=solve(R,lo,hi,b=Q(b,20),e=Q(e,20))
                rec[name]=float(Q(v['upper']))
            if mode=='split':
                assert max(abs(rec[k]-rec['arm10'])for k in ('each5','fall10'))<1e-9
            yield rec

def timing(p):
    lst=[]
    for y,a in SAMPLES:
        scenarios=[('paired',730,0,0),('round',730,0,1),('alive',730,1,0),
                   ('both',730,1,1),('reentry',730,1,0),('reentry_round',730,1,1),
                   ('day760',760,0,0),('day800',800,0,0)]
        for label,day,missing,err in scenarios:
            names=['Control',a];alt=list(early(y,names))if label.startswith('reentry')else population()
            gs=groups(y,names,pop=alt,landmark=day,missing=missing)
            cmp=meanpair(gs,Q(err,2))
            out=dict(year=y,mode=label)
            for role,by in zip(['c','t'],zip(*gs)):
                out[role+'_n']=sum(len(s)for s in by)
                out[role+'_unable']=sum(not x.good() for s in by for x in s)
                out[role+'_unknown']=sum(x.outcome()==None for s in by for x in s)
                out[role+'_cells']='|'.join(str(len(s))for s in by)
            out.update({k:float(cmp[k])for k in ('c_lo','c_hi','t_lo','t_hi','gap_lo','gap_hi','cap','excess','distance')})
            lst.append(out)
    save(p/'population_scenarios.csv',lst)

def enter(y,arm,prec):
    """Minimize residual over hypothetical entrants. Missing marker values are unconstrained."""
    gs=groups(y,['Control',arm],missing=True)
    possible=Counter((r.arm,r.cell)for r in population()if r.year==y and r.arm in ['Control',arm]and r.age<=730 and not r.death)
    assert not any(r.good()for r in population()if r.year==y and r.arm in ['Control',arm]and r.age<=730 and not r.death)
    table={0:(Q(),())}
    for key,(c,t)in zip(CELLS,gs):
        max_c=possible['Control',key];max_t=possible[arm,key]
        u=Counter(p.bounds(prec)[1]for p in c)
        v=Counter(p.bounds(prec)[0]for p in t)
        cc=sum(x.outcome()==1 for x in c)
        tt=sum(x.outcome()!=0 for x in t)
        # All new controls can stand above every old point and all entrants in T below.
        # Scan the cuts including the space after the last old value.
        tail=[(0,0)]
        for z in sorted(u.keys()|v.keys(),reverse=True):
            tail.append((tail[-1][0]+u[z],tail[-1][1]+v[z]))
        next_stage={}
        for i,j in product(range(max_c+1),range(max_t+1)):
            m=len(c)+i;n=len(t)+j
            best=max((x+i)*n-y1*m for x,y1 in tail)
            value=Q(cc*n-(tt+j)*m-best,m*n*6)
            for sub,(g,x)in table.items():
                amount=sub+i+j
                if amount not in next_stage or next_stage[amount][0]>value+g:
                    next_stage[amount]=(value+g,x+((i,j),))
        table=next_stage
    h=meanpair(gs,prec)
    assert table[0][0]==h['excess']
    tt=meanpair(groups(y,['Control',arm],pop=early(y,['Control',arm]),missing=True),prec)
    assert table[max(table)][0]==tt['excess']
    assert all(table[i+1][0]<=table[i][0]for i in range(max(table)))
    for k in sorted(table):
        v,u=table[k]
        yield dict(year=y,err=float(prec),entrants=k,total=max(table),signed=float(v),
                   exact=str(v),pairs='|'.join(f'{i}:{j}'for i,j in u))

def coverage(p):
    ref=list(screen(population()))
    tt=[];restricted=[]
    raw=list(sheet(INPUT/WEIGHTS))
    codes=defaultdict(set)
    for r in raw:
        codes[int(r['cohort'][1:]),r['group']].add((r.get('age_initiation',''),r.get('dose','')))
    for x in ref:
        y,a=x['year'],x['arm']
        code='|'.join(sorted(z[0]for z in codes[(y,a)]))
        dose='|'.join(sorted(z[1]for z in codes[(y,a)]))
        for s in CELLS:
            ts=[]
            for m in ('Control',a):
                u=[r for r in population()if r.arm==m and r.cell==s and r.year==y]
                paired=[i for i in u if eligible(i)]
                obs=[i for i in u if i.age>730]
                ts.append((paired,obs))
                tt.append(dict(year=y,comparison=a,arm=m,cell=s,
                     schedule_code=(code if m==a else ''),dose_code=(dose if m==a else '0'),
                     selected=int(not x['omitted']),original=len(u),observed=len(obs),paired=len(paired),
                     deaths=sum(i.outcome()==1 for i in paired),unknown=sum(i.outcome()is None for i in paired),
                     more_deaths=sum(i.outcome()==1 for i in obs),more_unknown=sum(i.outcome()is None for i in obs),
                     early_removed=sum(i.age<=730 and not i.death for i in u),
                     early_endpoint=sum(i.age<=730 and i.death for i in u),
                     gn=sum(i.vendor=='GeneNetwork'for i in paired),mpd=sum(i.vendor=='MPD'for i in paired),
                     dual_source=sum(i.vendor=='GeneNetwork; MPD'for i in paired),no_source=sum(not i.vendor for i in paired)))
        if x['omitted']:continue
        for omission in ['none','UT','UM','TJL']:
            cells=[s for s in CELLS if not s.endswith(omission)]
            for mode,broad,r in [('recorded',False,0),('combined',True,Q(1,2))]:
                g=groups(y,['Control',a],cells=cells,missing=broad)
                mu=meanpair(g,r)
                restricted.append(dict(year=y,arm=a,omit=omission,case=mode,nc=sum(len(c)for c,t in g),
                       nt=sum(len(t)for c,t in g),lo=float(mu['gap_lo']),hi=float(mu['gap_hi']),
                       cap=float(mu['cap']),signed=float(mu['excess'])))
    save(p/'screen_counts.csv',tt)
    save(p/'screen_omissions.csv',restricted)

def slopes(src):
    for y,a in SAMPLES:
        cases=groups(y,['Control',a])
        ctrl=groups(4024-y,['Control'])
        for name,(c,t),(k,)in zip(CELLS,cases,ctrl):
            known=[x for x in k if x.outcome()is not None]
            def rate(high):
                z=[x for x in known if (x.loss()>=Q(1,10))==high]
                if not z:z=known
                return (1+2*sum(x.outcome()for x in z))/Q(2*len(z)+2)
            d=rate(1)-rate(0)
            diff=Q(sum(x.loss()>=Q(1,10)for x in c),len(c))-Q(sum(x.loss()>=Q(1,10)for x in t),len(t))
            yield dict(train=4024-y,target=y,cell=name,p_below=float(rate(0)),p_above=float(rate(1)),
                       sign=int(d>=0),prevalence_control_minus_treated=float(diff),contribution=float(d*diff/6))

def main(p):
    save(p/'resolved_ties.csv',tie_probe())
    timing(p)
    save(p/'entry_cost.csv',(r for (y,a),d in product(SAMPLES,[Q(),Q(1,2)])for r in enter(y,a,d)))
    save(p/'transport_cells.csv',slopes(p))
    coverage(p)
    print('Response tables built. All 93 arms traced including nominal exposure labels.')
if __name__=='__main__':main(Path(sys.argv[1]))
