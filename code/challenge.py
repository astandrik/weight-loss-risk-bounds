"""Post-screen challenges. Composition, unknown early removal, and specificity."""
from source import *
from pairs import one,meanpair,screen
from region import *
from stress import early
from collections import Counter
from statistics import mean
import csv,math,itertools
from pathlib import Path
import sys

def broad(rows):
    for r in rows:
        if r['omitted']:continue
        y=int(r['year']);a=r['arm']
        gs=groups(y,['Control',a])
        x=meanpair(gs)
        data=groups(y,['Control',a],missing=True)
        assoc=[]
        for arm in (0,1):
            effects=[]
            for cell in gs:
                labels=cell[arm]
                selected=[[j.outcome()for j in labels if j.outcome()!=None and (j.loss()>=F(1,10))==u]for u in [0,1]]
                if all(selected):effects.append(mean(selected[1])-mean(selected[0]))
            assoc.append(mean(effects)if len(effects)==len(CELLS)else '')
        z=meanpair(data)
        t=meanpair(data,F(1,2))
        fixed=meanpair(gs,F(1,2))
        yield dict(year=y,arm=a,family=r['family'],measured=float(x['excess']),rounding=float(fixed['excess']),
                   observed_survivors=float(z['excess']),with_both=float(t['excess']),
                   mortality_lower=float(x['gap_lo']),score_cap=float(x['cap']),
                   association_C=assoc[0],association_T=assoc[1])

def exits():
    for y,a in SAMPLES:
        labs=['Control',a]
        for tag,new in [('included',True),('observed',False)]:
            data=list(early(y,labs))if new else population()
            g=groups(y,labs,pop=data,missing=True)
            for target in [730,760]if not new else [730]:
                panel=groups(y,labs,pop=data,missing=True,landmark=target)
                lo,hi=observed(panel)
                for err in [F(0),F(1,2)]:
                    obj=Region(ordinary(panel,err))
                    out=solve(obj,lo,hi)
                    z=meanpair(panel,err)
                    yield dict(year=y,earlier=tag,landmark=target,rounding=float(err),
                        c=len([r for s in panel for r in s[0]]),t=len([r for s in panel for r in s[1]]),
                        signed=float(z['excess']),errlo=float(F(out['lower'])),errhi=float(F(out['upper'])),
                        active=' '.join(str(j)for j in out['direction']))

def alias():
    # Keep the raw pooled measurements here for a published-graph check only.
    data=list(sheet(INPUT/WEIGHTS))
    for y,ar in SCHEDULES.items():
        for arm in ar:
            for sex in ('f','m'):
                subset=[q for q in data if q['cohort']==f'C{y}' and q['group']==arm and q['sex']==sex]
                for k,d in SLOTS:
                    x=[float(q[k])for q in subset if k in q]
                    yield dict(year=y,arm=arm,sex=sex,variable=k,n=len(x),average=mean(x),original_group=len(subset))

def digest_screen(rows):
    cond=['measured','rounding','observed_survivors','with_both']
    for fam in ('single','mixed','other'):
        sample=[x for x in rows if x['family']==fam]
        z=[q for q in sample if q['mortality_lower']>.1]
        for label,t in [('all',sample),('above10',z)]:
            yield dict(category=fam,target=label,n=len(t),
                       **{k:sum(float(q[k])>0 for q in t)for k in cond})

def run(p):
    s=list(screen(population()))
    table=save(p/'descriptive.csv',broad(s))
    save(p/'family.csv',digest_screen(table))
    save(p/'early.csv',exits())
    save(p/'mass_means.csv',alias())
    print('Sensitivity across',len(table),'eligible comparisons. No shared control is treated as an independent trial.')
if __name__=='__main__':run(Path(sys.argv[1]))
