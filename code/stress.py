"""Sensitivity calculations and conditional sampling illustrations."""
from source import *
from pairs import meanpair,one,screen
from region import observed,ordinary,Region,solve
from math import log,exp,sqrt,log1p
from collections import defaultdict
import sys
from pathlib import Path
import itertools

def early(y,active):
    # Synthetic outer completion. No actual mortality record is changed.
    for z in population():
        if z.year!=y or z.arm not in active: continue
        if z.age>730:yield z
        if z.age<=730 and not z.death:
            assert not z.good()
            yield z._replace(age=1001 if z.arm=='Control'else 900,death=True,a=None,b=None)

def extras():
    for y,a in SAMPLES:
        ar=['Control',a]
        for tag,gs in [('paired',groups(y,ar)),('alive',groups(y,ar,missing=True)),('exit',groups(y,ar,pop=early(y,ar),missing=True))]:
            z=meanpair(gs)
            ad=sum(max(k['cap'],k['neg'])for k in [one(*s)for s in gs])/len(gs)
            yield dict(year=y,case=tag,control=sum(len(c)for c,t in gs),treated=sum(len(t)for c,t in gs),
                       contrast=float(z['gap_lo']),inc=float(z['cap']),dec=float(z['neg']),either=float(ad),
                       inc_excess=float(z['excess']),dec_excess=float(z['gap_lo']-z['neg']),any_excess=float(z['gap_lo']-ad))

def add2007():
    ar=['Control']+[r['arm'] for r in screen(population()) if r['year']==2007 and not r['omitted']]
    for tag,missing,e,binning in [('paired',False,0,0),('round',False,F(1,2),0),('alive',True,0,0),('both',True,F(1,2),0),('bins5',False,0,20)]:
        for k in (2,len(ar)):
            best=0
            for arms in itertools.combinations(ar,k):
                gs=groups(2007,arms,missing=missing)
                lo,hi=observed(gs)
                reg=Region(ordinary(gs,e,binning))
                rec=solve(reg,lo,hi)
                best=max(best,float(F(rec['upper'])))
            yield dict(case=tag,arms=k,largest_upper=best)

def design(gs,block,err=F()):
    # Group observations by threshold jumps. All endpoints at identical ranks jump together.
    cells=[]
    for s in gs:
        obs=[]
        for sign,group in zip((1,-1),s):
            for v in group:
                b={'unit':1,'housing':4 if v.cell[0]=='f'else 3,'four':4,'eight':8}[block]
                w=1/(len(gs)*len(group))
                d=v.outcome()
                if d is None:d=int(sign<0)
                bounds=v.bounds(err)
                z=bounds[int(sign==1)]
                obs.append((z,sign,d,b,w))
        cells.append(sorted(obs,reverse=True))
    return cells

def worstlog(cell,lam):
    base=0.;jumps=defaultdict(float)
    for z,sign,d,k,w in cell:
        term=log1p(lam*k*w*sign*d)/k
        base+=term
        jumps[z]+=log1p(lam*k*w*sign*(d-1))/k-term
    low=base
    for change in jumps.values():
        base+=change
        low=min(low,base)
    return low

def logavg(nums):
    p=max(nums)
    return p+log(sum(exp(z-p)for z in nums)/len(nums))

def bound(grid,target):
    lo,hi=-20.,20.
    for _ in range(80):
        m=(lo+hi)/2
        if logavg([v-lam*m for lam,v in grid])>=target:lo=m
        else:hi=m
    return lo

def illustration():
    for y,a in SAMPLES:
        for tag,missing,err in [('paired',False,0),('round',False,F(1,2)),('alive',True,0),('both',True,F(1,2))]:
            gs=groups(y,['Control',a],missing=missing)
            raw=meanpair(gs,err)['excess']
            for block in ['unit','housing','four','eight']:
                cells=design(gs,block,err)
                v=sum(k*w*w for c in cells for _,_,_,k,w in c)
                mx=max(k*w for c in cells for _,_,_,k,w in c)
                grid=[]
                for j in range(1,20):
                    lam=j/(20*mx)
                    grid.append((lam,sum(worstlog(c,lam)for c in cells)))
                ev=exp(logavg([u for l,u in grid]))
                yield dict(year=y,sample=tag,block=block,observed=float(raw),evalue=ev,
                    **{'hoeffding_'+str(m):float(raw)-sqrt(2*v*log(m/.05))for m in [1,2,73]},
                    **{'product_'+str(m):bound(grid,log(m/.05))for m in [1,2,73]})

if __name__=='__main__':
    p=Path(sys.argv[1])
    save(p/'directions.csv',extras())
    save(p/'inference.csv',illustration())
    save(p/'exception.csv',add2007())
    print('Sensitivity and sampling checks complete.')
