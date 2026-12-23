"""Compare pairwise and simultaneous fits. Each row is an observable compatibility calculation."""
from pathlib import Path
import json,sys,math,itertools
from source import *
from pairs import screen
from region import *

def rows_for(gs,lo,hi):
    for norm in ('full','limits'):
        if norm=='limits' and lo==hi:continue
        if norm=='full':yield 'box',lo,hi
        else:
            # Enumerate attainable empirical endpoint vectors, never interpolate missing event labels.
            endpoints=[]
            for arm in zip(*gs):
                opts=[{F(sum(r.outcome()==1 for r in g)+k,len(g))for k in range(sum(r.outcome()is None for r in g)+1)}for g in arm]
                endpoints.append(sorted({sum(seq)/len(arm)for seq in itertools.product(*opts)}))
            assert math.prod(map(len,endpoints))<=128
            for j,t in enumerate(itertools.product(*endpoints)):
                yield str(j),t,t

def jobs():
    for y,arms in SCHEDULES.items():
        for typ,ar in [('primary',arms[:2]),('cohort',arms)]:
            for tag,missing,err,day,binning in [
                ('paired',False,0,730,0),('alive',True,0,730,0),
                ('round',False,F(1,2),730,0),('both',True,F(1,2),730,0),
                ('bin5',False,0,730,20),('bin10',False,0,730,10),
                ('day760',False,0,760,0)]:
                gs=groups(y,ar,landmark=day,missing=missing)
                reg=Region(ordinary(gs,err,binning))
                lo,hi=observed(gs)
                # Only run the additional exact binary enumeration on the paired analysis.
                states=list(rows_for(gs,lo,hi)) if tag=='paired'else [('box',lo,hi)]
                for k,l,h in states:
                    for allowance in ('error','drift','epsilon','both','shift','free'):
                        if k!='box' and allowance not in ('error','drift'):continue
                        if tag=='day760' and allowance not in ('error','drift'):continue
                        b=F(1,20) if allowance in ('both','shift')else F()
                        e=F(1) if allowance=='free'else (F(1,20)if allowance in ('both','epsilon')else F())
                        obj='drift'if allowance=='drift'else 'error'
                        meta=dict(year=y,arms=typ,sample=tag,outcomes=k,criterion=allowance)
                        yield meta,ar,reg,l,h,b,e,obj

def actual(dest):
    table=[];cert=[]
    for meta,ar,reg,lo,hi,b,e,obj in jobs():
        rec=solve(reg,lo,hi,b,e,obj)
        avg=witness(reg,lo,hi,rec)
        cert.append(dict(**meta,labels=ar,lo=list(map(str,lo)),hi=list(map(str,hi)),cert=rec))
        v=rec['direction'];den=sum(map(abs,v)) or 1
        table.append(dict(**meta,lower=float(F(rec['lower'])),upper=float(F(rec['upper'])),
                          mix_size=len(rec['mixture']),steps=rec['iterations'],
                          direction=' '.join('%.8f'%(j/den)for j in v),
                          fitted=' '.join('%.8f'%a for a in avg)))
    save(dest/'fit.csv',table)
    (dest/'proof_fit.json').write_text(json.dumps(cert,sort_keys=True,separators=(',',':'))+'\n')
    print('fit',len(table),'max gap',max(u['upper']-u['lower']for u in table),flush=True)

def joint_screen(dest):
    """Same rules as the contrast screen. Arms always keep their shared controls."""
    import csv
    trials=defaultdict(list)
    with (dest/'screen.csv').open()as f:
        for r in csv.DictReader(f):
            if not r['omitted']:trials[int(r['year'])].append(r['arm'])
    fits=[];summary=[];cert=[]
    for y,ar in sorted(trials.items()):
        arms=['Control']+ar
        best_lo=F(-1);best_hi=F(-1)
        for tag,l in [('pair',list(pair))for pair in itertools.combinations(arms,2)]+[('all',arms)]:
            g=groups(y,l)
            reg=Region(ordinary(g))
            lo,hi=observed(g)
            rec=solve(reg,lo,hi)
            lb=F(rec['lower']);ub=F(rec['upper'])
            fits.append(dict(year=y,count=len(l),mode=tag,arms='|'.join(l),low=float(lb),high=float(ub)))
            cert.append(dict(year=y,mode=tag,labels=l,lo=list(map(str,lo)),hi=list(map(str,hi)),cert=rec))
            if tag=='pair':
                if lb>best_lo:which='|'.join(l)
                best_lo=max(lb,best_lo);best_hi=max(ub,best_hi)
            else:
                assert ub>=best_lo
                summary.append(dict(year=y,arms=len(l),best_pair=which,pair_lower=float(best_lo),pair_upper=float(best_hi),
                       simultaneous_lower=float(lb),simultaneous_upper=float(ub),increase_lo=float(max(F(),lb-best_hi)),
                       increase_hi=float(ub-best_lo),na=sum(r.outcome()is None for row in g for a in row for r in a)))
        print('year',y,len(arms),flush=True)
    save(dest/'allpairs.csv',fits)
    save(dest/'years.csv',summary)
    (dest/'proof_years.json').write_text(json.dumps(cert,sort_keys=True,separators=(',',':'))+'\n')

if __name__=='__main__':
    dest=Path(sys.argv[1])
    actual(dest)
    joint_screen(dest)
