"""Descriptive risks on either side of the fixed 10% weight-loss threshold."""
from source import *
from pathlib import Path
import sys

def contrast(arm):
    first=[];cells=[]
    for g in arm:
        cases=[t.outcome()for t in g if t.loss()>=F(1,10)]
        rest=[t.outcome()for t in g if t.loss()<F(1,10)]
        assert cases and rest
        def lo(a):return F(sum(t==1 for t in a),len(a))
        def hi(a):return F(sum(t!=0 for t in a),len(a))
        def avg(a):return F(sum(t==1 for t in a),sum(t is not None for t in a))
        first.append([lo(cases)-hi(rest),hi(cases)-lo(rest),avg(cases)-avg(rest)])
        cells.append((len(cases),len(rest)))
    return [float(sum(nums)/len(arm))for nums in zip(*first)]+[min(min(k)for k in cells)]

def run(dest):
    data=[]
    for year,a in SAMPLES:
        for name,series in zip(['Control',a],zip(*groups(year,['Control',a]))):
            x,y,z,m=contrast(series)
            data.append(dict(year=year,arm=name,lo=x,hi=y,complete=z,smallest=m))
    save(dest/'conditional.csv',data)
    print('Within-arm comparisons are descriptive at fixed membership.')
if __name__=='__main__':run(Path(sys.argv[1]))
