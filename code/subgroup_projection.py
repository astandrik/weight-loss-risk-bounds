"""Small portable equality certificates for a base-R check of the observed monotone projections."""
from pathlib import Path
from fractions import Fraction as F
import json,csv,sys
from source import save
from subgroups import sample, markers, comparisons, contrasts, responses

def project(dest):
    work=[];coef=[];count=0
    for item in json.loads((dest/'proof_subgroups.json').read_text()):
        if item['uncertain'] or item['b']!=0 or item['e']!=0:continue
        y=item['year'];m=item['mode'];completion=item['completion'];key=dict(year=y,mode=m,completion=completion)
        pop=sample(y);pos=markers(pop,False)
        offset=sum(1 for _ in comparisons(pop,pos))
        weights,names=contrasts(pop,m)
        row=next(v for t,v in responses(pop)if t==completion)
        # Keep the order inherited from the original workbook within each arm and stratum.
        for i,(p,x)in enumerate(zip(pop,item['values']['f']),1):
            work.append(dict(**key,index=i,observed=row[i-1],fit=x/10**12))
        values=dict(item['values']['multipliers'])
        for j,n in enumerate(names):
            v=values.get(offset+2*j+1,0)-values.get(offset+2*j,0)
            coef.append(dict(**key,label=n,signed=v,lower=item['lo'],upper=item['hi']))
        count+=1
    save(dest/'projection_values.csv',work)
    save(dest/'projection_cuts.csv',coef)
    assert count==20
    print(count,'projections for independent check')
if __name__=='__main__':project(Path(sys.argv[1]))
