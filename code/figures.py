"""Data for vector plots. The hull uses rational coordinates and monotone chains."""
from source import *
from region import ordinary,observed,Region,dot
import json,itertools
from fractions import Fraction as F
from pathlib import Path

def hull(points):
    x=sorted(set(points))
    if len(x)<=1:return x
    def half(z):
        r=[]
        for u,v in z:
            while len(r)>=2:
                a,b=r[-2];c,d=r[-1]
                if (c-a)*(v-b)-(d-b)*(u-a)>0:break
                r.pop()
            r.append((u,v))
        return r[:-1]
    return half(x)+half(reversed(x))

def region_poly(gs):
    pts=[(F(),F())]
    for c,t in gs:
        a,b=Counter(r.loss()for r in c),Counter(r.loss()for r in t)
        x,y=0,0
        cuts=[(F(),F())]
        for z in sorted(a.keys()|b.keys(),reverse=True):
            x+=a[z];y+=b[z]
            cuts.append((F(x,len(c)*len(gs)),F(y,len(t)*len(gs))))
        pts=hull([(u+x,v+y)for u,v in pts for x,y in hull(cuts)])
    return pts

def build(p):
    with open(p/'pairs.csv') as f:
        refs={int(v['year']):v for v in csv.DictReader(f)if v['drop']=='none' and v['scenario']=='paired'}
    with open(p/'fit.csv') as f:
        cert={int(v['year']):v for v in csv.DictReader(f)if v['sample']=='paired'and v['arms']=='primary'and v['criterion']=='error'and v['outcomes']=='box'}
    out={}
    for y,a in SAMPLES:
        rec=refs[y];g=groups(y,['Control',a]);reg=region_poly(g)
        assert max(x-yv for x,yv in reg)==F(rec['exact_cap'])
        lo,hi=observed(g)
        pt=[lo[0],hi[1]]
        z=float(cert[y]['upper'])
        fit=[float(v)for v in cert[y]['fitted'].split()]
        assert all(abs(float(abs(i-r))-z)<1e-7 for i,r in zip(pt,fit))
        out[y]=dict(poly=[[float(i),float(j)]for i,j in reg],obs=list(map(float,pt)),err=z,
                    fit=fit,gap=float(rec['gap_lo']),cap=float(rec['cap']),extra=float(rec['excess']))
    (p/'polygons.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
    labels=['Control','Cur','GTE','MCTO','OAA','Res']
    gs=groups(2007,labels)
    lo,hi=observed(gs);assert lo==hi
    d=(-2,-3,4,-2,-1,4)
    norm=sum(map(abs,d));obs=dot(d,lo)/norm
    support=dot(d,Region(ordinary(gs)).maximum(d))/norm
    assert obs-support>F(4,1000)
    save(p/'separation.csv',[dict(arms='|'.join(labels),d='|'.join(map(str,d)),norm=norm,target=str(obs),cap=str(support),
              implied=str(obs-support),mean=float(obs),maximal=float(support),gap=float(obs-support))])
    print('Rational polygons and a six-arm separating inequality verified')
if __name__=='__main__':build(Path(sys.argv[1]))
