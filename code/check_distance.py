"""Replay the exact projected-distance witnesses from the input records.

No LP solver and no calls to the authoring routines. An upper certificate need
not minimize each corner separately. It must cover every corner at the proposed
common error. A single sharp direction then supplies the opposite inequality.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from pathlib import Path
import csv,copy,json,sys
from source import population,CELLS,SAMPLES

def dot(a,b):
    assert len(a)==len(b)
    return sum(u*v for u,v in zip(a,b))

@lru_cache(None)
def data(year,arm):
    active=dict(SAMPLES)[year]
    assert arm in ('Control',active)
    use=[r for r in population() if r.year==year and r.arm in ('Control',active)
         and r.age>730 and r.a is not None and r.b is not None]
    entries=[]
    for s in CELLS:
        masses=sorted(q.a for q in use if q.cell==s)
        n=len(masses)
        cut=(masses[(n-1)//2]+masses[n//2])/2
        part=[q for q in use if q.cell==s and q.arm==arm]
        for q in part:
            high=int(10*q.b<=9*q.a)
            heavy=int(q.a>=cut)
            entries.append((s,1-q.b/q.a,2*high+heavy,Q(1,6*len(part)),
                            [1-high,high,1-heavy,heavy]))
    den=[sum(q[3]*q[4][a] for q in entries)for a in range(4)]
    assert min(den)>0 and den[0]+den[1]==den[2]+den[3]==1
    rows=[(s,z,k,[u*v/d for v,d in zip(flags,den)])for s,z,k,u,flags in entries]
    assert all(sum(row[-1][k]for row in rows)==1 for k in range(4))
    return rows

def support(rows,normal):
    assert len(normal)==4 and sum(map(abs,normal))==1
    h=Q()
    for s in CELLS:
        v=defaultdict(list)
        for t,z,_,w in rows:
            if s==t:v[z].append(dot(normal,w))
        # Split ties, scanning every upper set. The extremal subset of a tied
        # block selects exactly the positive signed weights at that knot.
        run=best=Q()
        for z in sorted(v,reverse=True):
            best=max(best,run+sum(p for p in v[z] if p>0))
            run+=sum(v[z])
        h+=best
    return h

def certify(a):
    rows=data(a['year'],a['arm'])
    d=Q(a['one_arm']);mx=Q(a['overlap']);lam=Q(a['lambda_low'])
    assert 0<=d<=mx<=Q(1,2) and 0<=lam<=1
    preds=dict(zip(CELLS,map(Q,a['by_stratum']),strict=True))
    assert all(0<=p<=1 for p in preds.values())
    assert all(abs(1-j-sum(w[j]*preds[s] for s,_,_,w in rows))<=d for j in range(2))
    assert lam-support(rows,[lam,lam-1,0,0])==d
    normal=list(map(Q,a['normal']))
    H=support(rows,normal)
    assert H==Q(a['support'])
    assert len(a['corners'])==16
    assert sorted(v['mask']for v in a['corners'])==[''.join(k)for k in product('01',repeat=4)]
    lower=False
    for r in a['corners']:
        bits=list(map(int,r['mask']))
        # Reconstruct each binary assignment directly from the membership rows.
        target=[sum(w[k]*bits[b]for _,_,b,w in rows)for k in range(4)]
        assert target==list(map(Q,r['goal']))
        comp=defaultdict(list)
        for s,x,raw,pick in r['mixture']:
            weight=Q(x);cut=Q(raw)
            assert s in CELLS and 0<weight<=1 and set(pick)<=set(range(4))
            assert any(t==s and z==cut for t,z,b,w in rows)
            comp[s].append((weight,cut,set(pick)))
        assert all(sum(x for x,l,pick in comp[s])==1 for s in CELLS)
        fit=[Q()]*4
        for s,z,b,w in rows:
            v=sum(x for x,l,pick in comp[s] if z>l or (z==l and b in pick))
            for k in range(4): fit[k]+=v*w[k]
        err=max(abs(v-u)for v,u in zip(target,fit))
        assert err==Q(r['achieved_error']) and err<=mx
        if r['mask']==a['worst']:
            assert dot(normal,target)-H==mx
            lower=True
    assert lower
    return (d,mx)

def main(root):
    cert=json.loads((root/'summary_corners.json').read_text())
    with (root/'summary_distance.csv').open()as f: table=list(csv.DictReader(f))
    assert len(table)==len(cert)==4
    assert {(a['year'],a['arm'])for a in cert}==set(SAMPLES)|{(y,'Control')for y,_ in SAMPLES}
    for a,t in zip(cert,table):
        assert [str(a['year']),a['arm'],a['lambda_low']]==[t[k]for k in ['year','arm','lambda_low']]
        d,mx=certify(a)
        assert [d,mx]==[Q(t[k])for k in ('bins_unit','overlap_unit')]
        assert [d/20,mx/20]==[Q(t[k])for k in ('bins_at_05','overlap_at_05')]
        assert [float(5*d),float(5*mx)]==[float(t[k])for k in ('bins_pp','overlap_pp')]
        assert t['worst_mask']==a['worst'] and t['signed'].split('|')==a['normal']
    for field in ('mask','support','weight','target','direction','max'):
        obj=copy.deepcopy(cert[0]);c=obj['corners'][0]
        if field=='mask':c['mask']='1111'
        if field=='support':obj['support']=str(Q(obj['support'])+Q(1,10**16))
        if field=='weight':c['mixture'][0][1]='0'
        if field=='target':c['goal'][0]='1'
        if field=='direction':obj['normal']=['0']*4
        if field=='max':obj['overlap']=str(Q(obj['overlap'])+Q(1,10**16))
        try:certify(obj)
        except AssertionError:continue
        raise ArithmeticError('bad '+field+' accepted')
    print('PASS: four exact two-bin solutions, all 64 corners, four sharp directions, six mutations.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    main(Path(sys.argv[1]))
