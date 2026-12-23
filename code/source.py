"""Only worksheet cells are read. No formulas, external references or macros are executed."""
from pathlib import Path
import os
from xml.etree import ElementTree as ET
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from zipfile import ZipFile
import re, csv, hashlib, json, sys

ROOT=Path(__file__).resolve().parents[1]
INPUT=Path(os.environ.get('WLR_INPUTS',ROOT/'input'))
NO_ANNUAL=os.environ.get('WLR_WEIGHTS_ONLY')=='1'
WEIGHTS='ITP_bodyweight_all_cohorts.xlsx'
CHECK='bad1d2113547c2b69296be90717145ef4fbc0edd56e0b51fc8e2046cd58a7e9e'

def sheet(path):
    with ZipFile(path) as z:
        assert z.testzip() is None
        shared=[]
        if 'xl/sharedStrings.xml' in z.namelist():
            for x in ET.fromstring(z.read('xl/sharedStrings.xml')).findall('{*}si'):
                shared.append(''.join(x.itertext()))
        assert sum(m.file_size for m in z.infolist())<200_000_000
        cols={}
        with z.open('xl/worksheets/sheet1.xml') as f:
            for ev,r in ET.iterparse(f,events=('end',)):
                if r.tag.rsplit('}',1)[-1]!='row':continue
                n=int(r.get('r'))
                vs={}
                for cell in r.findall('{*}c'):
                    k=re.fullmatch(r'([A-Z]+)([0-9]+)',cell.get('r'))
                    assert k and int(k.group(2))==n
                    a=k.group(1); t=cell.get('t')
                    if t=='inlineStr':
                        v=''.join(cell.itertext())
                    else:
                        v=cell.findtext('{*}v')
                        if t=='s' and v is not None:v=shared[int(v)]
                    if v is not None and v.strip():vs[a]=v.strip()
                r.clear()
                if n==1:
                    cols=vs
                    assert len(set(cols.values()))==len(cols)>0
                elif vs:
                    yield {'row':n,**{cols[a]:v for a,v in vs.items() if a in cols}}

def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def save(p,rows):
    rows=list(rows); assert rows
    with p.open('x',newline='',encoding='utf8') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        w.writeheader()
        for v in rows:
            assert v.keys()==rows[0].keys()
            w.writerow(v)
    return rows

from typing import NamedTuple
class Animal(NamedTuple):
    row:int
    year:int
    cell:str
    arm:str
    death:bool
    age:int
    a:object
    b:object
    vendor:str
    flagged:bool
    start:object
    def good(self):
        return self.a is not None and self.b is not None
    def loss(self):
        return 1-self.b/self.a
    def outcome(self,t=1000):
        if self.age>t:return 0
        if self.death:return 1
        return 0 if self.age==t else None
    def bounds(self,precision=F(0)):
        if not self.good():
            return (F(-100),F(1))
        assert min(self.a,self.b)>precision>=0
        return (1-(self.b+precision)/(self.a-precision),1-(self.b-precision)/(self.a+precision))

CELLS=['f_TJL','f_UM','f_UT','m_TJL','m_UM','m_UT']
SCHEDULES={
    2009:['Control','Rapa_hi','Rapa_mid','Rapa_lo'],
    2015:['Control','rapa_hi_continuous','rapa_hi_cycle','rapa_hi_start_stop']
}
SAMPLES=[(k,v[1])for k,v in SCHEDULES.items()]
SLOTS=[('bw_6',183),('bw_12',365),('bw_18',548),('bw_24',730)]

def animal(r,checklate=True):
    exact=[F(r[k])if k in r and F(10)<=F(r[k])<=100 else None for k,d in SLOTS]
    age=int(r['lifespan_days']); year=int(r['cohort'][1:])
    bad=any(v and d>age+31 for v,(_,d)in zip(exact,SLOTS))
    a,b=[None if d>age or (bad and checklate) else v for v,(_,d)in zip(exact,SLOTS)][2:]
    start=int(re.match(r'\d+',r['age_initiation']).group())if 'age_initiation'in r else None
    assert (r['dead'],r['status'])in [('0','removed'),('1','dead')]
    return Animal(r['row'],year,r['sex']+'_'+r['site'],r['group'],r['dead']=='1',age,a,b,r.get('bw_source',''),bad,start)

def audit_source(path=INPUT):
    assert digest(path/WEIGHTS)==CHECK
    raw=list(sheet(path/WEIGHTS)); assert len(raw)==36973
    assert len(set((r['cohort'],r['id'])for r in raw))==len(raw)
    annual=[]
    for y in ([] if NO_ANNUAL else SCHEDULES):
        af=path/f'C{y}.xlsx'
        src=list(sheet(af))
        book={r['id']:r for r in raw if r['cohort']=='C'+str(y)}
        assert len(set(r['id']for r in src))==len(src)==len(book)
        assert set(book)==set(r['id']for r in src)
        items=['population','cohort','site','id','sex','group','dose','age_initiation','status','dead','age']
        for r in src:
            q=book[r['id']]
            assert all(r.get(k)==q.get('lifespan_days' if k=='age' else k)for k in items)
        annual.append(dict(year=y,rows=len(book),fields=len(items),sha256=digest(af)))
    pop=tuple(map(animal,raw))
    assert set(r.cell for r in pop)==set(CELLS)
    return pop,annual

@lru_cache(maxsize=None)
def population():
    return audit_source()[0]

def eligible(p,landmark=730,missing=False):
    return p.age>landmark and (p.good() or missing)

def groups(y,arms,pop=None,landmark=730,missing=False,cells=CELLS):
    bins={(a,s):[] for a in arms for s in cells}
    for i in population()if pop is None else pop:
        if i.year==y and (i.arm,i.cell)in bins and eligible(i,landmark,missing):bins[i.arm,i.cell].append(i)
    return [[bins[a,s] for a in arms]for s in cells]

def export(dest):
    pop,annual=audit_source()
    if not NO_ANNUAL:save(dest/'annual.csv',annual)
    c=[]
    for y,arms in SCHEDULES.items():
        for a in arms:
            for s in CELLS+['overall']:
                z=[i for i in pop if i.year==y and i.arm==a and (i.cell==s or s=='overall')]
                seen=[i for i in z if eligible(i)]
                c.append(dict(year=y,arm=a,cell=s,start=len(z),end_by_730=sum(i.death and i.age<=730 for i in z),
                    removed_by_730=sum(not i.death and i.age<=730 for i in z),alive=sum(i.age>730 for i in z),
                    paired=len(seen),flagged=sum(i.flagged for i in z),
                    gn=sum(i.vendor=='GeneNetwork'for i in seen),mpd=sum(i.vendor=='MPD'for i in seen),
                    loss10=sum(i.loss()>=F(1,10)for i in seen),death=sum(i.outcome()==1 for i in seen),
                    censored=sum(i.outcome()is None for i in seen),
                    last_start=','.join(str(j)for j in sorted(set(i.start for i in z)))))
    save(dest/'counts.csv',c)
    if NO_ANNUAL:print('Longitudinal workbook only. Validation against annual files skipped.')
    else:print('Checked',sum(x['rows']for x in annual),'individual ITP entries and 11 fields')
if __name__=='__main__':
    export(Path(sys.argv[1]))
