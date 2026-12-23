"""Supply an auditable threshold table and exact rational certificates independent of LP routines."""
from source import *
from collections import Counter
from fractions import Fraction as Q
from math import lcm
from itertools import combinations,product

def cell(c,t,p=(1,-1)):
    ca=Counter(x.loss() for x in c);tr=Counter(x.loss() for x in t)
    common=ca.keys()&tr.keys();support=sorted(ca.keys()|tr.keys(),reverse=True)
    hits=0;cx=ty=0;table=[];choice='never';pr=pt=0
    for z in support:
        cx+=ca[z];ty+=tr[z]
        val=Q(p[0])*Q(cx,len(c))+Q(p[1])*Q(ty,len(t))
        table.append(dict(z_exact=str(z),z_approx=float(z),c_at=ca[z],t_at=tr[z],
                          c_tail=cx,t_tail=ty,signed_value=str(val)))
        if val>hits:hits=val;choice=str(z);pr=cx;pt=ty
    assert cx==len(c)and ty==len(t)
    overlap=sum((min(Q(ca[z],cx),Q(tr[z],ty))for z in common),start=Q())
    vals=dict(distinct_shared=len(common),same_pairs=sum(ca[z]*tr[z] for z in common),
              c_in_ties=sum(ca[z]for z in common),t_in_ties=sum(tr[z]for z in common),
              overlap=str(overlap),tv=str(1-overlap),c_at_cut=pr,t_at_cut=pt,cut=choice,cap=str(hits))
    return table,vals

def extreme(gs,p):
    z=[cell(*g,p)[1]for g in gs]
    x=sum(Q(s['c_at_cut'],len(g[0]))for g,s in zip(gs,z))/len(gs)
    y=sum(Q(s['t_at_cut'],len(g[1]))for g,s in zip(gs,z))/len(gs)
    return (x,y),[r['cut']for r in z]

def observed(gs):
    by_arm=list(zip(*gs))
    c=sum(Q(sum(i.outcome()==1 for i in a),len(a))for a in by_arm[0])/len(gs)
    t=sum(Q(sum(i.outcome()!=0 for i in a),len(a))for a in by_arm[1])/len(gs)
    return c,t

def main(p):
    cert=json.loads((p/'proof_fit.json').read_text())
    tables=[];cells=[];solutions=[];primary=[]
    for year,a in SAMPLES:
        gs=groups(year,['Control',a])
        for name,(c,t)in zip(CELLS,gs):
            table,agg=cell(c,t)
            tables.extend(dict(year=year,cell=name,**z)for z in table)
            rr=dict(year=year,cell=name)
            for lab,arm in [('c',c),('t',t)]:
                rr[lab+'_n']=len(arm)
                rr[lab+'_dead']=sum(i.outcome()==1 for i in arm)
                rr[lab+'_cens']=sum(i.outcome()==None for i in arm)
                rr[lab+'_gn']=sum(i.vendor=='GeneNetwork'for i in arm)
                rr[lab+'_mpd']=sum(i.vendor=='MPD'for i in arm)
            cells.append(dict(**rr,**agg))
        rec=next(j['cert']for j in cert if j['arms']=='primary'and j['outcomes']=='box'and
                 j['criterion']=='error'and j['sample']=='paired' and j['year']==year)
        (x,cuts1),(y,cuts2)=[extreme(gs,d)for w,d in rec['mixture']]
        c,t=observed(gs)
        slope=(x[1]-y[1])/(sum(x)-sum(y))
        normal=(slope,slope-1)
        def sign(pt):return sum(u*v for u,v in zip(pt,normal))
        support=sign(extreme(gs,normal)[0])
        assert 0<slope<1 and sign(x)==support==sign(y)
        delta=sign((c,t))-support
        beta=delta/(slope-support)
        for typ,b in [('means',Q()),('drift',beta)]:
            shifted=((c-b)/(1-b),t/(1-b))
            mix=(sum(shifted)-sum(y))/(sum(x)-sum(y))
            q=[(1-b)*(mix*r+(1-mix)*s)for r,s in zip(x,y)]
            q[0]+=b
            assert 0<=mix<=1 and 0<=b<=1
            assert q==[c,t] if typ=='drift' else q==[c-delta,t+delta]
            solutions.append(dict(year=year,objective=typ,control=str(c),treatment=str(t),lambda_c=str(slope),
               support=str(support),minimum=str(b if b else delta),weight_on_v1=str(mix),
               v1c=str(x[0]),v1t=str(x[1]),v2c=str(y[0]),v2t=str(y[1]),
               v1cuts='|'.join(cuts1),v2cuts='|'.join(cuts2),fitted_c=str(q[0]),fitted_t=str(q[1])))
        cap=sum(Q(r['cap'])for r in cells if r['year']==year)/6
        tv=sum(Q(r['tv'])for r in cells if r['year']==year)/6
        shared=[r for r in cells if r['year']==year]
        primary.append(dict(year=year,keys=sum(s['distinct_shared']for s in shared),
                            joint_pairs=sum(s['same_pairs']for s in shared),
                            control_in_ties=sum(s['c_in_ties']for s in shared),treated_in_ties=sum(s['t_in_ties']for s in shared),
                            overlap=float(1-tv),tv=float(tv),cap=float(cap),delta=float(delta),
                            drift=float(beta),contrast=float(c-t),gap=float(c-t-cap)))
    save(p/'loss_distributions.csv',tables)
    save(p/'empirical_cells.csv',cells)
    save(p/'exact_primary.csv',solutions)
    save(p/'tie_summary.csv',primary)
    original=json.loads((p/'proof_years.json').read_text())
    arms=['Control','Cur','GTE','MCTO','OAA','Res']
    assert all(r.outcome()is not None for cell_ in groups(2007,arms)for a in cell_ for r in a)
    results=[]
    def det(u,v,z):
        return (u[0]-z[0])*(v[1]-z[1])-(u[1]-z[1])*(v[0]-z[0])
    for pair in combinations(arms,2):
        g=groups(2007,list(pair))
        target=observed(g)
        record=next(q['cert']for q in original if q['year']==2007 and q['labels']==list(pair))
        vertices=[extreme(g,d) for _,d in record['mixture']]
        points=[x[0]for x in vertices]
        x,y,z=points
        vol=det(x,y,z)
        assert vol
        fractions=[det(target,y,z)/vol,det(x,target,z)/vol,det(x,y,target)/vol]
        assert min(fractions)>=0 and sum(fractions)==1
        assert tuple(sum(v[j]*w for w,v in zip(fractions,points))for j in range(2))==target
        for j,(vp,cut)in enumerate(vertices):
            results.append(dict(arm1=pair[0],arm2=pair[1],vertex=j+1,mass=str(fractions[j]),x=str(vp[0]),
                            y=str(vp[1]),target_x=str(target[0]),target_y=str(target[1]),cuts='|'.join(cut)))
    assert len(results)==45
    save(p/'C2007_exact.csv',results)
    print('Exact witnesses: 2 levels, 2 minimum arm deviations, 15 exact binary-complete pairs in C2007.')
if __name__=='__main__':main(Path(sys.argv[1]))
