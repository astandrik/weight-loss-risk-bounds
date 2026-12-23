"""Quantify the choice of tolerances for the fixed arms, after ties can separate.

No outcome values are used. Each cell of an arm contributes a convex combination
of upper sets. LP solutions nominate which sets to use. All mixtures, attainable
errors and sharp lower bounds are then recomputed on the rational input.
"""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from collections import defaultdict
from statistics import median
import sys,json
import numpy as np
from scipy.optimize import linprog
from source import groups,SAMPLES,CELLS,save

def strata(year,label,active):
    panels=[]
    for cell in groups(year,['Control',label]):
        med=median(p.a for arm in cell for p in arm)
        arm=cell[active]
        panels.append([(m.loss(),2*int(m.loss()>=Q(1,10))+int(m.a>=med),
                        Q(1,6*len(arm))) for m in arm])
    return panels

def weights(panels):
    # category order: low/light, low/heavy, high/light, high/heavy
    groups=[{0,1},{2,3},{0,2},{1,3}]
    mass=[sum(w for cell in panels for _,c,w in cell if c in g)for g in groups]
    assert min(mass)>0 and sum(mass[:2])==sum(mass[2:])==1
    def feat(c,w):return tuple(w*(c in g)/p for g,p in zip(groups,mass))
    return [[(z,c,feat(c,w))for z,c,w in p]for p in panels]

def aggregate(cell):
    cell=tuple(cell)
    return tuple(sum((u[k]for _,_,u in cell),Q())for k in range(4))

def sharp(stats):
    # The error for the all-arm row is bounded by the worst of its two bins.
    p,q,_,_=zip(*(aggregate(cell)for cell in stats))
    grid={Q(),Q(1)}|{b/(a+b) for a,b in zip(p,q)if a+b}
    scores={t:sum(min(a*t,b*(1-t)) for a,b in zip(p,q))for t in grid}
    direction=max(sorted(grid),key=scores.get)
    delta=scores[direction]
    # A common constant per stratum balances the errors at the corner (1,0).
    budget=Q(1);primal=[Q()]*6
    for s in sorted(range(6),key=lambda h:-p[h]/(p[h]+q[h])):
        primal[s]=min(Q(1),budget/(p[s]+q[s]))
        budget-=primal[s]*(p[s]+q[s])
    assert not budget and delta==sum(v*b for v,b in zip(primal,q))
    assert delta==1-sum(v*a for v,a in zip(primal,p))
    assert 0<=delta<=Q(1,2)
    return delta,direction,primal

def steps(cell):
    # For a linear objective each identical category at a tied knot may be
    # turned on as a whole. All other knots are fixed by the cutoff.
    levels=defaultdict(list)
    for z,c,u in cell:levels[z].append((z,c,u))
    larger=[]; answer={}
    for z,block in sorted(levels.items(),reverse=True):
        kinds=sorted({r[1]for r in block})
        for bits in product((0,1),repeat=len(kinds)):
            keep=[c for c,on in zip(kinds,bits) if on]
            y=aggregate(larger+[r for r in block if r[1]in keep])
            answer.setdefault(y,(str(z),keep))
        larger+=block
    return [(x,q)for x,q in answer.items()]

def unique_solution(mat,rhs):
    # Rectangular system. Drop redundant equations only after checking consistency.
    rows=[[Q(t) for t in row]+[Q(b)] for row,b in zip(mat,rhs)]
    n=len(rows[0])-1
    for i in range(n):
        j=next(j for j in range(i,len(rows)) if rows[j][i])
        rows[i],rows[j]=rows[j],rows[i]
        rows[i]=[q/rows[i][i]for q in rows[i]]
        for j,r in enumerate(rows):
            if j!=i and r[i]:rows[j]=[v-r[i]*z for v,z in zip(r,rows[i])]
    assert all(all(not q for q in r)for r in rows[n:])
    return [r[-1]for r in rows[:n]]

def fit(coords,cell_ids,tables,goal):
    n=len(coords)
    # Six probability simplexes. All endpoints use the same mixture per stratum.
    mat=np.array(coords,dtype=float).T
    side=np.vstack([mat,-mat])
    A=np.column_stack([side,-np.ones(8)])
    b=np.asarray([*goal,*[-z for z in goal]],dtype=float)
    C=np.array([[int(j==s)for j in cell_ids]+[0]for s in range(6)])
    sol=linprog([0]*n+[1],A_ub=A,b_ub=b,A_eq=C,b_eq=np.ones(6),
                method='highs-ds',bounds=(0,None), options={'primal_feasibility_tolerance':1e-9,
                'dual_feasibility_tolerance':1e-9})
    assert sol.success
    used=[j for j,v in enumerate(sol.x[:-1]) if v>1e-10]
    eq=[[int(cell_ids[j]==s)for j in used]+[0]for s in range(6)]
    rhs=[1]*6
    if sol.fun<1e-10:
        eq.append([0]*len(used)+[1]);rhs.append(0)
    for k,h in enumerate(sol.slack):
        if abs(h)<1e-9:
            sign=1 if k<4 else -1
            eq.append([sign*coords[j][k%4]for j in used]+[-1]);rhs.append(sign*goal[k%4])
    *mix,t=unique_solution(eq,rhs)
    assert all(q>=0 for q in mix)
    assert abs(float(t)-sol.fun)<1e-8
    assert all(sum(q for j,q in zip(used,mix) if cell_ids[j]==s)==1 for s in range(6))
    got=[sum(q*coords[j][k]for j,q in zip(used,mix))for k in range(4)]
    assert max(abs(x-y)for x,y in zip(got,goal))==t
    return t,[(CELLS[cell_ids[j]],str(q),*tables[j]) for j,q in zip(used,mix) if q]

def expose(stats,entries,corner):
    """Recover a two-row normal from a fractional threshold mixture and verify
    against all conditional upper sets. This step checks a property of the data,
    not a general assertion that two rows attain every Hausdorff distance."""
    pools=defaultdict(list)
    for key,p,cut,keep in corner['mixture']:
        s=CELLS.index(key)
        if Q(p)==0:continue
        selected=[t for t in stats[s] if t[0]>Q(cut) or (t[0]==Q(cut) and t[1]in keep)]
        pools[s].append(aggregate(selected))
    for a,b in ((0,1),(2,3),(1,0),(3,2)):
        if Q(corner['goal'][a])!=1 or Q(corner['goal'][b])!=0:continue
        grid={Q(),Q(1)}
        for k in pools.values():
            for x,y in product(k,repeat=2):
                r=x[a]-y[a];s=x[b]-y[b]
                if r+s and 0<=s/(r+s)<=1:grid.add(s/(r+s))
        for lam in sorted(grid):
            d=[Q()]*4
            d[a]=lam;d[b]=lam-1
            v=sum(max(sum(x*y for x,y in zip(pt,d))for pt,_ in cell) for cell in entries)
            if lam-v==Q(corner['achieved_error']):
                return list(map(str,d)),str(v)
    raise AssertionError('No matching two-coordinate lower certificate')

def audit(year,label,arm):
    stats=weights(strata(year,label,arm))
    coeff,lam,equalizer=sharp(stats)
    cuts=[];coords=[];ids=[]
    entries=[steps(cell) for cell in stats]
    for s,cell in enumerate(entries):
        for x,info in cell:
            coords.append(x);ids.append(s);cuts.append(info)
    values=[];witnesses=[]
    for bits in product((0,1),repeat=4):
        goal=aggregate(o for cell in stats for o in cell if bits[o[1]])
        if len(set(bits))==1:assert goal==tuple(map(Q,bits))
        t,w=fit(coords,ids,cuts,goal)
        if len(set(bits))==1:assert t==0
        values.append(t)
        witnesses.append(dict(mask=''.join(map(str,bits)),goal=list(map(str,goal)),
                              achieved_error=str(t),mixture=w))
    mx=max(values)
    print(year,arm,'bins',float(coeff)*5,'lambda',lam,'both partitions (candidate)',float(mx)*5,
          'at',witnesses[values.index(mx)]['mask'],flush=True)
    best=witnesses[values.index(mx)]
    d,h=expose(stats,entries,best)
    return (coeff,mx),dict(year=year,arm=label if arm else 'Control',
        lambda_low=str(lam),one_arm=str(coeff),by_stratum=list(map(str,equalizer)),
        overlap=str(mx),worst=best['mask'],normal=d,support=h,corners=witnesses)

def main(folder):
    rows=[];history=[]
    for year,label in SAMPLES:
        for i in [0,1]:
            (d,mx),r=audit(year,label,i)
            assert d<=mx<=Q(1,2)
            rows.append(dict(year=year,arm=r['arm'],lambda_low=r['lambda_low'],
                        bins_unit=str(d),bins_at_05=str(d/20),bins_pp=float(5*d),
                        overlap_unit=str(mx),overlap_at_05=str(mx/20),overlap_pp=float(5*mx),
                        worst_mask=r['worst'],signed='|'.join(r['normal'])))
            history.append(r)
    save(folder/'summary_distance.csv',rows)
    with (folder/'summary_corners.json').open('x')as h:json.dump(history,h,indent=2);h.write('\n')
if __name__=='__main__':
    assert __debug__
    main(Path(sys.argv[1]))
