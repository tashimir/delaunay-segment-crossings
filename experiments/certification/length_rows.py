# Exact clipping for facet counts on concentric subsegments.
import math
from fractions import Fraction as Q

TORUS_O=(Q(0.071),Q(0),Q(0.053))

CASES={
 'disk':('ball',2,2,(2,1),(Q(0),)*2,Q(1,8)),
 'ellipse3':('quadratic',3,2,(0,2,1),(Q(0),)*3,Q(1,8)),
 'mobile5':('quadratic',5,2,(0,2,1,0,0),(Q(0),)*5,Q(1,8)),
 'torus_circle':('torus',3,2,(1,0,0),TORUS_O,Q(0.3)),
 'torus_moving':('torus',3,2,(0,0,1),TORUS_O,Q(0.3)),
}

LENGTHS=(32,16,8,4,2,1)

SCALED=(Q(1,4),Q(1,2),Q(1),Q(2),Q(4),Q(8))

def rows(case,n,path):
    fam,d,delta,V,O,H=CASES[case]
    norm2=sum(v*v for v in V); scale=math.sqrt(norm2); cuts=[]
    centers=[hi for lo,hi,ids in path[:-1]]
    def cut(kind,label,w,compare):
        if not path:
            cells=0; fac=0; full=False; clip=0.; desc=[]
        else:
            lo,hi=path[0][0],path[-1][1]
            pos=(lo<0 or compare(lo)<0) and (hi>0 or compare(hi)<0)
            full=lo<0<hi and compare(lo)>=0 and compare(hi)>=0
            left='-w' if lo<0 and compare(lo)>=0 else str(lo)
            right='w' if hi>0 and compare(hi)>=0 else str(hi)
            fac=sum(compare(t)<0 for t in centers) if pos else 0
            cells=fac+1 if pos else 0
            desc=[left,right] if pos else []
            clip=(float(w) if right=='w' else float(hi))-(float(-w) if left=='-w' else float(lo)) if pos else 0.
        return dict(kind=kind,label=label,length=2*float(w)*scale,covered_length=clip*scale,
                    exact_clip=desc,full=full,cells=cells,facets=fac,status='ok')
    sign=lambda x:(x>0)-(x<0)
    for div in LENGTHS:
        w=H/div
        r=cut('fixed',f'1/{div}',w,lambda t:sign(abs(t)-w))
        r['exact_w']=str(w); cuts.append(r)
    for x in SCALED:
        v=x**(2*delta); s=lambda t:(4*norm2*t*t)**delta*n*n
        w=float(x)/(2*scale*n**(1/delta))
        if s(H)<v:
            cuts.append(dict(kind='scaled',label=str(x),status='outside_maximal_segment')); continue
        r=cut('scaled',str(x),w,lambda t:sign(s(t)-v))
        r['exact_w_2delta']=str(v/(Q(n*n)*(4*norm2)**delta)); cuts.append(r)
    for b in range(8):
        step=H/4; a=-H+b*step; z=a+step
        overlap=max(Q(0),min(z,path[-1][1])-max(a,path[0][0])) if path else Q(0)
        cuts.append(dict(kind='bin',label=str(b),length=float(step)*scale,covered_length=float(overlap)*scale,
                         full=overlap==step,exact_covered_width=str(overlap),
                         facets=sum(a<=t<z for t in centers),status='ok'))
    assert cuts[5]['cells']==len(path)
    assert len(cuts)==20 and sum(r['facets'] for r in cuts[-8:])==len(centers)
    return cuts
