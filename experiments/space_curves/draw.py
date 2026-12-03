# Delaunay tetrahedra intersected by a segment on two sampled space curves.
import numpy as np, sys
from itertools import combinations
from math import sqrt
from link_geometry import orbit, a, b
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor,white
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from fractions import Fraction
from pathlib import Path
import os
blue='#245877'; orange='#AF512A'; ink='#253944'; grey='#CEDCE4'; purple='#823B70'; pale='#DCC5D6'; lite='#9AC1CB'; green='#337C85'; mut='#627684'; brown='#925023'
w=Path(__file__).resolve().parent
font_dir = Path(os.environ['CURVE_FONTS']) if 'CURVE_FONTS' in os.environ else Path(os.environ.get('WINDIR', '.')) / 'Fonts'
for name,s in [('body','arial.ttf'),('bold','arialbd.ttf'),('math','georgiai.ttf'),('greek','times.ttf')]:
    pdfmetrics.registerFont(TTFont(name,str(font_dir/s)))
from reportlab.pdfbase.pdfmetrics import getFont
assert all(ord(g) in getFont('greek').face.charToGlyph for g in '\u0393\u221e\u03b2\u03f1')
cv=Canvas(sys.argv[1],pagesize=(430,137),invariant=1,pageCompression=1,pdfVersion=(1,4))
cv.setTitle('Delaunay tetrahedra on two sampled space-curve constructions')
def C(c):return HexColor(c)
def st(P,c,lw,dash=None):
    if len(P)<2:return
    cv.saveState();cv.setLineWidth(lw);cv.setStrokeColor(C(c));cv.setLineCap(1);cv.setLineJoin(1)
    if dash:cv.setDash(dash)
    p=cv.beginPath();p.moveTo(*P[0][:2])
    for a in P[1:]:p.lineTo(*a[:2])
    cv.drawPath(p,stroke=1,fill=0);cv.restoreState()
def fill(P,c,alpha=1):
    cv.saveState();cv.setFillColor(C(c));cv.setFillAlpha(alpha)
    p=cv.beginPath();p.moveTo(*P[0][:2])
    for q in P[1:]:p.lineTo(*q[:2])
    p.close();cv.drawPath(p,fill=1,stroke=0);cv.restoreState()
def dot(p,r,c):
    cv.setFillColor(C(c));cv.circle(*p[:2],r,fill=1,stroke=0)
def label(p,s,c=ink,font='bold',size=10,align='l'):
    cv.setFillColor(C(c));cv.setFont(font,size)
    {'l': cv.drawString, 'r':cv.drawRightString, 'c':cv.drawCentredString}[align](*p,s)
def det(u,v,z):return sum(u[i]*(v[(i+1)%3]*z[(i+2)%3]-v[(i+2)%3]*z[(i+1)%3]) for i in range(3))
def minus(u,v):return tuple(x-y for x,y in zip(u,v))
def exact_factory(X,P,Q):
    dd=[v.as_integer_ratio() for v in [*map(float,X.ravel()),*map(float,P),*map(float,Q)]]
    d=max(y for x,y in dd); p=[x*(d//y) for x,y in dd]
    p=[tuple(p[i:i+3]) for i in range(0,len(p),3)]
    pts,P,Q=p[:-2],p[-2],p[-1]
    ns=[sum(t*t for t in p) for p in pts]
    def cert(t):
        j0=t[0]; o=pts[j0]; U=[minus(pts[x],o) for x in t[1:]]; delta=det(*U); assert delta
        z=[ns[k]-ns[j0] for k in t[1:]]
        co=list(zip(*U))
        A=[det(*[z if i==j else co[i] for i in range(3)]) for j in range(3)]
        sgn=1 if delta>0 else -1
        assert all(sgn*(delta*(ns[i]-ns[j0])-sum(a*(p-q) for a,p,q in zip(A,v,o)))>0 for i,v in enumerate(pts) if i not in t),t
        def cof(p):
            g=minus(p,o)
            v=[sgn*det(*[g if i==j else U[i] for i in range(3)]) for j in range(3)]
            return [abs(delta)-sum(v),*v]
        x,y=cof(P),cof(Q);lo,hi=Fraction(0),Fraction(1)
        for u,v in zip(x,y):
            if min(u,v)>0:continue
            assert max(u,v)>0
            t0=Fraction(u,u-v)
            if u<=0:lo=max(lo,t0)
            else:hi=min(hi,t0)
        assert lo<hi,t
        return lo,hi
    return cert
def unit(a):return a/np.linalg.norm(a)
def camera(az,el,spin):
    az,el,spin=np.deg2rad([az,el,spin])
    Z=np.array([np.cos(el)*np.cos(az),np.cos(el)*np.sin(az),np.sin(el)])
    U=unit(np.cross([0,0,1],Z));V=np.cross(Z,U)
    return np.stack([np.cos(spin)*U+np.sin(spin)*V,-np.sin(spin)*U+np.cos(spin)*V,Z],axis=1)
def hull(P):
    z=sorted(map(tuple,P[:,:2]))
    def h(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    def lower(p):
        out=[]
        for x in p:
            while len(out)>1 and h(*out[-2:],x)<=0:out.pop()
            out.append(x)
        return out[:-1]
    return lower(z)+lower(z[::-1])
def draw_tets(q,tets,base,accent):
    ed=set()
    for t in tets:
        fill(hull(q[t]),base,.33)
        ed.update(tuple(sorted((i,j))) for i,j in combinations(t,2))
    for i,j in sorted(ed):st([q[i],q[j]],accent,.42)
def order(by,xyz,P,Q,cert):
    key=max(by,key=lambda k:len(by[k])); stock=[(*key,*f) for f in by[key]]
    records=sorted((cert(t),t) for t in stock)
    linked=[[]]
    for rec in records:
        if linked[-1] and linked[-1][-1][0][1]!=rec[0][0]:linked.append([])
        linked[-1].append(rec)
    run=max(linked,key=len)
    length=min(8,len(run))
    at=(len(run)-length)//2
    return key,records,run[at:at+length]

def sphere(p,r):
    xy=p[:2]; cv.saveState()
    disk=cv.beginPath();disk.circle(*xy,r);cv.clipPath(disk,stroke=0,fill=0)
    cv.setFillAlpha(.16)
    cv.radialGradient(xy[0]-.31*r,xy[1]+.40*r,1.65*r,[C('#FFFFFF'),C('#DBEAF0'),C('#83A9B7')],[0,.49,1],extend=True)
    cv.restoreState()
    cv.setStrokeColor(C('#A8BBC2'));cv.setLineWidth(.57);cv.circle(*xy,r,stroke=1,fill=0)

def variable_sphere(ind,xyz,key,ph):
    if ind==0:
        t=float(ph[key[0]])
        assert abs(t)<1/32
        return np.array([-np.cos(t),-np.sin(t),t]),2.
    t=float(ph[key[0]])
    mm=3+np.cos(2*t)/b
    c=np.array([4/a*np.cos(t),4/a*np.sin(t),-np.sin(2*t)/b])/mm
    return c,np.sqrt(c@c-(3-np.cos(2*t)/b)/mm)

def fan_paint(q,ts,fills,edgecolor,anchor=None,preview=False):
    seen={}; edges=set()
    for t in ts:
        edges.update(tuple(sorted((i,j))) for i,j in combinations(t,2))
        for f in combinations(t,3):
            k=tuple(sorted(f));seen[k]=seen.get(k,0)+1
    rim=[f for f,n in seen.items() if n==1]
    faces=sorted(rim,key=lambda f:q[list(f),2].mean(),reverse=False)
    if preview:
        if anchor is not None: fill(hull(q[sorted({i for t in ts for i in t})]),fills[0],.18)
        faces=[]
    for rank,f in enumerate(faces):
        pp=q[list(f)]
        normal=np.cross(pp[1]-pp[0],pp[2]-pp[0])
        n=np.linalg.norm(normal)+1e-9
        if anchor is None: reach=1
        else:reach=.80+.25*abs(normal[2])/n
        fill(pp,fills[rank%len(fills)],.12*reach)
    for i,j in sorted(edges):
        st([q[i],q[j]],edgecolor,.34 if preview else .43)


petrol='#137878'; faded=['#829FAC','#81A9A4']; edge='#915125'; mark='#414C5B'; path='#82356E'
facets=((0,1,2),(0,1,3),(0,2,3),(1,2,3))
def clip_poly(pp,ax,bnd,sign):
    out=[]
    for a,b in zip(pp,np.roll(pp,-1,axis=0)):
        u,v=sign*(a[ax]-bnd),sign*(b[ax]-bnd)
        if u>=-1e-14:out.append(a)
        if (u>=0)!=(v>=0):out.append(a+u/(u-v)*(b-a))
    return np.asarray(out)
def slice_tet(pp,z):
    out=[]
    for a,b in combinations(pp,2):
        if (a[2]-z)*(b[2]-z)<0:
            u=(z-a[2])/(b[2]-a[2]);out.append(a+u*(b-a))
    if len(out)<3:return []
    a=np.asarray(out); cen=a[:,:2].mean(0)
    return a[np.argsort(np.arctan2(a[:,1]-cen[1],a[:,0]-cen[0]))]
def mesh_for(pts, half, tol=2e-8):
    n=[]; k=[]
    for i in range(4):
        a,b,c=np.delete(pts,i,axis=0)
        normal=unit(np.cross(b-a,c-a))
        if normal@(pts[i]-a)>0:normal=-normal
        n.append(normal);k.append(normal@a)
    for i in range(3):
        d=np.eye(3)[i]
        n.extend((d,-d));k.extend((half[i],half[i]))
    n,k=np.array(n),np.array(k)
    triples=np.array(list(combinations(range(10),3)))
    m=n[triples]
    keep=abs(np.linalg.det(m))>2e-12; triples=triples[keep]
    cand=np.linalg.solve(m[keep],k[triples,None])[...,0]
    cand=cand[np.all(cand@n.T<=k+tol,axis=1)]
    verts=[]
    for pp in cand:
        if all(np.linalg.norm(pp-q)>2*tol for q in verts):verts.append(pp)
    verts=np.array(verts)
    assert len(verts)>=4
    cen=np.mean(verts,axis=0); faces=[]; vol=0.
    for j,d in enumerate(n):
        face=verts[np.abs(verts@d-k[j])<4*tol]
        if len(face)<3:continue
        cen2=face.mean(0); U=unit(face[0]-cen2); V=np.cross(d,U)
        face=face[np.argsort(np.arctan2((face-cen2)@V,(face-cen2)@U))]
        for jj in range(1,len(face)-1):
            vol+=abs(np.dot(face[0]-cen,np.cross(face[jj]-cen,face[jj+1]-cen)))/6.
        faces.append((face,d,j))
    assert vol>0 and np.max(verts@n.T-k)<3e-8
    ed={}
    for face,_,_ in faces:
        ids=[np.argmin(np.linalg.norm(verts-pt,axis=1)) for pt in face]
        for j in range(len(ids)):
            e=tuple(sorted((ids[j-1],ids[j])));ed[e]=ed.get(e,0)+1
    assert set(ed.values())=={2},ed
    assert len(verts)-len(ed)+len(faces)==2
    return faces, vol, n, k

def draw_over(x0,ind,xyz,P,Q,by,curves,comp,cam,phase):
    key,records,chain=order(by,xyz,P,Q,exact_factory(xyz,P,Q))
    chain=max(np.split(np.arange(len(records)),[i for i in range(1,len(records)) if records[i-1][0][1]!=records[i][0][0]]),key=len)
    chain=[records[i] for i in chain]
    def walk(t):return P+float(t)*(Q-P)
    dur=float(chain[-1][0][1]-chain[0][0][0]); run=dur*np.linalg.norm(Q-P)
    A,B=walk(chain[0][0][0]),walk(chain[-1][0][1])
    center=(A+B)/2
    U=unit(Q-P); D=xyz[list(key)]
    Z=center-D.mean(0); Z=unit(Z-(Z@U)*U); V=np.cross(Z,U)
    M=np.stack([U,V,Z],axis=1)
    bx=np.array([run*.82,run*.48,run*.42])
    center=center+bx[1]*.07*V
    sp,R=variable_sphere(ind,xyz,key,phase)
    cs=sp@cam
    L=np.concatenate([p@cam for p,_ in curves])
    lo=np.minimum(L[:,:2].min(0),cs[:2]-R)
    hi=np.maximum(L[:,:2].max(0),cs[:2]+R)
    f=float(np.min(np.array([118,116])/(hi-lo)))
    offset=np.array([x0+63,62])-(lo+hi)*f/2
    def proj(a):
        q=(a@cam)*f;q[...,:2]+=offset
        return q
    q=proj(xyz); cc=proj(sp)
    sphere(cc,R*f)
    def draw_curve():
        for ic,(ys,col) in enumerate(curves):
            v=proj(ys)
            assert min(np.sum((ys-sp)**2,axis=1)-R*R)>-2e-8
            mid=(v[:-1]+v[1:])*.5
            back=(mid[:,2]<cc[2])&(np.linalg.norm(mid[:,:2]-cc[:2],axis=1)<R*f)
            cuts=np.r_[0,np.flatnonzero(back[1:]!=back[:-1])+1,len(back)]
            for i,j in zip(cuts[:-1],cuts[1:]):
                st(v[i:j+1],'#FFFFFF',2.16 if not back[i] else 1.62)
                st(v[i:j+1],faded[ic] if back[i] else col,1.20 if not back[i] else .87)
    draw_curve()
    ids=np.random.default_rng(114+ind).choice(len(xyz),72,replace=False)
    for i in ids:dot(q[i],.65,'#FFFFFF');dot(q[i],.45,blue if comp[i]==0 else petrol)
    focus=[t for _,t in chain]
    fan_paint(q,focus,['#E1BC96'],'#AF794B',key,preview=True)
    st(q[list(key)],'#FFFFFF',1.64);st(q[list(key)],edge,1.03)
    for p1 in q[list(key)]:dot(p1,1.36,'#FFFFFF');dot(p1,.87,edge)
    jo=q[list(key),:2]; g=(jo[0]*.57+jo[1]*.43 if ind==0 else jo[0]*.47+jo[1]*.53)
    dv=unit(jo[1]-jo[0]); nor=np.array([-dv[1],dv[0]])
    if nor[0]>0:nor=-nor
    nor=-nor
    dlab=nor*13+dv*3 if ind==0 else np.array([12.0,3.3])
    tail=g+.73*dlab
    ah=unit(tail-g); ahn=np.array([-ah[1],ah[0]])
    st([tail,g],edge,.5)
    fill([g,g+2.7*ah+.98*ahn,g+2.7*ah-.98*ahn],edge)
    label(g+1.16*dlab+[-1.7,-2.35],'e',edge,'math',8)
    qq=proj(np.array([P,Q]))
    p=proj(center)
    linecenter=proj((A+B)/2)
    d2=unit(qq[1,:2]-qq[0,:2])
    qq[:,:2]=linecenter[:2]+np.array([-9.,12.])[:,None]*d2
    if 'grid' in sys.argv:return
    box=np.array(list(__import__('itertools').product((-1.,1.),repeat=3)))*bx
    ob=proj(center+box@M.T)
    ob[:,:2]=p[:2]+(ob[:,:2]-p[:2])*(11.8/max(np.ptp(ob[:,:2],axis=0)))
    box_edges=[(i,j) for i,j in combinations(range(8),2) if bin(i^j).count('1')==1]
    fill(hull(ob),'#AAC3CC',.18)
    st(qq,path,1.31)
    for i,j in box_edges:st([ob[i],ob[j]],'#56636C',.48)
    if ind==0:
        label(qq[1,:2]+[3.2,1.6],'s',path,'math',8)
    else:
        label(qq[0,:2]+[10.2,5.7],'s',path,'math',8)
    x,y,W,H=x0+124,66,85,67
    xx,yy=x+W/2-1,y+H/2-2.25
    angle_x=np.deg2rad(float(sys.argv[2]) if len(sys.argv)==4 else 36.);angle_y=np.deg2rad(float(sys.argv[3]) if len(sys.argv)==4 else (-30. if ind==0 else -12.))
    cx,sx=np.cos(angle_x),np.sin(angle_x);cy,sy=np.cos(angle_y),np.sin(angle_y)
    rigid=np.array([[cy,0,sy],[sx*sy,cx,-sx*cy],[-cx*sy,sx,cx*cy]])
    rr=box@rigid.T
    mult=min((W-10)/np.ptp(rr[:,0]),(H-17)/np.ptp(rr[:,1]))
    conv=lambda g:np.array([xx,yy])+(g@rigid.T)[...,:2]*mult
    near=p[:2]; far=np.array([xx,yy])
    def on_rim(poly,A,B):
        hits=[]
        for e,f in zip(poly,poly[1:]+poly[:1]):
            E,F=np.array(e[:2]),np.array(f[:2])
            m=np.column_stack([B-A,E-F])
            if abs(np.linalg.det(m))<1e-10:continue
            t,v=np.linalg.solve(m,E-A)
            if -1e-9<=v<=1+1e-9 and 0.<=t<=1.:hits.append(t)
        assert hits
        return A+min(hits)*(B-A)
    start=on_rim(hull(ob),near,far)
    target=on_rim(hull(np.c_[conv(box),box[:,2]]),far,near)
    st([start,target],mark,.48,[2.05,1.48])
    def detail_poly(pp):
        for axis in (0,1):
            pp=clip_poly(pp,axis,-bx[axis],1)
            if len(pp)<3:return []
            pp=clip_poly(pp,axis,bx[axis],-1)
            if len(pp)<3:return []
        return pp
    cv.saveState()
    
    masks=cv.beginPath();masks.rect(x,y,W,H);cv.clipPath(masks,stroke=0,fill=0)
    local=(xyz-center)@M
    light=unit(np.array([-.36,.62,.70]))
    tones=np.array([[.89,.64,.41],[.93,.74,.53],[.86,.59,.36],[.95,.78,.56]])
    facets_to_draw=[]; vol=[]; midpoints=[]
    hi_rank=sorted(range(len(chain)),key=lambda i:chain[i][0][1]-chain[i][0][0],reverse=True)
    highlight={hi_rank[0],next(j for j in hi_rank[1:] if abs(j-hi_rank[0])>2)}
    for rank,((t0,t1),tet) in enumerate(chain):
        faces,volume,n,k=mesh_for(local[list(tet)]/run,bx/run)
        mid=(walk((t0+t1)/2)-center)@M/run
        assert np.all(mid@n.T<k+1e-9)
        vol.append(volume); midpoints.append(mid)
        for pp,normal,idx in faces:
            nn=normal@rigid.T
            strength=max(.0,nn@light)
            front=nn[2]>0.
            if idx<4:
                alpha=(.69 if front else .27) if rank in highlight else (.12 if front else .055)
            else:
                alpha=(.30 if front else .13) if rank in highlight else (.035 if front else .012)
            base=tones[rank%len(tones)]*(.73+.20*strength)+.095
            col='#'+''.join(f'{int(255*v):02X}' for v in np.clip(base,0,1))
            facets_to_draw.append(((pp@rigid.T)[:,2].mean(),pp*run,col,alpha,rank in highlight,idx,front))
    for _,pp,col,alpha,hi,idx,front in sorted(facets_to_draw,key=lambda q:q[0]):
        px=conv(pp)
        fill(px,col,alpha)
        if hi and idx<4:
            st(np.r_[px,px[:1]],'#976D49' if front else '#AA896C',.43 if front else .23)
        elif idx<4 and front:
            st(np.r_[px,px[:1]],'#B09173',.23)
    hidden_idx=int(np.argmin((box@rigid.T)[:,2]))
    for i,j in box_edges:
        hidden=hidden_idx in (i,j)
        st(conv(box[[i,j]]),'#94A2AB' if hidden else '#576671',.36 if hidden else .59,[1.4,1.22] if hidden else None)
    u0,u1=(np.array([P,Q])-center)@M
    dv=u1-u0; l0,l1=0.,1.
    for j in range(3):
        if abs(dv[j])<1e-14:
            assert abs(u0[j])<=bx[j]
            continue
        l,r=sorted(((-bx[j]-u0[j])/dv[j],(bx[j]-u0[j])/dv[j]))
        l0,l1=max(l0,l),min(l1,r)
    assert l0<float(chain[0][0][0])<float(chain[-1][0][1])<l1
    assert sum(vol)<=np.prod(2*bx/run)+1e-8
    aa,bb=conv(np.array([u0+l0*dv,u0+l1*dv]))
    st([aa,bb],path,1.04)
    for v in sorted({t for (l,r),_ in chain for t in (l,r)}):
        cp=conv((walk(v)-center)@M)
        dot(cp,.66,'#FFFFFF');dot(cp,.34,path)
    print(ind,'positive clipped volumes',len(vol),min(vol),max(vol),'selected',highlight,flush=True)
    label((float(conv(box)[:,0].max())+4.,bb[1]-2.1),'s',path,'math',7)
    cv.restoreState()
    label((x+W-4,y+H-9),str(len(chain)),edge,'bold',7,'r')
    icon=np.array([[x+W-25,y+H-8.8],[x+W-17.2,y+H-8.8],[x+W-21,y+H-2.7],[x+W-22,y+H-7.1]])
    fill(icon[[0,1,2]],'#ECCA9E',.8)
    fill(icon[[1,2,3]],'#D8AC78',.9)
    for i,j in combinations(range(4),2):st(icon[[i,j]],edge,.40)
    ea,eb=xyz[list(key)]; ce=.18*ea+.82*eb
    ey=unit(eb-ea)
    frontids=sorted({i for t in focus for i in t if i not in key})
    perp=xyz[frontids]-ce
    vec=perp.mean(0); ez=unit(vec-(vec@ey)*ey)
    ex=np.cross(ey,ez)
    E=np.stack([ex,ey,ez],axis=1)
    loc=(xyz-ce)@E
    slopes=loc[frontids,0]/loc[frontids,2]
    sr=np.ptp(slopes)
    assert sr>0 and np.all(loc[frontids,2]>0)
    depth=float(np.min(loc[frontids,2])*.045)
    shift=np.array([0.,0.,.86*depth])
    wid=(depth+shift[2])*max(1.07*np.max(abs(slopes)),.53*sr)
    boxcenter=ce+shift@E.T
    loc-=shift
    assert abs(shift[2])<depth and .86>.5
    h=np.array([wid,wid*.72,depth])
    edgebox=np.array(list(__import__('itertools').product((-1.,1.),repeat=3)))*h
    turn=.64*sr
    phix=turn*.59; phiy=-turn*.77
    cx,sx=np.cos(phix),np.sin(phix);cy,sy=np.cos(phiy),np.sin(phiy)
    K=np.array([[cy,0,sy],[sx*sy,cx,-sx*cy],[-cx*sy,sx,cx*cy]])
    edgeR=edgebox@K.T
    scl=min((W-13)/np.ptp(edgeR[:,0]),48/np.ptp(edgeR[:,1]))
    ec=np.array([xx,31.5])
    ecv=lambda v:ec+(v@K.T)[...,:2]*scl
    outline=proj(boxcenter+edgebox@E.T)
    opc=proj(boxcenter)
    along=unit((ez@cam)[:2]); across=np.array([-along[1],along[0]])
    scale=12.2/np.ptp(outline[:,:2]@along)
    outline[:,:2]=opc[:2]+(outline[:,:2]-opc[:2])*scale
    ll,rrr=min(outline[:,:2]@along),max(outline[:,:2]@along)
    halfw=max(2.7,.5*np.ptp(outline[:,:2]@across))
    strip=np.array([l*along+(opc[:2]@across+d*halfw)*across for l,d in ((ll,-1),(rrr,-1),(rrr,1),(ll,1))])
    edgebox_col='#38646A'; back_col='#91ADB0'
    start=on_rim(hull(strip),opc[:2],ec)
    end=on_rim(hull(np.c_[ecv(edgebox),edgebox[:,2]]),ec,opc[:2])
    st([start,end],edgebox_col,.54,[2.05,1.48])
    fill(strip,'#A0CCD1',.21)
    st(np.r_[strip,strip[:1]],'#FFFFFF',1.6)
    st(np.r_[strip,strip[:1]],edgebox_col,.75)
    for i,j in box_edges:
        if np.linalg.norm(outline[i,:2]-outline[j,:2])>1e-3:
            st(outline[[i,j]],edgebox_col,.38)
    nearfaces=[]; volumes=[]
    for rank,tet in enumerate(focus):
        fs,vol,n,k=mesh_for(loc[list(tet)]/depth,h/depth,1e-11)
        volumes.append(vol)
        assert np.max(n@(-shift/depth)-k)<2e-8
        for pp,normal,idx in fs:
            nn=K@normal
            front=nn[2]>0.
            strength=max(0.,nn@light)
            base=tones[rank%len(tones)]*(.73+.20*strength)+.095
            col='#'+''.join(f'{int(255*v):02X}' for v in np.clip(base,0,1))
            alpha=((.24 if front else .12) if idx<4 else (.032 if front else .014))
            if rank in highlight:alpha=(.60 if front else .26) if idx<4 else (.23 if front else .08)
            nearfaces.append(((pp@K.T)[:,2].mean(),pp*depth,col,alpha,rank in highlight,idx,front))
    assert sum(volumes)<=np.prod(2*h/depth)+2e-8
    for _,pp,col,alpha,hi,idx,front in sorted(nearfaces,key=lambda q:q[0]):
        px=ecv(pp);fill(px,col,alpha)
        if idx<4 and (front or hi):
            st(np.r_[px,px[:1]],'#956B45' if hi else '#B09173',.38 if hi else .25)
    hidden_idx=int(np.argmin(edgeR[:,2]))
    for i,j in box_edges:
        hidden=hidden_idx in (i,j)
        st(ecv(edgebox[[i,j]]),back_col if hidden else edgebox_col,.38 if hidden else .62,[1.4,1.22] if hidden else None)
    er=np.array([[0.,-h[1],0.],[0.,h[1],0.]])-shift
    assert np.all(np.abs(er[:,[0,2]]) < h[[0,2]]) and np.allclose(np.diff(er,axis=0)[0],[0,2*h[1],0])
    ew=ecv(er)
    st(ew,'#FFFFFF',2)
    st(ew,edge,1.26)
    focus_tip=ew[0]*.49+ew[1]*.51
    label_pt=focus_tip+np.array([14.,-7.2])
    leader=label_pt-np.array([3.8,-1.3])
    ua=unit(leader-focus_tip); va=np.array([-ua[1],ua[0]])
    st([leader,focus_tip],edge,.48)
    fill([focus_tip,focus_tip+2.6*ua+1.0*va,focus_tip+2.6*ua-1.0*va],edge)
    label(label_pt-[1.7,2.35],'e',edge,'math',8)
    print(ind,'box occupancy',sum(volumes)/np.prod(2*h/depth),'edge crop',len(volumes),'fan spread',sr,'min volume',min(volumes),'bounds',h.tolist(),flush=True)
    if ind==0:
        label((x0+83,101),'\u0393',blue,'greek',9.5)
        label((x0+89.4,98.9),'\u221e',blue,'greek',7)
    else:
        label((x0+74,94),'\u03b2',blue,'greek',9.5)
        label((x0+15,59),'\u03f1',petrol,'greek',9.5)
    label((x0+5,125),f'({chr(97+ind)})',ink,'bold',10)
    assert all(abs((walk(t)-center)@M[:,0])<bx[0] for rr,_ in chain for t in rr)
    print(ind,len(records),len(chain),'run',run,'detail box',bx*2,'observed zoom',mult/f,flush=True)
octant_tet=np.r_[np.zeros((1,3)),np.eye(3)]
assert abs(mesh_for(octant_tet,np.ones(3)*2)[1]-1/6)<1e-12
assert abs(mesh_for(octant_tet,np.ones(3)*.25)[1]-1/64)<1e-12
def load(p):
    s=np.load(w/p)
    by={}
    for i,j,k,l in s['cells'].tolist():
        by.setdefault((i,j),[]).append((k,l))
    return s,by
s,M=load('smooth_curve.npz')
d,M2=load('analytic_link.npz')
u=np.linspace(0,2*np.pi,1601)
rot=[90,12,-40,150,-61,38] if len(sys.argv)<8 else list(map(float,sys.argv[2:8]))
draw_over(0,0,s['xyz'],s['P'],s['Q'],M,[(s['curve'],blue)],np.zeros(len(s['xyz'])),camera(*rot[:3]),s['phase'])
draw_over(217,1,d['xyz'],d['P'],d['Q'],M2,[(orbit(u),blue),(orbit(u,True),petrol)],d['component'],camera(*rot[3:]),d['t'])
cv.showPage();cv.save()

