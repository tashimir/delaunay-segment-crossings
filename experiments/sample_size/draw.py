# Fixed-segment Delaunay cell counts as sample size and dimension change.
from pathlib import Path
import csv
import math
import os
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
items = [r"""\documentclass[tikz,border=0pt]{standalone}
\pdftrailerid{}
\pdfinfoomitdate=1
\usepackage[T1]{fontenc}
\usepackage{lmodern,amsmath}
\definecolor{ink}{HTML}{23364A}
\definecolor{muted}{HTML}{485C70}
\definecolor{grid}{HTML}{C5D0D9}
\definecolor{paleBand}{HTML}{F1F5F8}
\definecolor{diag}{HTML}{DAEAF3}
\definecolor{blue}{HTML}{17659B}
\definecolor{orange}{HTML}{AD4E1A}
\definecolor{green}{HTML}{24694C}
\definecolor{violet}{HTML}{735188}
\begin{document}
\begin{tikzpicture}[x=1mm,y=-1mm,inner sep=0pt,outer sep=0pt]
\path[use as bounding box] (0,0) rectangle (156,104);"""]


def label(x,y,string,size=7.5,anchor='west',style='',color='ink'):
    items.append(r'\node[anchor=%s,text=%s,font=\sffamily\fontsize{%.2f}{%.2f}\selectfont%s] at (%.3f,%.3f) {%s};'
                 %(anchor,color,size,size+1,style,x,y,string))


def line(x1,y1,x2,y2,options):
    items.append(r'\draw[%s] (%.3f,%.3f)--(%.3f,%.3f);'%(options,x1,y1,x2,y2))


def box(x1,y1,x2,y2,fill):
    items.append(r'\fill[%s] (%.3f,%.3f) rectangle (%.3f,%.3f);'%(fill,x1,y1,x2,y2))


def dot(x,y,color,shape='circle',size=.72):
    mark = {'circle':r'circle[radius=%.3fmm]'%size,
            'diamond':'-- +(%.3f,%.3f) -- +(0,%.3f) -- +(%.3f,%.3f) -- cycle'
                      %(size,size,size*2,-size,size),
            'square':'rectangle +(%.3f,%.3f)'%(size*1.8,size*1.8)}[shape]
    if shape=='diamond': y -= size
    if shape=='square': x-=.9*size; y-=.9*size
    items.append(r'\fill[%s] (%.3f,%.3f) %s;'%(color,x,y,mark))


def records(name):
    with (ROOT/name).open(newline='',encoding='utf-8') as f:
        return list(csv.DictReader(f))


def table():
    low=records('low_dimension_slopes.csv')
    cell={(int(r['d']),int(r['delta']),r['family']):float(r['slope']) for r in low}
    x = lambda d: 26.3 + (d-2)*7.25
    y = lambda l: 14.6 +(l-2)*3.57
    label(.7,2.3,r'(a) Finite-range slopes of the mean cell count',9.1,style=r'\bfseries')
    label(.7,7.4,r'$2^{10}$ to $2^{20}$ sites',7.5)
    label(57,7.4,r'Ambient dimension $d$',7.5,'center')
    label(4.2,11.5,r'$\delta$',7.2,'center')
    label(14.2,11.5,r'$1/\delta$',7.2,'center')
    for d in range(2,11):
        label(x(d),11.5,f'{d}',7.2,'center',style=r'\bfseries')
    for l in range(2,11):
        if l%2==0:box(0,y(l)-1.73,19.0,y(l)+1.73,'paleBand')
        for d in range(l,11):
            vals=[v for (ambient,dim,fam),v in cell.items() if ambient==d and dim==l]
            assert len(vals)==1
            if d==l:box(x(d)-3.55,y(l)-1.73,x(d)+3.55,y(l)+1.73,'diag')
            elif l%2==0:box(x(d)-3.55,y(l)-1.73,x(d)+3.55,y(l)+1.73,'paleBand')
            label(x(d),y(l),f'{vals[0]:.2f}',7.5,'center')
        label(4.2,y(l),str(l),7.5,'center',style=r'\bfseries')
        label(14.2,y(l),f'{1/l:.3f}',7.5,'center',color='blue')
    line(20.0,9.9,20.0,44.9,'grid,line width=.3pt')
    link = sorted((int(r['k']), float(r['mean_cells'])) for r in records('mean_cells.csv')
                  if r['family']=='link' and int(r['d'])==3 and int(r['delta'])==1)
    assert [k for k,_ in link] == [10,12,14,15,16]
    rate = math.log2(link[-1][1]/link[0][1])/(link[-1][0]-link[0][0])
    box(0,45.7,87.4,63.0,'paleBand')
    label(1.2,48.0,r'Two disjoint real-analytic loops in 3D ($\delta=1$)',8.0,style=r'\bfseries')
    label(1.2,52.4,f'Observed slope {rate:.3f}',7.6)
    label(86.0,52.4,r'Lower-bound exponent $4/3\approx 1.333$',7.6,'east')
    line(1.2,54.5,86.0,54.5,'grid,line width=.35pt')
    label(1.2,57.1,r'Sites $n$',7.1)
    label(1.2,61.2,'Mean cells',7.4)
    for j,(k,v) in enumerate(link):
        col=23.0+14.4*j
        label(col,57.1,rf'$2^{{{k}}}$',7.1,'center')
        label(col,61.2,f'{v:,.0f}',7.5,'center')


def counts():
    data=records('mean_cells.csv')
    label(91,2.3,r'(b) Mean cell count in ambient dimension five',8.5,style=r'\bfseries')
    label(91,7.3,r'Quadratic manifolds ($\delta=2,3$) and a solid ball ($\delta=5$)',7.35)
    x = lambda k: 98.7+(k-10)*3.45
    y = lambda v: 49.5-(math.log2(v)-3)*5.64
    label(140.4,12.4,r'$\delta$',7.4,'center',style=r'\bfseries')
    label(149.5,12.4,'Slope',7.4,'center',style=r'\bfseries')
    line(136.7,14.4,154.8,14.4,'grid,line width=.35pt')
    for v in (8,32,128,512):
        line(x(10),y(v),x(20),y(v),'grid,line width=.35pt')
        label(97.4,y(v),str(v),7.1,'east',color='muted')
    for k in (10,12,14,16,18,20):
        label(x(k),53.0,r'$2^{%d}$'%k,7.3,'center')
    for l,family,color,marker,offset in ((2,'quadratic','blue','circle',-.8),
                                      (3,'quadratic','orange','diamond',-1.0),
                                      (5,'ball','violet','square',1.0)):
        pts=sorted((int(r['k']),float(r['mean_cells'])) for r in data if int(r['d'])==5 and int(r['delta'])==l and r['family']==family)
        assert len(pts)==6
        for i,(k,v) in enumerate(pts):
            if i:line(x(pts[i-1][0]),y(pts[i-1][1]),x(k),y(v),color+',line width=.9pt')
        for k,v in pts:dot(x(k),y(v),color,marker)
        rate=math.log2(pts[-1][1]/pts[0][1])/(pts[-1][0]-pts[0][0])
        yy=y(pts[-1][1])+offset
        line(x(20)+1.1,y(pts[-1][1]),137.5,yy,color+'!65,line width=.35pt')
        label(140.4,yy,str(l),7.6,'center',style=r'\bfseries',color=color)
        label(149.5,yy,f'{rate:.3f}',7.6,'center',color=color)
    label(116,59.2,r'Sample size $n$',7.6,'center')
    line(88.9,1,88.9,61.7,'grid,line width=.35pt')


def high():
    rows=[r for r in records('high_dimension_slopes.csv') if r['k_start']=='10']
    line(0,64.1,156,64.1,'grid,line width=.45pt')
    label(.7,68.1,r'(c) Slopes over the common range $2^{10}$ to $2^{16}$',9.1,style=r'\bfseries')
    label(155.1,68.1,r'Dashed line at $1/\delta$',7.4,'east',color='muted')
    label(3.3,74.6,r'$d$',7.8,'center')
    for i,d in enumerate((10,20,30,40)):
        yy=80.0+4.3*i
        label(3.3,yy,str(d),7.4,'center',style=r'\bfseries')
    for i,(l,color) in enumerate(zip((2,3,4,5),('blue','orange','green','violet'))):
        cx=25.1+37.4*i
        ref=1/l
        x=lambda val: cx+(val-ref)*258
        label(cx,74.2,r'$\delta=%d$'%l,8.5,'center',style=r'\bfseries',color=color)
        for j,d in enumerate((10,20,30,40)):
            r,=[r for r in rows if int(r['delta'])==l and int(r['d'])==d]
            yy=80.0+4.3*j
            line(cx-14.5,yy,cx+14.5,yy,'grid!65,line width=.28pt')
            lo,hi,b=map(float,(r['low95'],r['high95'],r['slope']))
            line(x(lo),yy,x(hi),yy,color+',line width=.90pt')
            line(x(lo),yy-.55,x(lo),yy+.55,color+',line width=.55pt')
            line(x(hi),yy-.55,x(hi),yy+.55,color+',line width=.55pt')
            dot(x(b),yy,color)
        line(cx,77.5,cx,95,'muted,line width=.45pt,dash pattern=on 1.3pt off 1.3pt')
        base=round(ref,2)
        for v in (base-.05,base,base+.05):
            line(x(v),95.5,x(v),96.45,'muted,line width=.35pt')
            label(x(v),98.4,f'{v:.2f}',7.0,'center',color='muted')
    label(79,102.3,r'Finite-range slope of the mean cell count (pointwise 95\% intervals)',7.6,'center')


def draw():
    table()
    counts()
    high()
    items.extend((r'\end{tikzpicture}', r'\end{document}'))
    env=dict(os.environ, SOURCE_DATE_EPOCH='1796169600', FORCE_SOURCE_DATE='1')
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        (tmp/'figure.tex').write_text('\n'.join(items),encoding='utf-8')
        subprocess.run(['pdflatex','-no-shell-escape','-halt-on-error','-interaction=batchmode','figure.tex'],
                       cwd=tmp,env=env,check=True)
        shutil.copyfile(tmp/'figure.pdf',ROOT/'dimension_dependence.pdf')


if __name__=='__main__':
    draw()

