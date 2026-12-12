"""Exact offset-graph geometry, interval contractions, and dual arithmetic.

The trusted mathematical inequalities are derived in proof/03-quartic.md and
proof/04-parent-graph.md. This module has no optimizer or witness constructor.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import factorial,prod
from math import comb

eta=F(1,10**24);ell=F(1,10**10);eps=F(1,10**6);small=F(1,10**18)
def types(n):return [(x,y,n-x-y) for x in range(n+1) for y in range(n-x+1)]
def mult(w):return factorial(sum(w))//prod(factorial(x) for x in w)
A3=types(3); A4=[w for w in types(4) if w[2] and w[1]+w[2]>=2]
IX={w:k for k,w in enumerate(A3)};nw=len(A4)
@lru_cache(maxsize=24000)
def cap_tuple(pl,ph,ul,uh,w):
 l,m,h=w;n=l+m+h;points=[]
 def add(p,U):
  if pl<=p<=ph and ul<=U<=uh and p<=U: points.append((p,U))
 def clamp(x,a,b):return min(b,max(x,a))
 for p in (pl,ph):
  if max(p,ul)<=uh:
   x=F(m+l*p,m+l) if m+l else p
   add(p,clamp(x,max(ul,p),uh))
 for U in (ul,uh):
  if pl<=min(ph,U):
   x=F(h*U,h+m) if h+m else U
   add(clamp(x,pl,min(ph,U)),U)
 if max(pl,ul)<=min(ph,uh):
  p=clamp(F(h,h+l) if h+l else pl,max(pl,ul),min(ph,uh));add(p,p)
 add(F(h,n),F(h+m,n))
 assert points
 return mult(w)*max(p**h*(U-p)**m*(1-U)**l for p,U in points)
KLOW=F('4.13696')
KGATE=F('4.1405')
KHI=F('4.24')
LAM=F(1945,1944)
PHT=F('4.18')
HERR=F(1,10**6)
def floor_P(k,gated):
 return PHT if gated else LAM*k
def mixed_poly(p,U):
 return (1-U,U-p,p)
def clipped_box(B):
 D,k,a,(pl,ph),(ul,uh)=B
 if ph<pl or uh<ul or pl>uh:return None
 ph=min(ph,uh); ul=max(ul,pl)
 return D,k,a,(pl,ph),(ul,uh)
def linked_filter(B,gated):
 # The exact structural inequalities; adding genuine entropy/phase height only lowers their RHS.
 B=clipped_box(B)
 if B is None:return None
 (dl,dh),(kl,kh),(al,ah),(pl,ph),(ul,uh)=B
 S=1-(floor_P(kl,gated)-4)/dh; R=(kh/4)**4
 if S<=0:return None
 pl=max(pl,(max(F(1,3),al)-HERR)/S)
 ul=max(ul,pl,(max(F(5,9),max(F(1,3),al)+(1-ah)/3)-HERR)/S)
 if pl>ph or ul>uh:return None
 if (1-2*eta)/R>1-(1-ph)**4-4*pl*(1-uh)**3:return None
 def mode(l,h,j):
  x=min(h,max(l,F(j,4)))
  return comb(4,j)*x**j*(1-x)**(4-j)
 H=[mode(pl,ph,j) for j in (1,2,3)]
 H[0]=min(H[0]-4*pl*(1-uh)**3,4*ph*((1-pl)**3-(1-uh)**3))
 U=[mode(ul,uh,j)-comb(4,j)*max(0,ul-ph)**j*(1-uh)**(4-j) for j in (2,3)]
 joint=min(12*ph*(uh-pl)*(1-ul)**2,F(16,9)*pl*(1-pl)**3)
 C=(1-pl**4)*R+HERR
 if C<1:ah=min(ah,(1+C/dl)/4)
 ah=min(ah,1/dl)
 if ah<al:return None
 def cap(p,C=0):
  assert C>=0
  n=max((k/4)**4*C-(floor_P(k,gated)-4)*p for k in (kl,kh))
  return p+n/(dl if n>=0 else dh)+HERR
 hH=cap(ph); hU=cap(uh)
 high_caps=[cap(ph,sum((n-j)*H[j] for j in range(n))) for n in (1,2,3)]
 upp_caps=[cap(uh,sum((n-1-j)*U[j] for j in range(n-1))) for n in (1,2,3)]
 jt=cap(ph+uh,joint)
 intervals=[]
 for a0,b0,w0,w1,I0,I1 in [
      (F(1,4),F(1,3),F(1,3),0,F(4,3),-2),
      (F(1,3),F(1,2),F(0),1,F(2,3),0),
      (F(1,2),F(1),F(0),1,F(1,3),F(2,3))]:
  l=max(a0,al);h=min(b0,ah)
  C0=[(w0,w1,hH),(I0,I1,S+HERR)]
  C0 += [(w0,w1+n,high_caps[n-1]) for n in (1,2,3)]
  C0 += [(w0+F(n,3),w1-F(n,3),upp_caps[n-1]) for n in (1,2,3)]
  C0 += [(2*w0+F(2,3),2*w1-F(2,3),jt)]
  for f,m,o in C0:
   if m>0:h=min(h,(o-f)/m)
   elif m<0:l=max(l,(o-f)/m)
   elif f>o:l,h=F(2),F(0)
   if l>h:break
  if l<=h:intervals.append((l,h))
 if not intervals:return None
 return (dl,dh),(kl,kh),(min(l for l,h in intervals),max(h for l,h in intervals)),(pl,ph),(ul,uh)

class Geometry:
 def __init__(self,cols,bs,demands):
  names=sorted(set(x for C in cols for x in C)); inverse={x:i for i,x in enumerate(names)}
  self.names=names
  self.cols=cols
  self.index=[tuple(inverse[x] for x in C) for C in cols]
  self.demands=demands
  self.memo={}
 def minimums(self,y):
  if y in self.memo:return self.memo[y]
  prices=[sum(y[i]*a for i,a in z) for z in self.names]
  p=[min(prices[j] for j in row) for row in self.index]
  t=[(D,sum(d*s for d,s in zip(m,p) if s)) for D,m in self.demands]
  if len(self.memo)>=48:self.memo.clear()
  self.memo[y]=t
  return t

BINS=((F(-1),F(0)),(F(0),F(1,8)),(F(1,8),F(1))) # short, shallow tall, deep tall
NB=len(BINS)
INC=nw+30*NB
NGR=INC+10+5
assert NGR==114
def line_at(f,x):return f[0]+f[1]*x
@lru_cache(maxsize=1350)
def graph_windows(dl,al,ah):
 # All numbers refer to excess divided by D. Parent deficit b=Y-xi.
 e0=ell/dl; hor=1/dl
 L=[max(F(0),x) for x in (F(0),(1-ah)/3-e0,al-e0)]
 U=[((1-al)/3,0),(ah,0),(ah,1)]
 A=[[((L[c],0),(l,1),(U[c][0],U[c][1]),(h,1)) for l,h in ((min(F(-1),-1/dl),F(0)),BINS[1],BINS[2])] for c in range(3)]
 sector={F(0),hor}
 for c in range(3):
  for quadruple in A[c]:
   for i,p in enumerate(quadruple):
    for q in quadruple[:i]:
     if p[1]!=q[1]:
      r=(p[0]-q[0])/(q[1]-p[1])
      if 0<r<hor:sector.add(r)
 cuts=sorted(sector)
 Q1=[]
 for left,right in zip(cuts,cuts[1:]):
  mid=(left+right)/2
  vv=[[ (max((f,g),key=lambda z:line_at(z,mid)),min((h,k),key=lambda z:line_at(z,mid))) for f,g,h,k in U0] for U0 in A]
  aaa=[tuple(a for a in range(NB) if line_at(vv[c][a][0],mid)<=line_at(vv[c][a][1],mid)) for c in range(3)]
  for j,w in enumerate(A4):
   def allocations(c):
    for t in types(w[c]):
     if all(not s or a in aaa[c] for a,s in enumerate(t)):
      yield t
   for ways in product(*(allocations(c) for c in range(3))):
    col=[(j,1)];mil=F(0);mis=0;mx=F(0);mxs=0
    for c,ww in enumerate(ways):
     if not w[c]:continue
     u=list(w);u[c]-=1;z=IX[tuple(u)]
     for b,n in enumerate(ww):
      if not n:continue
      col.append((nw+3*(z*NB+b)+c,n))
      lo,hi=vv[c][b]
      mil+=n*lo[0];mis+=n*lo[1];mx+=n*hi[0];mxs+=n*hi[1]
    l,h=left,right
    for slope,cap in ((mis-1,1-mil),(1-mxs,mx-1)):
     if slope>0:h=min(h,cap/slope)
     elif slope<0:l=max(l,cap/slope)
     elif cap<0:l=h
    if l<h:Q1.append((l,h,tuple(sorted(col))));sector.update((l,h))
 # Treat each window as an open cell: its entire geometric motif set is known.
 sec=sorted(sector);cols=[];bins=[]
 for x,y in zip(sec,sec[1:]):
  if 2*(y-x)<=small:continue
  C=sorted({m for l,r,m in Q1 if l<=x and y<=r})
  assert C,(dl,al,ah,x,y)
  cols.append(C);bins.append((x,y))
 return cols,bins

@lru_cache(maxsize=600)
def graph_geom(dl,dh,al,ah):
 cols,bs=graph_windows(dl,al,ah)
 cut={dl,dh}
 for a,b in bs:
  for q in (1/b,small/(b-a),(1-small)/a if a else dh):
   if dl<q<dh:cut.add(q)
 return Geometry(cols,bs,[(D,[max(F(0),min(D*b,F(1))-D*a-small) for a,b in bs]) for D in sorted(cut)])

@lru_cache(maxsize=2500)
def graph_pools(pl,ph,ul,uh):
 V={(x,y) for x in (pl,ph) for y in (ul,uh) if x<=y}
 for z in (max(pl,ul),min(ph,uh)):
  if pl<=z<=ph and ul<=z<=uh:V.add((z,z))
 assert V
 P=[]
 for p,U in sorted(V):
  ps=(1-U,U-p,p)
  for i in range(10):
   for j in range(NB):
    z=[(nw+3*(i*NB+j)+c,-ps[c]) for c in range(3) if ps[c]]
    z.extend([(INC+i,1),(NGR-5,1),(NGR-4,-1),(NGR-1,1+int(j>0))])
    if j:z.extend([(NGR-3,1),(NGR-2,-1)])
    P.append(tuple(z))
 C=tuple((i,cap_tuple(pl,ph,ul,uh,w)) for i,w in enumerate(A4))
 C+=tuple((INC+i,4*cap_tuple(pl,ph,ul,uh,w)) for i,w in enumerate(A3))
 return tuple(P),C
def graph_box(b,gated):
 (dl,dh),(kl,kh),(al,ah),(pl,ph),(ul,uh)=b
 P,Z=graph_pools(pl,ph,ul,uh)
 return graph_geom(dl,dh,al,ah),P,Z,((kl/4)**4,(kh/4)**4),(floor_P(kl,gated),floor_P(kh,gated))

def graph_gap(dat,y):
 ge,P,Z,ks,ps=dat
 assert len(y)==NGR and all(isinstance(v,int) and v>=0 for v in y)
 repair=F(0)
 for z in P:
  val=sum((a*y[i] for i,a in z),F(0))
  # Parent cost-row coefficient is positive, and is the only altered row.
  if val<0:repair=max(repair,-val/next(a for i,a in z if i==NGR-1))
 h=y[-3]; ellh=y[-2]; v=y[-1]+repair
 coeff=h-ellh+v
 base=F('4.24')*y[-5]+4*(h+v)+F('.24')*ellh
 cap=sum(a*y[i] for i,a in Z if y[i])
 kprice=max(k*cap-p*(y[-4]+h) for k,p in zip(ks,ps))
 return min(t-D*coeff for D,t in ge.minimums(y))-base-kprice

def split4(B):
 j=max(range(1,5),key=lambda i:(B[i][1]-B[i][0])*[0,F(4,3),F(8,5),1,1][i])
 L,H=B[j]; m=(L+H)/2
 assert L<H,(B,j)
 return tuple(B[:j]+(pair,)+B[j+1:] for pair in ((L,m),(m,H)))

def compact(B):
 return tuple(tuple(str(x) for x in b) for b in B)

