from fractions import Fraction as F
from math import factorial,isqrt
U,L=F(355,113),F(333,106)
eta=F(".001545");J=eta/(1-eta); piU=F(355,113); mesh=F(1,10**10)
eps=J+mesh
def up_exp(x,N=12):
 assert 0<=x<1
 return sum(x**k/factorial(k) for k in range(N))+x**N/factorial(N)/(1-x/(N+1))
def cells(l,h,n):
 return [(l+(h-l)*k/n,l+(h-l)*(k+1)/n) for k in range(n)]
def root_bound(x,j,d=10**8):
 l,h=0,d
 assert 0<x<1
 while h-l>1:
  m=(h+l)//2
  if F(m,d)**j<=x:l=m
  else:h=m
 return F(l,d),F(h,d)

from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
PI_L,PI_U=F(333,106),F(355,113)
NX=96
def columns(h):
  x,y=h
  return (x,y,x*x-y*y,2*x*y)
u_set=set()
v_set=set()
for i in range(NX+1):
 q=F(i,NX)
 x,y=(1-q*q)/(1+q*q),2*q/(1+q*q)
 u_set.add(columns((x,y)));u_set.add(columns((x,-y)))
 for _ in range(4):
    v_set.add(columns((x,y)));x,y=-y,x
U_GRID=tuple(sorted(u_set));V_GRID=tuple(sorted(v_set))
Aineq=np.array([(-float(a),-float(b),-float(c),-float(d),-1.,0.) for a,b,c,d in U_GRID]
               +[(float(a),float(b),float(c),float(d),0.,-1.) for a,b,c,d in V_GRID])
Bineq=np.zeros(len(Aineq))
@lru_cache(None)
def suprema(h):
  K=abs(h[0])+abs(h[1])+4*(abs(h[2])+abs(h[3]))
  eps=K/(2*NX*NX)
  u=max(-sum(x*t for x,t in zip(h,p)) for p in U_GRID)+eps
  v=max(sum(x*t for x,t in zip(h,p)) for p in V_GRID)+eps
  return u,v
def tm(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def pow4(z):q=tm(z,z);return tm(q,q)
@lru_cache(None)
def cis(t):
 assert abs(t)<1
 c=sum((-1)**k*t**(2*k)/factorial(2*k) for k in range(12))
 s=sum((-1)**k*t**(2*k+1)/factorial(2*k+1) for k in range(12))
 assert F(1,factorial(24))<F(1,10**23)
 return (c,s)
FINEPI=F(3141592653589793238,10**18)
def arct(x):
    return sum((-1)**i*F(1,x**(2*i+1)*(2*i+1)) for i in range(28))
assert abs(FINEPI-16*arct(5)+4*arct(239))+F(16,5**57*57)+F(4,239**57*57)<F(1,10**18)
NCLIP=128
CL=[]
for j0 in range(NCLIP+1):
    x=FINEPI*(F(j0,NCLIP)-F(1,2))
    C=sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(18))
    S=sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(18))
    assert F(2)**36/factorial(36)<F(1,10**22)
    CL.append((C,S,C*C-S*S,2*C*S))
CL_approx=np.array([[float(x) for x in row] for row in CL])
@lru_cache(None)
def clipped(h,zeta):
    vals=[max(-zeta,sum(a*b for a,b in zip(row,h))) for row in CL]
    norm=abs(h[0])+abs(h[1])+4*(abs(h[2])+abs(h[3]))
    return (sum(vals[1:-1])+(vals[0]+vals[-1])/2)/NCLIP+norm*PI_U**2/(8*NCLIP**2)+F(1,10**15)
def dprod(h,x):return h[0]*x[0]+h[1]*x[1]
def rot90(x):return (-x[1],x[0])
def times(x,k):return (x[0]*k,x[1]*k)
# An independent clipped optimizer only proposes a more suitable probe and threshold.
NP=len(CL_approx); NX0=6+NP
MCLIP=np.zeros((2*NP+len(V_GRID),NX0))
for i,row in enumerate(CL_approx):
    MCLIP[2*i,:4]=row;MCLIP[2*i,6+i]=-1
    MCLIP[2*i+1,4]=-1;MCLIP[2*i+1,6+i]=-1
for i,row in enumerate(V_GRID):
    MCLIP[2*NP+i,:4]=list(map(float,row));MCLIP[2*NP+i,5]=-1
ZEROS=np.zeros(len(MCLIP))
def propose_clipped(target,b,c,e):
    f=[-float(a) for a in target]+[float(b),float(c)]+[float(e)/NCLIP]*NP
    f[6]/=2;f[-1]/=2
    a=linprog(f,A_ub=MCLIP,b_ub=ZEROS,bounds=[(-1.,1.)]*4+[(0.,4.),(None,None)]+[(None,None)]*NP,method="highs")
    if not a.success:return (F(0),)*4,F(0)
    return tuple(F(round(float(y)*10**5),10**5) for y in a.x[:4]),F(round(float(a.x[4])*10**5),10**5)
def signed_projection(e,b,c,box):
 (al,ah),(xl,xh),(yl,yh),(pl,ph)=box
 A,X,Y,P=(al+ah)/2,(xl+xh)/2,(yl+yh)/2,(pl+ph)/2
 p1,p2=cis(4*P),cis(8*P)
 Z=(X,Y)
 Z2=tm(Z,Z);Z3=tm(Z2,Z);Z4=tm(Z2,Z2)
 z1=times(p1,A*A);z2=tm(Z4,p2)
 s1=(z1[0]-2*e/PI_U,z1[1])
 target=s1+z2
 pp=linprog([-float(x) for x in target]+[float(b),float(c)],A_ub=Aineq,b_ub=Bineq,bounds=[(-1,1)]*4+[(None,None)]*2,method="highs")
 hv=tuple(F(round(float(t)*10**5),10**5) for t in (pp.x[:4] if pp.success else [0]*4))
 h1,h2=hv[:2],hv[2:]
 lh1,lh2=sum(map(abs,h1)),sum(map(abs,h2))
 dx,dy,dp,da=(xh-xl)/2,(yh-yl)/2,(ph-pl)/2,(ah-al)/2
 q=dx+dy
 Znorm=root_bound(X*X+Y*Y,2,10**6)[1]
 rest1=da*da+4*dp*(2*A*da+da*da)+8*A*A*dp*dp
 higher=6*Znorm**2*q*q+4*Znorm*q**3+q**4
 rest2=higher+8*dp*(4*Znorm**3*q+higher)+32*Znorm**4*dp*dp
 Dx=tm(times(Z3,4),p2)
 grad=abs(dprod(h1,times(p1,2*A)))*da+abs(dprod(h2,Dx))*dx+abs(dprod(h2,rot90(Dx)))*dy+abs(dprod(h1,times(rot90(z1),4))+dprod(h2,times(rot90(z2),8)))*dp
 err=grad+lh1*rest1+lh2*rest2+F(1,10**17)
 support=suprema(hv)
 budget=b*support[0]+c*support[1]+lh1*(e*F("1.215")*eps+2*e*(1/PI_L-1/PI_U))+lh2*e*eps
 if sum(x*y for x,y in zip(hv,target))>budget+err:return True
 # U_L <= L W, not just its mass and arc: clip h against the same
 # actual semicircle law whose deleted part supplies the forcing error.
 score_data=CL_approx@np.array(list(map(float,hv)))
 zeta=F(round(10**5*max(0.,-float(np.quantile(score_data,float(b/e))))),10**5)
 avg=clipped(hv,zeta)
 floor=max(-support[0],-zeta)
 forcing=avg+J*(avg-floor)+F(1,10**8)
 upper=e*forcing+zeta*b+c*support[1]
 if dprod(h1,z1)+dprod(h2,z2)>upper+err:return True
 hv,zeta=propose_clipped(z1+z2,b,c,e)
 h1,h2=hv[:2],hv[2:]
 lh1,lh2=sum(map(abs,h1)),sum(map(abs,h2))
 grad=abs(dprod(h1,times(p1,2*A)))*da+abs(dprod(h2,Dx))*dx+abs(dprod(h2,rot90(Dx)))*dy+abs(dprod(h1,times(rot90(z1),4))+dprod(h2,times(rot90(z2),8)))*dp
 err=grad+lh1*rest1+lh2*rest2+F(1,10**17)
 support=suprema(hv)
 avg=clipped(hv,zeta)
 low=max(-support[0],-zeta)
 forcing=avg+J*(avg-low)+F(1,10**8)
 return dprod(h1,z1)+dprod(h2,z2)>e*forcing+zeta*b+c*support[1]+err
# Same genuine product law. Nearly singular two-point moments would force
# most independent sum repetitions into five short arcs of the accepted grid.
def certify_schur_margin(E,B):
    assert E<up_exp(F(".018")) and B<F(".6")
    assert F(".894")**2<F(4,5)
    c0=F(".067"); h0=F(".06708"); delta0=F(".000160")
    assert 2*(h0/2-(h0/2)**3/6)>c0
    low=1-2*delta0/(c0*c0*(F(".894")-c0)**2)
    ell=16*h0/PI_L+F(1,10**10)
    assert low>0
    c=1-E**(-3)
    assert F(5,8)*low**4>E*ell/(1-eta)+c
    return delta0

# Adaptive separation of the same two root arcs.
RAD=F(".067"); ANG=F(".06708"); OMAX=F(".1048"); EPS_ARC=F(1,10**10)
E18=up_exp(F(".018"))
assert F(5,8)*(1-OMAX)**4>E18*(16*ANG/PI_L+EPS_ARC)/(1-eta)+(1-E18**(-3))
def sqlo(x,n=10**8):
    assert x>=0
    return F(isqrt(x.numerator*n*n//x.denominator),n)
def adaptive_delta(ah,xl,yl):
    m=ah-xl
    assert m>0 and yl>=0
    b=sqlo(m*m+yl*yl)
    rat=min(F(1),m/b)
    dlo=2*sqlo(1-ah*(1+rat)/2)
    assert dlo>RAD
    return OMAX*RAD**2*(dlo-RAD)**2/2

def refine(al,ah,xl,xh,E,b,c,w1,C,B):
  delta0=certify_schur_margin(E,B)
  pl,ph=1-ah,1-al
  ul,uh=xl-ah,xh-al
  vh=min(B*B-xl*xl,(ph-delta0)**2-uh*uh)
  if vh<0:return True,0
  PH=F(".056")
  nom=2*E/PI_U; me=b+c+E*F("1.215")*eps
  assert 0<me<nom and 4*PH-(4*PH)**3/6>me/nom
  jobs=[(((al,ah),(xl,xh),(F(0),root_bound(vh,2,10**7)[1]),(-PH,PH)),0)] if vh>0 else [(((al,ah),(xl,xh),(F(0),F(0)),(-PH,PH)),0)]
  n=0
  while jobs:
   box,dep=jobs.pop();n+=1
   (al,ah),(xl,xh),(yl,yh),(lph,hph)=box
   if xl*xl+yl*yl>B*B:continue
   pl,ph=1-ah,1-al; ul,uh=xl-ah,xh-al
   local=max(delta0,adaptive_delta(ah,xl,yl))
   if uh*uh+yl*yl>(ph-local)**2:continue
   assert uh<0
   v0,v1=yl*yl,yh*yh
   up=ah*ph+2*uh*pl-uh*uh+v1
   dn=al*pl+2*ul*ph-ul*ul+v0
   rp=C*pl-ph*ph+uh*uh+v0
   if rp>0 and rp*rp>ah*(max(up*up,dn*dn)+4*v1*(1-xl)**2):continue
   if signed_projection(E,b,c,box):continue
   if dep>=30:return False,([tuple(map(float,z)) for z in box],n)
   w=[(y-x)*k for (x,y),k in zip(box,(2,2,3,4))]
   ix=max(range(4),key=lambda i:w[i]);l,h=box[ix];m=(l+h)/2
   if l==h:return False,(box,n)
   j=list(box);j[ix]=(l,m);jobs.append((tuple(j),dep+1))
   j=list(box);j[ix]=(m,h);jobs.append((tuple(j),dep+1))
  return True,n
def trial(d):
 j=4;D=F(d);nm=220
 E=up_exp(D)
 c=1-E**(-(j-1)); b=E-E**(-(j-1)); w1=2/U-J*(1-2/U)-mesh; w3=2/(3*U)-J*(1-2/(3*U))-mesh
 assert w1<(j-1)*E**(-j) and w3<(j-1)*E**(-j)
 first=E*w1-b-c; even=b+c+E*eps
 AL=root_bound(first*first,j)[0]; B=root_bound(even,j)[1]
 assert 0<AL**j<first*first and B**j>even and B<AL
 AH=(1+B)/2
 def third(Ah):
  m=Ah**2 if j==4 else Ah*root_bound(Ah,2)[1]
  k=E*w1-c-m
  B3=4*k**3/b**2-3*k if k>=b/2 else -b
  v=E*w3-c+B3
  assert v>0
  return root_bound(v,j)[0]
 ul0=min(F(0),(1-AL)*(4*AL-3))
 tested=0; best=None;rescued=nodes=0
 for al,ah in cells(AL,AH,nm):
  C=third(ah)
  assert C>1-al
  assert 2*C*(1-al) < al*(2*ul0+4*(1-B)**2)
  pl,ph=1-ah,1-al
  for xl,xh in cells(2*AL-1,B,260):
   if xh<2*al-1:continue
   ul,uh=xl-ah,xh-al
   assert uh<0
   vl=max(F(0),min(B*B-xh*xh,pl*pl-ul*ul))
   vh=min(B*B-xl*xl,ph*ph-uh*uh)
   if vh<0:continue
   up=ah*ph+2*uh*pl-uh*uh+vh
   dn=al*pl+2*ul*ph-ul*ul+vl
   rp=C*pl-ph*ph+uh*uh+vl
   assert dn<=up and rp>0
   gap=rp*rp-ah*(max(up*up,dn*dn)+4*vh*(1-xl)**2)
   if gap<=0:
    yes,n=refine(al,ah,xl,xh,E,b,c,w1,C,B)
    assert yes,((float(al),float(ah),float(xl),float(xh)),float(gap),n)
    rescued+=1;nodes+=n;gap=F(0)
    if rescued%100==0:print("exact clipped signed progress",d,rescued,nodes,flush=True)
   tested+=1;best=gap if best is None else min(best,gap)
 assert tested>25000
 print('common signed U,V exact support, conditional entropy',j,D,tested,'rescued',rescued,'signed nodes',nodes,'G',1+D/j,flush=True)



trial(".0165")
