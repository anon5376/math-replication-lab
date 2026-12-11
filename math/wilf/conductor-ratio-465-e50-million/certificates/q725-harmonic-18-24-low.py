# Scalar records from linear-search proposal, rounded to 1e-5.
CO={
1:[[(-100000, -11793), (38456, -5805), (-11526, 19486), (3190, -9013)], [(-97605, 38714), (50156, -46918), (-13451, 29075), (161, -8253)], [(10815, 14879), (-15797, 11774), (-16130, 2066), (5077, 835)], [(100000, -6173), (-25871, -1143), (-30373, -4970), (-271, -7816)]],
3:[ [(-100000,-5688),(6002,-12229),(26854,24693),(-12030,-11784)],
    [(-100000,16912),(66377,-24443),(-34998,19912),(10509,-7797)],
    [(10663,6926),(5627,-4089),(10111,-7394),(6011,2858)],
    [(100000,7288),(-6580,7917),(-80097,-5646),(15630,13031)] ] }
from fractions import Fraction as F
from math import isqrt,comb
import sys
qd=F(sys.argv[1]); pl,pu=F(333,106),F(355,113)
eta=F('.000170')
def dat(rrlo,rrhi,j):
 B=1-qd*rrlo; A=(qd-1)*rrhi+rrhi*(F(".000228") if j%2 else eta/(1-eta)+F(1,10**10))
 Xlo=Xhi=F(0)
 if j%2:
  Xlo=2*rrlo/(j*pu); Xhi=2*rrhi/(j*pl)
  if j==3:Xlo,Xhi=-Xhi,-Xlo
 return (B,A+(Xhi-Xlo)/2,(Xhi+Xlo)/2)
def at(u,v):return u[0]+v[0],u[1]+v[1]
def tm(u,v):return u[0]*v[0]-u[1]*v[1],u[0]*v[1]+u[1]*v[0]
def sc(u,v):return u[0]*v,u[1]*v
def xm(u,v):return u[0]-v[0],u[1]-v[1]
def sq(z):return z[0]*z[0]+z[1]*z[1]
S=10**8
def abs_upper(u):
 p=sq(u);f=isqrt(p.numerator*S*S//p.denominator);return F(f+(f*f*p.denominator<p.numerator*S*S),S)
def npow(z,n):
 v=(1,0)
 for _ in range(n):v=tm(v,z)
 return v
def norm1(u):return abs(u[0])+abs(u[1])
def mins(pcoef,N=512):
 K=sum(j*j*norm1(v) for j,v in enumerate(pcoef,1)); vmin=None
 for k in range(N):
  x=F(k,N);z=((1-x*x)/(1+x*x),2*x/(1+x*x))
  for _ in range(4):
   v=sum(tm(zj,npow(z,j))[0] for j,zj in enumerate(pcoef,1))
   vmin=v if vmin is None else min(vmin,v)
   z=(-z[1],z[0])
 return vmin-K/(2*N*N)
def maxsemicirc(pcoef,N=512):
    K=sum(j*j*norm1(v) for j,v in enumerate(pcoef,1))
    out=None
    for k in range(N+1):
        t=F(k,N)
        x,y=(1-t*t)/(1+t*t),2*t/(1+t*t)
        for z in [(x,y),(x,-y)]:
            w=sum(tm(zj,npow(z,j))[0] for j,zj in enumerate(pcoef,1))
            out=w if out is None else max(out,w)
    return out+K/(2*N*N)
def dual_proposal(z,k,rB,rA,v):
 # This proposer may return any finite value: correctness uses only the final exact bound.
 s=complex(*z); k=complex(*k); v=complex(*v); b,a=float(rB),float(rA)
 if abs(s)<1e-12 or abs(k)<1e-12:return (F(0),F(0))
 c=v/s; d=a/abs(s); C=abs(c); w=k.conjugate()/abs(k)
 J=0j
 if abs(b*w-c)<=d:pass
 elif abs(c+d*w)<=b:J=-k/s
 elif C>=b+d:
  if C:J=64*c.conjugate()/C/s
 elif C>0 and C>=abs(b-d):
  x=(C*C+b*b-d*d)/(2*C)
  y=(max(0,b*b-x*x))**.5
  if (k*(c/C)).imag>0:y=-y
  p=(c/C)*(x+1j*y);a1=p.conjugate()/b; a2=(p-c).conjugate()/d
  den=(a2*a1.conjugate()).imag
  if abs(den)>1e-10:
   mu=max(0,(k*a1.conjugate()).imag/den);J=-min(mu,64)*a2/s
 def num(j):return b*abs(k+j*s)+a*abs(j)-(j*v).real
 J=min((J,0j,-k/s),key=num)
 return tuple(F(round(x*10**5),10**5) for x in (J.real,J.imag))
def phase_box(j,phase):
 if j==2:
  return (F(".539"),F(".099") if SIG2>0 else F("-.144"),F(".600"),F(".144") if SIG2>0 else F("-.099"))
 if j==1:return (F(".785"),F("-.075"),F(1),F(".075"))
 if j==3:return F(".260"),F(".260"),F(".765"),F(".765")
 return (F(-3,5),F(-3,5),F(3,5),F(3,5))
def sup_proof(B,A,T,u,f,g,h,j,phase,ceil_bound):
 todo=[(phase_box(j,phase),0)]; nbox=0; maxdepth=0
 while todo:
  box,depth=todo.pop();maxdepth=max(maxdepth,depth);nbox+=1
  xl,yl,xh,yh=box
  if j==2 and (xh*xh+max(yl*yl,yh*yh)<F(".555")**2 or min(abs(yl),abs(yh))>F(".248")*xh):continue
  dx=(xh-xl)/2;dy=(yh-yl)/2;z=((xh+xl)/2,(yh+yl)/2)
  d=abs_upper((dx,dy)); r=abs_upper(z); nz=min(1,r+d)
  if r>1+d+F(1,S):continue
  z2=tm(z,z);z3=tm(z,z2);z4=tm(z2,z2)
  v=(z4[0]-T,z4[1])
  p4=4*r**3*d+6*r*r*d*d+4*r*d**3+d**4
  if sq(v)>(A+B*nz+p4)**2:continue
  # Pick a complex multiplier then rigorously bound all co-ordinates in the box.
  k=xm(xm(g,f),tm(h,z)); M=dual_proposal(z,k,B,A,v)
  J=xm(h,M); Jz3=tm(J,z3); fz2=tm(f,z2)
  cz=at(at(tm(u,z),tm(f,z3)),tm(J,z4))
  cz=(cz[0]+M[0]*T,cz[1])
  d0=at(at(u,sc(fz2,3)),sc(Jz3,4))
  p3=3*r*d*d+d**3
  p4h=6*r*r*d*d+4*r*d**3+d**4
  gain=abs(d0[0])*dx+abs(d0[1])*dy+abs_upper(f)*p3+abs_upper(J)*p4h
  bterm=B*(abs_upper(at(k,tm(M,z)))+abs_upper(J)*d)
  U=cz[0]+gain+bterm+A*abs_upper(M)
  if U<ceil_bound:continue
  if depth>=48:raise ValueError('unresolved box',j,phase,ceil_bound,box,U)
  if dx>=dy:
   todo.extend([((xl,yl,z[0],yh),depth+1),((z[0],yl,xh,yh),depth+1)])
  else:todo.extend([((xl,yl,xh,z[1]),depth+1),((xl,z[1],xh,yh),depth+1)])
 return nbox,maxdepth
# This refinement uses the actual lower physical forbidden arc. It is
# conditional on Im(mu_3)>=0, so the support is never conjugated.
from functools import lru_cache
def atan_rat(x,N):
 return sum((-1)**k*x**(2*k+1)/F(2*k+1) for k in range(N))
assert -pu+2*atan_rat(F(".78"),22)>F("-1.823")
assert -pl/2+2*atan_rat(F(3,10),13)<F("-.969")
@lru_cache(None)
def mins_active(pcoef,N=512):
 K=sum(j*j*norm1(v) for j,v in enumerate(pcoef,1))
 rot=((1,0),(0,1),(-1,0),(0,-1))
 m=None
 for j,(a,b) in enumerate([(F(0),F(1)),(F(0),F(1)),(F(0),F(".78")),(F(".30"),F(1))]):
    for k in range(N+1):
      t=a+(b-a)*k/N; w=((1-t*t)/(1+t*t),2*t/(1+t*t))
      z=tm(rot[j],w)
      h=sum(tm(zj,npow(z,i))[0] for i,zj in enumerate(pcoef,1))
      m=h if m is None else min(m,h)
 return m-K/F(2*N*N)

def run(records):
 allbox=0; n=0; best=1
 for phase,rows in CO.items():
  Cz=[[(F(re,100000),F(im,100000)) for re,im in row] for row in rows]
  minall=[mins(v) for v in Cz]
  unclipped0=minall[0]
  if SIGN>0:
      act=mins_active(tuple(Cz[0]));dead=1-F('1.05035')/qd
      assert dead>=0
      minall[0]+=max(F(0),act-minall[0])*(1-dead)
  term=Cz[3][0][0]-Cz[3][2][0]/3
  m0=2*term/(pu if term>=0 else pl); hi0=maxsemicirc(Cz[3])
  assert hi0>=m0
  guard=sum(map(norm1,Cz[3]))/10**10
  force=(m0-eta*hi0-guard)/(1-eta)
  print("one common omitted grid score",phase,float(m0),float(hi0),float(m0-force),flush=True)
  for i,(lx,hx) in enumerate(records):
   l,r=F(lx,100000),F(hx,100000)
   U=[F(k,100000) for k in CAP[phase][i]]
   L=min(minall[0]+qd*x*minall[1]+(1-qd*x)*minall[2]+(qd-1)*x*minall[3]+x*force for x in (l,r))
   assert L>sum(U), (phase,l,r,L-sum(U))
   print("budget available",phase,l,r,float(L-sum(U)),flush=True)
   if "--verify" not in sys.argv:continue
   bump=(L-sum(U))/F(6)
   U=[x+bump for x in U]
   assert L>sum(U)>-10
   full=L-(minall[0]-unclipped0)
   assert full>sum(U),(phase,l,r,full-sum(U))
   print('same exact caps without physical inactive clipping',phase,l,r,float(full-sum(U)),flush=True)
   D=[(0,0)]*4 if "--transfer-only" in sys.argv else [sup_proof(*dat(l,r,j),*(row[j-1] for row in Cz),j,phase,W) for j,W in enumerate(U,1)]
   print(phase,l,r,'slack',float(L-sum(U)),'visited & depth',D,flush=True)
   n+=len(D);allbox+=sum(x for x,y in D);best=min(best,L-sum(U))
 assert n==20
 print('total checks',n,'boxes',allbox,'minimum strict margin',float(best),flush=True)



CAP={1:[[-91291,24831,-10632,5098],[-91295,24831,-10632,5098],[-91301,24830,-10633,5097],[-91308,24829,-10633,5097],[-91304,24849,-10626,5099],[-91356,24854,-10626,5096],[-91432,24878,-10621,5091],[-91481,24904,-10615,5145],[-91591,24894,-10625,5145]],3:[[-92652,12035,-18673,10706],[-92656,12030,-18676,10702],[-92663,12023,-18680,10697],[-92670,12014,-18684,10692],[-92667,12020,-18686,10690],[-92724,11960,-18722,10645],[-92810,11879,-18780,10573],[-93015,11696,-18840,10412],[-93210,11551,-18885,10252]]}
RANGES=[[83527,83600],[83600,83630],[83630,83665],[83665,83700],[83700,84000],[84000,84500],[84500,85500],[85500,86500],[86500,87500]]
assert RANGES[0][0]==83527 and RANGES[-1][1]==87500
assert all(a[1]==b[0] for a,b in zip(RANGES,RANGES[1:]))
assert F(".182")<qd<F("1.053")
# Additional outward room, independently charged against each actual coarse row.
CAP[1]=[[x+(1 if i==0 else 3) for x in row] for i,row in enumerate(CAP[1])]
CAP[3]=[[x+10 for x in row] for row in CAP[3]]
CAP[1][0][1]-=20;CAP[1][0][3]-=3
CAP[1][1][1]-=8;CAP[1][1][3]-=2
assert qd==F('1.0512') and '--verify' in sys.argv
SIGN=int(sys.argv[2])
assert SIGN in (-1,1)
SIG2=int(sys.argv[4]);assert SIG2==SIGN==1
CO.pop(3);CAP.pop(3)
assert F(".24")/(1-F(".24")**2/2)<F(".248")
# Literal Q725 cap on actual even modulus and argument [0.10,0.18].
assert F(".555")*(1-F(".24")**2/2)>F(".539")
assert F(".555")*(F(".18")-F(".18")**3/6)>F(".099")
assert F(".600")*F(".24")<=F(".144")
B,A,_=dat(F(".834"),F(".837"),2)
assert F(".6")**4>B*F(".6")+A and 4*F(".6")**3>B
assert F(".788032")*(1-F(".074416")**2/2)>F(".785")
# Rounded directions only: the full rational verifier still checks every cap.
CAP={1:[[-91278,24658,-10642,5091],[-91277,24660,-10642,5092],[-91287,24660,-10642,5090],[-91296,24664,-10642,5090],[-91315,24665,-10644,5088]]}
run([[83400,83425],[83425,83450],[83450,83500],[83500,83600],[83600,83700]])
