# Scalar records from linear-search proposal, rounded to 1e-5.
CO={
1:[ [(-100000,-13456),(36946,-5704),(-11232,21145),(3376,-9909)],
    [(-91552,35341),(47609,-42917),(-13251,26709),(417,-7628)],
    [(11089,14891),(-15466,12459),(-16641,2893),(5641,1102)],
    [(100000,-4993),(-31736,6012),(-31247,-5095),(-2484,-11369)] ],
3:[ [(-100000,-5688),(6002,-12229),(26854,24693),(-12030,-11784)],
    [(-100000,16912),(66377,-24443),(-34998,19912),(10509,-7797)],
    [(10663,6926),(5627,-4089),(10111,-7394),(6011,2858)],
    [(100000,7288),(-6580,7917),(-80097,-5646),(15630,13031)] ] }

from fractions import Fraction as F
from math import isqrt,comb
eta=F(1,10**24); ze=3*eta; qd=F(417,400)
pl,pu=F(333,106),F(355,113)
lo,hi=F('.850'),F('.875'); even=F(3,5)
assert qd*hi<1 and lo*2/(3*pu)>1-lo+ze
assert qd-1-qd*even<0 and even**4>(qd-1)*lo+(1-qd*lo)*even+ze
assert 4*even**3>1-qd*lo
def dat(rrlo,rrhi,j):
 B=1-qd*rrlo; A=(qd-1)*rrhi
 Xlo=Xhi=F(0)
 if j%2:
  Xlo=2*rrlo/(j*pu); Xhi=2*rrhi/(j*pl)
  if j==3:Xlo,Xhi=-Xhi,-Xlo
 return (B,A+(Xhi-Xlo)/2+ze,(Xhi+Xlo)/2)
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
def mins(pcoef,N=96):
 K=sum(j*j*norm1(v) for j,v in enumerate(pcoef,1)); vmin=None
 for k in range(N):
  x=F(k,N);z=((1-x*x)/(1+x*x),2*x/(1+x*x))
  for _ in range(4):
   v=sum(tm(zj,npow(z,j))[0] for j,zj in enumerate(pcoef,1))
   vmin=v if vmin is None else min(vmin,v)
   z=(-z[1],z[0])
 return vmin-K/(2*N*N)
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
 if j==1:return (F(0),F(-1,2),F(1),F(1,2))
 if j==3:return (F(0),F(0),F(1),F(1)) if phase==1 else (F(-1),F(0),F(0),F(1))
 return (F(-3,5),F(-3,5),F(3,5),F(3,5))
def sup_proof(B,A,T,u,f,g,h,j,phase,ceil_bound):
 todo=[(phase_box(j,phase),0)]; nbox=0; maxdepth=0
 while todo:
  box,depth=todo.pop();maxdepth=max(maxdepth,depth);nbox+=1
  xl,yl,xh,yh=box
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
def run(records):
 allbox=0; n=0; best=1
 for phase,rows in CO.items():
  Cz=[[(F(re,100000),F(im,100000)) for re,im in row] for row in rows]
  minall=[mins(v) for v in Cz]
  term=Cz[3][0][0]-Cz[3][2][0]/3; force=2*term/(pu if term>=0 else pl)-ze*sum(norm1(hj) for hj in Cz[3])
  for lx,hx,caps_by_phase in records:
   l,r=F(lx,1000),F(hx,1000)
   U=[F(k,100000) for k in caps_by_phase[phase]]
   L=min(minall[0]+qd*x*minall[1]+(1-qd*x)*minall[2]+(qd-1)*x*minall[3]+x*force for x in (l,r))
   assert L-sum(U)>F(678,100000) and sum(U)>-10
   D=[sup_proof(*dat(l,r,j),*(row[j-1] for row in Cz),j,phase,W) for j,W in enumerate(U,1)]
   print(phase,l,r,'slack',float(L-sum(U)),'visited & depth',D,flush=True)
   n+=len(D);allbox+=sum(x for x,y in D);best=min(best,L-sum(U))
 print('total checks',n,'boxes',allbox,'minimum strict margin',float(best),flush=True)

records=[(850,875,{1:[-87600,22800,-10400,6100],3:[-92000,12200,-17800,11400]})]
assert records[0][0]==850 and records[-1][1]==875 and all(a[1]==b[0] for a,b in zip(records,records[1:]))
run(records)
