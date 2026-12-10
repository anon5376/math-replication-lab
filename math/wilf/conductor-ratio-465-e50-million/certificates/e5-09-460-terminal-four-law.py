# Scalar records from linear-search proposal, rounded to 1e-5.
CO={
1:[[(-100000, -11793), (38456, -5805), (-11526, 19486), (3190, -9013)], [(-97605, 38714), (50156, -46918), (-13451, 29075), (161, -8253)], [(10815, 14879), (-15797, 11774), (-16130, 2066), (5077, 835)], [(100000, -6173), (-25871, -1143), (-30373, -4970), (-271, -7816)]],
3:[ [(-100000,-5688),(6002,-12229),(26854,24693),(-12030,-11784)],
    [(-100000,16912),(66377,-24443),(-34998,19912),(10509,-7797)],
    [(10663,6926),(5627,-4089),(10111,-7394),(6011,2858)],
    [(100000,7288),(-6580,7917),(-80097,-5646),(15630,13031)] ] }
from fractions import Fraction as F
from math import isqrt,comb
qd=F('1.04930'); pl,pu=F(333,106),F(355,113)
eta=F('.001275')
def dat(rrlo,rrhi,j):
 B=1-qd*rrlo; A=(qd-1)*rrhi+(F('.001357') if j%2 else F('.001118'))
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
  term=Cz[3][0][0]-Cz[3][2][0]/3
  m0=2*term/(pu if term>=0 else pl); hi0=maxsemicirc(Cz[3])
  assert hi0>=m0
  guard=sum(map(norm1,Cz[3]))/10**10
  force=(m0-eta*hi0-guard)/(1-eta)
  print("one common omitted grid score",phase,float(m0),float(hi0),float(m0-force),flush=True)
  for lx,hx,caps_by_phase in records:
   l,r=F(lx,1000),F(hx,1000)
   caps1={834:[-91300,24760,-10643,5087],835:[-91300,24760,-10643,5087],837:[-91330,24766,-10640,5091],
           840:[-91375,24775,-10620,5095],845:[-91400,24840,-10590,5125],
           855:[-91520,24840,-10560,5130],865:[caps_by_phase[1][0]+230,24820,-10490,5130]}
   U=[F(k,100000) for k in (caps1[lx] if phase==1 else [a+150 for a in caps_by_phase[phase]])]
   L=min(minall[0]+qd*x*minall[1]+(1-qd*x)*minall[2]+(qd-1)*x*minall[3]+x*force for x in (l,r))
   assert L>sum(U)>-10
   D=[sup_proof(*dat(l,r,j),*(row[j-1] for row in Cz),j,phase,W) for j,W in enumerate(U,1)]
   print(phase,l,r,'slack',float(L-sum(U)),'visited & depth',D,flush=True)
   n+=len(D);allbox+=sum(x for x,y in D);best=min(best,L-sum(U))
 print('total checks',n,'boxes',allbox,'minimum strict margin',float(best),flush=True)

records=[[830,832,{"1":[-91211,24581,-10612,5154],"3":[-92076,12554,-18092,11284]}],[832,835,{"1":[-91226,24601,-10592,5152],"3":[-92116,12497,-18116,11253]}],[835,840,{"1":[-91246,24632,-10563,5147],"3":[-92173,12419,-18153,11206]}],[840,845,{"1":[-91290,24660,-10524,5185],"3":[-92280,12291,-18215,11124]}],[845,855,{"1":[-91306,24741,-10459,5240],"3":[-92366,12201,-18271,11050]}],[855,865,{"1":[-91486,24707,-10480,5217],"3":[-92568,12003,-18326,10886]}],[865,875,{"1":[-91660,24682,-10500,5193],"3":[-92755,11848,-18373,10722]}]]
records=[(a,b,{int(x):y for x,y in cs.items()}) for a,b,cs in records]
records=[x for x in records if x[0]>=835]
l0,h0,c0=records.pop(0)
records=[(837,840,c0)]+records
assert records[0][0]==837 and records[-1][1]==875 and all(a[1]==b[0] for a,b in zip(records,records[1:]))
run(records)

