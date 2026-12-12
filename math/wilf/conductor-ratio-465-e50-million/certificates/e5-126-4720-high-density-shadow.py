from fractions import Fraction as F
import sys
UQ=F('4.720'); R=F(sys.argv[1]); c=F(sys.argv[2])
err=F('.000222')
as0=R*(c-1)+err; bs0=1-c*R
pl,pu=F(333,106),F(355,113)

# The final actual W comes from the one true grid, not a limiting value.
ETA=F(".000181")
qe=(ETA/(1-ETA)); m=F(400)*pu/((5*10**7)**4*(1-ETA))
assert err>qe*(1+2/(3*pl))+m
assert (err-m)**2>qe*qe*(1+(2/pl)**2)

def threshold(j):
 a=2*R/(j*pl) if j else 0
 lo,hi=0,10**6
 while hi-lo>1:
  m=(lo+hi)//2;v=F(m,10**6)
  if v**4>as0+bs0*v+a:hi=m
  else:lo=m
 return F(hi,10**6)
D=threshold(0);Vs={j:threshold(j) for j in [1,3]}

assert 0<bs0
assert D**4>as0+bs0*D and 4*D**3>bs0 and c*D>c-1
dat={}
for j in [1,3]:
 V=Vs[j]; u0=2/(j*pl); u1=2/(j*pu)
 assert V**4>as0+bs0*V+R*u0 and 4*V**3>bs0 and c*V>c-1+u0
 assert R*(u1+1)-1-err>((c-1+u0)/c)**4
 A=R*u0; E=as0+bs0*V+R*(u0-u1)
 assert A-E>F(1,20) and A+E<1
 dat[j]=(A,E)
def add(z,w):return (z[0]+w[0],z[1]+w[1])
def scale(z,v):return (z[0]*v,z[1]*v)
def mul(z,w):return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def re(z,w):return z[0]*w[0]-z[1]*w[1]
def n1(z):return abs(z[0])+abs(z[1])
def pwr(z,n):
 acc=(1,0)
 for _ in range(n):acc=mul(acc,z)
 return acc
jone=(F(0),F(1)); H=128
grid=[]
for h in range(H):
 t=F(h,H); w=((1-t*t)/(1+t*t),2*t/(1+t*t))
 for _ in range(4):grid.append(w);w=mul(jone,w)
powers=[[pwr(w,j) for j in range(1,5)] for w in grid]
def mintrig(u):
 cur=sum(j*j*n1(x) for j,x in enumerate(u,1))
 return min(sum(re(x,y) for x,y in zip(u,pow)) for pow in powers)-cur/(2*H*H)
def cs(t):return [(F(x,100000),F(y,100000)) for x,y in t]
# Rounded dual witnesses; their validity is independent of how they were found.
poly={
 1:(cs([(-100000,-4118),(47482,-10811),(-19525,17959),(5815,-7239)]),
    cs([(38446,10248),(-12388,15465),(-23501,11377),(-8342,3210)])),
 3:(cs([(-100000,-17298),(0,0),(32395,18766),(-13681,-10587)]),
    cs([(39524,3944),(0,0),(-16146,-3269),(-7477,-3708)]))}
hilo,hihi=F(70710678,10**8),F(70710679,10**8)
assert hilo**2<F(1,2)<hihi**2
def upper(j,u,v,branch):
 if j%2==0:
  cur=D*n1(u)+16*D**4*n1(v)
  sup=max(D*re(u,w)+D**4*re(v,p[3]) for w,p in zip(grid,powers))
 else:
  A,E=dat[j]; gap=A-E; S=10**10
  cur=n1(u)*(E/(4*gap)+3*E**2/(16*gap**2))+n1(v)*E
  vals=[]
  for w in grid:
   y=add((A,0),scale(w,E))
   # The floating fourth root proposes rational co-ordinates only.
   # The error with respect to the proper branch is then proved arithmetically.
   app=(float(y[0])+1j*float(y[1]))**.25
   z=(F(round(app.real*S),S),F(round(app.imag*S),S))
   assert z[0]>F(3,10) and pwr(z,2)[0]>F(1,20)
   assert n1(add(pwr(z,4),scale(y,-1)))<F(1,10**8)
   if j==1:a=re(u,z); b=re(v,y)
   else:
    uw=mul(u, (1 if branch==1 else -1,1)); s=re(uw,z)
    a=s*(hihi if s>=0 else hilo); b=-re(v,y)
   vals.append(a+b)
  sup=max(vals)+n1(u)/10**7
 return sup+cur/(2*H*H)
for branch,(u,v) in poly.items():
 f,g=mintrig(u),mintrig(v)
 d=[upper(j,x,y,branch) for j,(x,y) in enumerate(zip(u,v),1)]
 h=v[0][0]-v[2][0]/3
 correction=2*R*h/(pu if h>=0 else pl)
 gap=f+(1-R)*g+correction-R*err*sum(map(n1,v))-sum(d)
 print('phase',branch,'lower separation',float(gap))
 assert h>0 and g<=0 and gap>F(1,1000)
