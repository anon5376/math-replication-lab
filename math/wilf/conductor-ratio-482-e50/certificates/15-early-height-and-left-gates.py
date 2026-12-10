
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import factorial
L,U=F(333,106),F(355,113)
pi0=F(3141592653589793238,10**18)
def ac(a,n=28):
 x=1/F(a);return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n))
assert abs(pi0-(16*ac(5)-4*ac(239)))+F(16,5**57*57)+F(4,239**57*57)<F(1,10**18)
ERR=F(1,10**9)
def add(x,y):return x[0]+y[0],x[1]+y[1]
def scale(x,t):return x[0]*t,x[1]*t
def mul(x,y):return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def n1(x):return abs(x[0])+abs(x[1])
def rnd(t):return F(round(t*(5*10**10)),(5*10**10))
# Angular variable in turns of pi. Each coordinate error is < 1e-13.
@lru_cache(None)
def ex(a):
 a=(a+1)%2-1;b=pi0*a
 assert abs(b)<4 and F(4)**44/factorial(44)<F(1,10**20)
 return (rnd(sum((-1)**j*b**(2*j)/factorial(2*j) for j in range(22))),
         rnd(sum((-1)**j*b**(2*j+1)/factorial(2*j+1) for j in range(22))))
def grid(l,h,n):return [l+(h-l)*i/n for i in range(n+1)]
def cells(l,h,n):
 a=grid(l,h,n);return list(zip(a[:-1],a[1:]))
J=(1,3)
def vector(t):return [(t[0],0),(t[1],t[3]),(t[2],t[4])]
def ev(c,t):
 return c[0][0]+sum(mul(v,ex(j*t))[0] for j,v in zip(J,c[1:]))
def vm(a,b,x=1):
 return [add(n,scale(v,x)) for n,v in zip(a,b)]
def rr(c,R):return [c[0],mul(c[1],R[0]),mul(c[2],R[1])]
def cur(c):
 return sum((U*j)**2*n1(v) for j,v in zip(J,c[1:]))
@lru_cache(None)
def band0(a,j):   # integral over u from 0 to a
 v0=ex(-F(j,2));v1=ex(j*(a-F(1,2)))
 return mul(add(v1,scale(v0,-1)),(0,-1/(j*pi0)))
def bm(Q,j): # integral over u from 0 to 1 of (Q-3u) e^{ij*pi*(u-1/2)}
 k=j*pi0;v0=ex(-F(j,2));v1=ex(F(j,2))
 e=add(mul(v1,(0,-1/k)),scale(add(v1,scale(v0,-1)),1/k**2))
 return add(scale(band0(F(1),j),Q),scale(e,-3))
def positive(c,l,h,n):
 assert sum(map(n1,c))<12
 u=(h-l)/n
 return min(ev(c,t) for t in grid(l,h,n))-cur(c)*u*u/8-ERR
def ambient(C,D,shift_l,shift_h,a_l,a_h,na=152,nq=5):
 y=max(abs(a_l),abs(a_h)); # endpoint coefficient maxima via convexity of n1.
 E=[max(n1(x),n1(y)) for x,y in zip(vm(C,D,a_l)[1:],vm(C,D,a_h)[1:])]
 cc=sum((U*j)**2*x for j,x in zip(J,E))
 ca=cc+sum(2*U*j*n1(y) for j,y in zip(J,D[1:]))
 P=max(ev(vm(C,D,a),s-a) for s in grid(shift_l,shift_h,nq) for a in grid(a_l,a_h,na))
 return P+cc*((shift_h-shift_l)/nq)**2/8+ca*((a_h-a_l)/na)**2/8+ERR
def accept(A,B,C,q,LL):
 assert sum(map(n1,A+B+C))<32
 w=A[0][0]*4+B[0][0]*(q-F(3,2))+C[0][0]*sum(LL)
 for k,j in enumerate(J,1):
  w+=mul(A[k],scale(band0(F(1),j),4))[0]
  w+=mul(B[k],bm(q,j))[0]
  w+=sum(mul(C[k],band0(h,j))[0] for h in LL)
 return w-ERR
from math import isqrt
def norm_floor(v,den=(5*10**10)):
 W=(v[0]**2+v[1]**2)*den**2
 return F(isqrt(W.numerator//W.denominator),den)

# Actual nonnegative centered harmonic, coupled to true z and actual parent losses.
# The returned value is already NET: no further HEPS subtraction.
def cubU(x,G=10**8):
 l,h=0,128*G
 assert F(h,G)**3>x
 while h-l>1:
  m=(h+l)//2
  if F(m,G)**3>=x:h=m
  else:l=m
 return F(h,G)
def Hnet(Q,ZL,ZH,N=512,witness=False):
 B=F(211475,10**8);C=F(271442,10**9);eta=F(3385,10**7);E=(5*10**10)
 qm=F('4.82'); lam=F(4,3)
 gam=lam*qm*B; ch=qm*B/lam**3
 eta0=6*qm/E+B**2;al=eta+gam+F(1,E**3)
 b=(Q-4)/3
 def ls(z):return [z,b-z/3,b-2*z/3]
 def dot(v,w):return v[0]*w[0]+v[1]*w[1]
 def check(l,h):
  mid=(l+h)/2;d=(h-l)/2;cen=ls(mid)
  heights=list(map(lambda v:max(F(0),v),cen))
  M=(F(0),F(0))
  for el in heights:M=add(M,band0(el,2))
  nu=scale(M,1/(norm_floor(M)+F(1,(5*10**10))))
  assert dot(nu,nu)<=1
  def S(u):return 1+dot(nu,ex(2*(u-F(1,2))))
  ds=(F(1),-F(1,3),-F(2,3))
  sl=sum(j*S(v) for v,j in zip(cen,ds) if v>=0)
  pay=U*d*d*sum(j*j for v,j in zip(cen,ds) if v>=0)
  ideal=sum(heights)+dot(nu,M)-abs(sl)*d-pay-4*ERR
  assert l>al
  deep=C*cubU(qm**4/(l-al)) if ls(l)[2]>0 else F(0)
  overEta=eta if ls(l)[1]<=5-Q else 2*eta
  cheapSpan=ch*(al+ch)+F(3,2)*qm**2*B**2/lam**2
  cheap=min(2*ch,ch*(S(mid)+2*U*d+ERR)+2*U*cheapSpan)
  cost=2*(gam+deep+overEta+3*eta0)+cheap+F(100,E**3)
  return ideal-cost,l,h,ideal,cost
 row=min(check(l,h) for l,h in cells(ZL,ZH,N))
 if witness:print('true centered Hnet minimum (gap,zlo,zhi,ideal,cost)',list(map(float,row)),flush=True)
 return row[0]


QMAX=F('4.82'); EE=(5*10**10); BB=F(211475,10**8); CC=F(271442,10**9); JJ=F(45987,10**6)
assert all(EE*x**k>=1 for x,k in [(BB,4),(CC,3),(JJ,8)])
other=6*QMAX/EE+BB**2; aa=F('.368'); p=F('.185')
assert other+4*JJ<p and 5*(1-other)>QMAX and (QMAX/5)**5*120<4**4
assert ((QMAX-4*(1-p))/5)**5*120/(24*(1-p))<aa**4
eta=F(3385,10**7); FEPS=F(412,10**6); HTEPS=F(126,10**10)
assert other+aa*BB<F('.000784')
assert ((4*(1-F('.000784'))/QMAX)*(1-F(1,EE)))**4/24>F('.01')
assert ((QMAX-4*(1-F('.000784')))/5)**5*120/(24*(1-F('.000784')))<F('.16')**4
other=(6*QMAX+100)/EE
assert other+F('.16')*BB<eta
assert FEPS==F('.000412')
assert QMAX*other/(1-eta)<HTEPS
GAM=F(251,250)
# For the response at r>=.8 we already proved rho<.879.
def ef(x,r,t):return x**4-r*(t-1)-(1-r*t)*x- (F('.000298') if r>=F('.8') else FEPS)
def rt(r,t):
 lo,hi=F(0),F(1)
 assert ef(lo,r,t)<0<ef(hi,r,t)
 for _ in range(30):
  m=(lo+hi)/2
  if ef(m,r,t)>0:hi=m
  else:lo=m
 assert 4*hi**3>1-r*t and t*hi>t-1
 return hi
def ceil(x,D=10**9):return F(-((-x.numerator*D)//x.denominator),D)
def floor(x,D=10**9):return F(x.numerator*D//x.denominator,D)
def k0(r):
 lo, hi=F(4),F(5)
 for _ in range(32):
  m=(lo+hi)/2
  if r*m**4>256:hi=m
  else:lo=m
 return lo
def boots(q,l,h,R,T,G):
 H=Hnet(q,l,h,1024,True); HH=q+HTEPS
 for _ in range(12):
  T=min(T,ceil((HH-H/(1+rt(R,T)))/4)); R=max(R,floor((G/T)**4))
 for r in [F('.794'),F('.795'),F('.796'),F('.797'),F('.82'),F('.823'),F('.83')]:
  print('scalar',float(q),float(G),float(R),float(T),float(r),float(H-(1+rt(r,T))*(HH-G*k0(r))),flush=True)
# 1-dimensional integer occupied-gate average in the actual accepted family.
# y=tall extension's true primitive excess, not its circular projection.
MS=10**39
def indiv_avg(D,YW,eta):
    YW=[(y,w) for y,w in YW if w>0]
    if not YW:return F(0)
    wm=max(w for y,w in YW)
    YW=sorted(YW)
    if len(YW)==1:
        combos=[(j*YW[0][0], j*YW[0][1]) for j in range(5)]
    else:
        (y,w),(v,h)=YW
        assert y>0 and v>=y
        # A primitive which clears both thresholds earns at most the larger weight.
        h=max(w,h)
        combos=[(j*y+k*v,j*w+k*h) for k in range(5) for j in range(5-k)]
    levels=sorted((max(F(0),min(F(1),c-D)),w) for c,w in combos)
    best=area=pre=F(0)
    for x,w in levels:
        area+=(x-pre)*best
        best=max(best,w)
        pre=x
    area+=(1-pre)*best
    # B(u) monotone and bounded by 4*wm; one actual m-grid, followed by N>=m(1-eta).
    return min(wm,(area/4+wm/MS)/(1-eta))

# Actual independent-label occupancy and actual accepted offset support.
from math import comb
def prior_tail(k,p):
 return sum(comb(4,i)*p**i*(1-p)**(4-i) for i in range(k,5))
@lru_cache(maxsize=None)
def binom_cap(R,D,Y,eta):
 G0=10**8
 out=F(1)
 for k in range(1,5):
  W=k*Y-D
  if W>=1:A0=F(0)
  else:A0=min(F(1),(1-max(F(0),W)+F(2,MS))/(1-eta))
  T0=1-R+R*A0
  if T0>=1:continue
  l,h=0,G0
  while h-l>1:
   m=(l+h)//2
   if prior_tail(k,F(m,G0))<=T0:l=m
   else:h=m
  assert prior_tail(k,F(h,G0))>T0
  out=min(out,F(h,G0))
 return out
def binscore(R,D,YW,eta):
 v=F(0); total=F(0)
 for y,w in sorted(YW):
  if w>v:
   total+=(w-v)*binom_cap(R,D,y,eta);v=w
 return total

def primitive_cost_majorant(R,D,YW,eta):
    if not YW:return F(0)
    wm=max(w for y,w in YW)
    return min((1-R)*wm+R*indiv_avg(D,YW,eta),binscore(R,D,YW,eta))


def lower_shelf(q,zh,lam):
 b=5-q
 ls=[min(F(1),((j-3)*q+16-5*j-j*zh)/3) for j in range(4)]
 ga=lam*QMAX*BB
 true_q=q-sum(max(b,l) for l in ls)+4*eta+sum(l>b for l in ls[1:])*ga+F(20,EE**3)
 nu=F('4.69'); rel=F(3,10**8)
 assert F('.76')*F(EE-1,EE)**3*8>6 and (4*(1+F(1,EE))/lam/rel)**4<EE**3
 assert 0<true_q<q<=QMAX
 return min(true_q**4*BB/(lam**3*(1-rel)**3*nu**3),QMAX*BB/lam**3),true_q
def Hnetcharge(QLO,Q,ZL,ZH,R,N=512,lam=F(4,3),witness=False,credit=F(0)):

 B=BB;C=CC;E=EE
 qm=QMAX
 gam=lam*qm*B; ch,actualShelf=lower_shelf(Q,ZH,lam)
 al=eta+gam+F(1,E**3)
 b=(Q-4)/3;bl=(QLO-4)/3
 def ls(z):return [z,b-z/3,b-2*z/3]
 def dot(v,w):return v[0]*w[0]+v[1]*w[1]
 def check(l,h):
  mid=(l+h)/2;d=(h-l)/2;cen=ls(mid)
  heights=[max(F(0),v) for v in cen]
  M=(F(0),F(0))
  for el in heights:M=add(M,band0(el,2))
  nu=scale(M,1/(norm_floor(M)+F(1,(5*10**10))))
  assert dot(nu,nu)<=1
  def S(u):return 1+dot(nu,ex(2*(u-F(1,2))))
  ds=(F(1),-F(1,3),-F(2,3))
  sl=sum(j*S(v) for v,j in zip(cen,ds) if v>=0)
  pay=U*d*d*sum(j*j for v,j in zip(cen,ds) if v>=0)
  ideal=sum(heights)+dot(nu,M)-abs(sl)*d-pay-4*ERR
  assert l>al
  def sup(v,n=6):
    return min(F(2),max(S(t) for t in grid(F(0),v,n))+4*U**2*(v/n)**2/8+ERR)
  s2,s3=ls(l)[1:]
  earns=[(max(l,bl+2*l/3),sup(s2))] if s2>0 else []
  if s3>0:
    earns.append((max(l,bl+l/3),sup(s3)))
    Y2=max(2*l,bl+4*l/3)
    more=primitive_cost_majorant(R,Q-4,[(Y2,sup(s3))],eta)
    deep=C*cubU(actualShelf**4/(l-al))
  else:
    more=deep=F(0)
  charged=primitive_cost_majorant(R,Q-4,earns,eta)
  # If an earlier parent can be used for j2, each of its axes has y<=s2.
  # In the j3 incidence the same parent has one other tall, max<=s2.
  # Its two short axes then use <=2u, so extension y>=D-s2-s3.
  if s3>0:
    small=earns[:1]+[(max(l,bl+l/3,QLO-4-s2-s3),sup(s3))]
    large=[(max(l,bl+l/3),sup(s3))]
    charged=min(charged,max(primitive_cost_majorant(R,Q-4,small,eta),
                         primitive_cost_majorant(R,Q-4,large,eta)))
  u0=5-Q
  def sup_range(l,u,n=6):
    if u<l:return F(0)
    return min(F(2),max(S(t) for t in grid(l,u,n))+4*U**2*((u-l)/n)**2/8+ERR)
  k5=max(sup_range(u0,h),2*sup_range(u0,s2),3*sup_range(u0,s3))
  overEta=eta*max(F(0),k5-credit)
  span=ch*(al+ch)+F(3,2)*C*cubU(actualShelf**4*ch**2)
  cheap=min(2*ch,ch*(S(mid)+2*U*d+ERR)+2*U*span)
  cost=gam*charged+deep*more+overEta+6*other+cheap+F(100,E**3)
  return (ideal-cost,l,h,ideal,cost,charged,more)
 row=min(check(l,h) for l,h in cells(ZL,ZH,N))
 if witness:print('actual extension-coupled net H',list(map(float,row)),flush=True)
 return row[0]

def kup(r):return k0(r)+F(1,2**32)
def scoreR(q0,q,z0,z1,rr,N=1024):
 return Hnetcharge(q0,q,z0,z1,rr,N,witness=True,credit=F('.70'))
# max quartic residual at the real t lower variable, not at the independently highest t.
dlo,dhi=F('.51'),F('.69'); rlo,rhi=F('.76'),F('.879');tlo,thi=F('1.03'),F('1.074')
assert (GAM*k0(rhi)/4)>tlo and rhi*thi<1
assert ef(dlo,rhi,tlo)<0 and ef(dhi,rlo,thi)>0 and tlo*dlo>thi-1
n=4*dlo**3-1+rlo*tlo
assert n>0
assert 4*(1+dlo)>(QMAX+HTEPS-4*tlo)*rhi*(1-dlo)/n
def direct(q,H,Rtarget, Rlo=rlo):
 best=1
 # Collapsed from all independent t ranges using the strict true t derivative above.
 for l,u in cells(Rlo,Rtarget,256):
  x=rt(l,GAM*kup(l)/4)
  test=H-(q+HTEPS-GAM*k0(u))*(1+x)
  best=min(best,test)
 return best


# E50 actual full-grid and rho-weighted parity bounds.
# The full-grid integral of each nonconstant even phase is exactly zero (m>4).
er=F(3385,10**7)
jitter=F(16,(5*10**10)**3)/(1-er)
even=er/(1-er)+jitter
odd=F('.000412')
assert F('.879')*even<F('.000298') and F('.879')*odd<F('.000363')
assert (odd-jitter)**2>(er/(1-er))**2*(1+(2/L)**2)
assert odd>er/(1-er)*(1+2/(3*L))+jitter
print('true E50 accepted relative even and rho-weighted even',float(even),float(F('.879')*even),flush=True)



R=F('.85');T=F('1.05040')
for ql,q,zh in [('4.75','4.8','.36'),('4.8','4.82','.35')]:
 l,q,z=map(F,(ql,q,zh))
 H=scoreR(l,q,F('.25'),z,R,512)
 gap=H-(q+HTEPS-4*T)*(1+rt(R,T))
 print('E50 exact early prerequisite .05040',l,q,z,float(gap),flush=True)
 assert gap>F('.0003')
R=F('.85')
for ql,q,zh in [('4.75','4.8','.303'),('4.8','4.82','.294')]:
 l,q,z=map(F,(ql,q,zh))
 H=scoreR(l,q,F('.25'),z,F('.76'),512)
 gap=direct(q,H,R)
 print('E50 exact negative early actual left',l,q,z,float(gap),flush=True)
 assert gap>F('.0039')

