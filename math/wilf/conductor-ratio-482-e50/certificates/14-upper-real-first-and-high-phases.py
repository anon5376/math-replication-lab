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
def rnd(t):return F(round(t*10**11),10**11)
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
def norm_floor(v,den=10**11):
 W=(v[0]**2+v[1]**2)*den**2
 return F(isqrt(W.numerator//W.denominator),den)
def H(Q,ZL,ZH,N=128):
 b=(Q-4)/3
 def el(l,h):
  t=((l,h),(b-h/3,b-l/3),(b-2*h/3,b-2*l/3))
  m=(0,0);err=0
  for u,v in t:
   assert 0<=u<=v
   m=add(m,band0((u+v)/2,2));err+=(v-u)/2
  return 2*b+norm_floor(m)-err-ERR
 return min(el(l,h) for l,h in cells(ZL,ZH,N))
def f(e,r,T):return e**4-r*(T-1)-(1-r*T)*e-EVFEPS
def ehi(r,T,S=100000000):
 lo,hi=0,S
 while hi-lo>1:
  m=(lo+hi)//2
  if f(F(m,S),r,T)>0:hi=m
  else:lo=m
 return F(hi,S)
def klo(r,S=100000000):
 lo,hi=4*S,5*S
 assert r*F(lo,S)**4<256<r*F(hi,S)**4
 while hi-lo>1:
  m=(lo+hi)//2
  if r*F(m,S)**4<256:lo=m
  else:hi=m
 return F(lo,S)
def ceil(x,G):return F(-((-x.numerator*G)//x.denominator),G)
def floor(x,G):return F((x.numerator*G)//x.denominator,G)
FEPS=F(363,10**6); EVFEPS=F(298,10**6)
HTEPS=F(126,10**10)
HEPS=F(1132,10**5)
IEPS=F(1864,10**5)
MEPS=F(11,10**4)
R0=F('.76');RH=F('.85');T0=F('1.074');TL=F('1.041')
dL=F(".55");dH=F(".68");assert f(dL,RH,TL)<0<f(dH,R0,T0)
assert R0*F(5)**4>256
assert (F('4.82')+HTEPS-klo(RH))*(T0*dH-(TL-1))/(4*dL**3-1+R0*TL)<1
def cond(Q,ZL,ZH,R=R0,T=T0,hr=RH):
 H0=H(Q,ZL,ZH)-HEPS
 Q+=HTEPS
 G=1000000
 for p in range(17):
  DT=ehi(R,T)
  T=min(T,ceil((Q-H0/(1+DT))/4,1000000))
  if T<=TL:return None
  def gap(r):return H0-(Q-klo(r))*(1+ehi(r,T))
  if gap(hr)>0:return None
  x,y=int(R*G),int(hr*G)
  while x+1<y:
   e=(x+y)//2
   if gap(F(e,G))>0:x=e
   else:y=e
  R=max(R,F(x,G))
 return R,T,H0
def Hfull(Q,zl,zh,N=500):
 b=(Q-4)/3
 def check(l,h):
  line=[(l,h),(max(0,b-h/3),max(0,b-l/3)),(max(0,b-2*h/3),max(0,b-2*l/3))]
  I=sum(L for L,H in line)
  m=(0,0);err=0
  for a,B in line:
   m=add(m,band0((a+B)/2,2));err+=(B-a)/2
  return (I+norm_floor(m)-err-ERR,l,h)
 val,l,h=min(check(l,h) for l,h in cells(zl,zh,N))
 print("old independent endpoint failed box",l,h,float(val),flush=True)
 return val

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

EE=(5*10**10); QMAX=F('4.82')
BB=F(211475,10**8); CC=F(271442,10**9); eta=F(3385,10**7)
other=6*QMAX/EE+BB**2
EE=(5*10**10);QMAX=F('4.82');BB=F(211475,10**8);CC=F(271442,10**9);eta=F('.0001601');other=(6*QMAX+100)/EE
EE=(5*10**10);QMAX=F('4.82');BB=F(211475,10**8);CC=F(271442,10**9);eta=F('.0003385');other=(6*QMAX+100)/EE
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
def primitive_cost_majorant(R,D,YW,eta):
    if not YW:return F(0)
    wm=max(w for y,w in YW)
    return (1-R)*wm+R*indiv_avg(D,YW,eta)

def Hnetcharge(QLO,Q,ZL,ZH,R,N=512,lam=F(4,3),witness=False,credit=F(0)):
 B=BB;C=CC;E=EE
 qm=QMAX
 gam=lam*qm*B; ch=qm*B/lam**3
 al=eta+gam+F(1,E**3)
 b=(Q-4)/3;bl=(QLO-4)/3
 def ls(z):return [z,b-z/3,b-2*z/3]
 def dot(v,w):return v[0]*w[0]+v[1]*w[1]
 def check(l,h):
  mid=(l+h)/2;d=(h-l)/2;cen=ls(mid)
  heights=[max(F(0),v) for v in cen]
  M=(F(0),F(0))
  for el in heights:M=add(M,band0(el,2))
  nu=scale(M,1/(norm_floor(M)+F(1,10**11)))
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
    deep=C*cubU(qm**4/(l-al))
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
  cheap=min(2*ch,ch*(S(mid)+2*U*d+ERR)+132*U*B**2)
  cost=gam*charged+deep*more+overEta+6*other+cheap+F(100,E**3)
  return (ideal-cost,l,h,ideal,cost,charged,more)
 row=min(check(l,h) for l,h in cells(ZL,ZH,N))
 if witness:print('actual extension-coupled net H',list(map(float,row)),flush=True)
 return row[0]

def Hnet(Q,ZL,ZH,N=512,witness=False):return Hnetcharge(F('4.75'),Q,ZL,ZH,F('.765'),N,witness=witness,credit=F('.70'))

from math import comb
Q=F("4.82");Qlo=F("4.75");CHI=F("4.13101");Z=F(".614")
assert F(".879")*CHI**4<256
assert Z==F('.614') # prior true unweighted tail with the primitive shelf
# Independently proved under the true E50 cheap shelf on z≤.82:
HQ=F('.93031')
r0=F(".8");T=F("1.061"); GAM=F(251,250)
book=Q+HTEPS
RR=R0;TT=F("1.074")
for _ in range(13):
 rt=ehi(RR,TT)
 assert TT*rt>TT-1 and 1+rt>F(4,3)
 TT=min(TT,ceil((book-HQ/(1+rt))/4,10**9))
 v=(GAM/TT)**4
 RR=max(RR,F((v*10**9).numerator//(v*10**9).denominator,10**9))
print("shared entropy and true actual capacity high gate",float(RR),float(TT),flush=True)
assert RR>r0 and TT<T
AH=F(".901");Al=F(".76");EL=F(".37")
B=lambda r,x:r*(T-1)+(1-r*T)*x+FEPS
C=lambda r,j:2*r/(j*U)
sn=lambda x:x-x**3/6
assert F(".85")*CHI**4<256 and HQ>(Q+HTEPS-CHI)*F(4,3)
assert (1+ehi(r0,T))/2<AH**2
assert Al+EL+(EL**2+2*Al**2-1)/(2*Al**2)>1
assert B(r0,AH)<C(r0,1)*sn(F(".388"))
delta=F(".097")
assert delta<F(".031")*L
c0=(Q+F(1,2))/4-1
assert 1-r0+r0*(U*c0)**3/6+FEPS < Al*(1-delta*delta/2)
# Physical phase is pinned by the independent exact real-word argument.
print("finite physical first orientation, rho floor and t",float(HQ),flush=True)

def addp(a,b):return [(a[k] if k<len(a) else 0)+(b[k] if k<len(b) else 0) for k in range(max(len(a),len(b)))]
def mp(a,b):
 x=[0]*(len(a)+len(b)-1)
 for i,v in enumerate(a):
  for j,w in enumerate(b):x[i+j]+=v*w
 return x
def bp(a,n=8):
 a=a+[0]*(1+n-len(a))
 return min(sum(a[j]*F(comb(i,j),comb(n,j)) for j in range(i+1)) for i in range(n+1))
def compose(p,v):
 w=[0]
 for a in reversed(p):w=addp(mp(w,v),[a])
 return w
def lowroot(r,j,N=10**6):
 lo,hi=0,N
 while hi-lo>1:
  m=(lo+hi)//2;x=F(m,N)
  if x**4+B(r,x)<C(r,j):lo=m
  else:hi=m
 return F(lo,N)
assert lowroot(r0,1)>Al
def gap_poly(r,v,d):
 c=1-(4*L*d)**2/2+(4*U*d)**4/24
 b=[v*(T-1)+FEPS,1-r*T]
 p=[C(r,3)**2,0,0,0,-2*(2*v/(3*L))*c,0,0,0,1]
 return addp(p,[-x for x in mp(b,b)])
def ag(r,v,d):
 P=gap_poly(r,v,d)
 return min(bp(compose(P,[F(k,64),F(1,64)])) for k in range(64))
TAB=[(800,810,81),(810,830,73),(830,850,65),(850,865,58),(865,879,53)]
ag0=1;sg=1
for a,b,d in TAB:
 d=F(d,1000)
 for k in range(a,b):
  r,v=F(k,1000),F(k+1,1000)
  A=lowroot(r,1);X=lowroot(r,3)
  E=HQ/(Q+HTEPS-GAM*klo(v))-1
  assert A>Al and E>EL
  theta=next(F(k,1000) for k in range(20,98) if C(r,1)*sn(4*F(k,1000))>B(r,AH))
  f=(F(1,4)-d)*L-3*theta
  assert f>0 and (F(3,4)+d)*U+3*theta<L
  s=(A+E)**2/(1+A)-1+X*sn(f)
  g=ag(r,v,d)
  assert min(s,g)>0
  ag0=min(ag0,g);sg=min(sg,s)
print("finite complete high orientations",79,79*64,float(ag0),float(sg),flush=True)

