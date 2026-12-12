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
 def M(z):
  lens=(z,b-z/3,b-2*z/3)
  assert min(lens)>=0
  r=(F(0),F(0))
  for ell in lens:r=add(r,band0(ell,2))
  return r
 def proj(a,b):return a[0]*b[0]+a[1]*b[1]
 def el(l,h):
  mid=M((l+h)/2)
  nu=scale(mid,1/(norm_floor(mid)+F(1,10**11)))
  assert nu[0]**2+nu[1]**2<=1
  lower=min(proj(nu,M(l)),proj(nu,M(h)))
  return 2*b+lower-(2*U*F(14,9))*(h-l)**2/8-ERR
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
IEPS=F(566,10**5)
MEPS=F(11,10**4)
GAM=F(251,250)
R0=F('.796');RH=F('.85');T0=F('1.061');TL=F('1.041')
dL=F(".55");dH=F(".68");assert f(dL,RH,TL)<0<f(dH,R0,T0)
assert R0*F(5)**4>256
assert (F('4.82')+HTEPS-GAM*klo(RH))*(T0*dH-(TL-1))/(4*dL**3-1+R0*TL)<1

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
other=(6*QMAX+100)/EE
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

def Hnetcharge(QLO,Q,ZL,ZH,R,N=512,lam=F(4,3),witness=False):
 B=BB;C=CC;E=EE
 qm=QMAX
 gam=lam*qm*B; ch,actualShelf=shelf_cheaps(Q,ZH,lam)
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
    deep=C*cubU(actualShelf**4/(l-al))
  else:
    more=deep=F(0)
  charged=primitive_cost_majorant(R,Q-4,earns,eta)
  # Distinguish the genuine earlier parent by its own largest excess.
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
  overEta=eta*max(F(0),k5-F('.70'))
  cheapSpan=ch*(al+ch)+F(3,2)*C*cubU(actualShelf**4*ch**2)
  cheap=min(2*ch,ch*(S(mid)+2*U*d+ERR)+2*U*cheapSpan)
  cost=gam*charged+deep*more+overEta+6*other+cheap+F(100,E**3)
  return (ideal-cost,l,h,ideal,cost,charged,more)
 row=min(check(l,h) for l,h in cells(ZL,ZH,N))
 if witness:print('actual extension-coupled net H',list(map(float,row)),flush=True)
 return row[0]

def Hnet(Q,ZL,ZH,N=512,witness=False,QL=F('4.75'),R=F('.796')):return Hnetcharge(QL,Q,ZL,ZH,R,N,witness=witness)


def cond(Q,ZL,ZH,R=R0,T=T0,hr=RH,centered=False,QL=F('4.75')):
 H0=Hnet(Q,ZL,ZH,192,True,QL=QL)
 Q+=hscope(Q)
 G=1000000
 for p in range(17):
  DT=ehi(R,T)
  T=min(T,ceil((Q-H0/(1+DT))/4,1000000))
  if T<=TL:return None
  R=max(R,floor((GAM/T)**4,10**7))
  if R>=hr:return None
  def gap(r):return H0-(Q-GAM*klo(r))*(1+ehi(r,T))
  if gap(hr)>0:return None
  x,y=int(R*G),int(hr*G)
  while x+1<y:
   e=(x+y)//2
   if gap(F(e,G))>0:x=e
   else:y=e
  R=max(R,F(x,G))
 return R,T,H0
CUT=[F(3,4),F(1),F(11,10)]
EPS=F(1,10**8)
def termmin(x,y,r):
 return min(mul(x,R)[0] for R in r[0])+min(mul(y,R)[0] for R in r[1])
def posall(A,l,h,R,n=320):
 if all(A[j]==(0,0) for j in (1,2)):return A[0][0]
 assert sum(map(n1,A))<20
 H=max(n1(a) for a in R[0])*(U**2)*n1(A[1])+max(n1(a) for a in R[1])*(3*U)**2*n1(A[2])
 hi=(h-l)/n
 def f(x):
  return A[0][0]+termmin(mul(A[1],ex(x)),mul(A[2],ex(3*x)),R)
 return min(f(t) for t in grid(l,h,n))-H*hi**2/8-EPS
@lru_cache(None)
def band1(h,j):
 k=j*pi0;a=ex(-F(j,2));b=ex(j*(h-F(1,2)))
 return add(mul(b,(0,-h/k)),scale(add(b,scale(a,-1)),1/k**2))
def Iv(h,j):
 if j==0:return (h,0)
 return band0(h,j)
def Uv(h,j):
 if j==0:return (h*h/2,0)
 return band1(h,j)

# Keep the three compulsory u-window cutoffs coupled within each q,z rectangle.
# The midpoint real hinge tangent still supplies exactly affine Q forcing.
def slot_cell(ql,qh,zl,zh,T,R):
 qm,zm=(ql+qh)/2,(zl+zh)/2
 dq,dz=(qh-ql)/2,(zh-zl)/2
 cen=(zm,(qm-4-zm)/3,(qm-4-2*zm)/3)
 rad=(dz,(dq+dz)/3,(dq+2*dz)/3)
 D=U*(max(map(n1,R[0]))*n1(T[1])+3*max(map(n1,R[1]))*n1(T[2]))
 pay=sum(D*d*d/2+EPS*d for d,s in zip(rad,cen) if s>=0)
 return qm,cen,pay
def slot_phase(q,z,cen,j):
 spi=(z,(q-4-z)/3,(q-4-2*z)/3)
 ff=(F(0),F(0))
 for s,v in zip(cen,spi):
  if s>=0:
   y=Iv(s,j)
   der=(F(1),F(0)) if j==0 else ex(j*(s-F(1,2)))
   ff=add(ff,add(y,scale(der,v-s)))
 return ff
def hscope(qh):
 E=(5*10**10); B=F(211475,10**8); eta=F(3385,10**7)
 return qh*(6*qh+100)/E/(1-eta)

def acceptance(ALL,q,qmid,LL,R,z=None):
 S=[(0,0)]*3
 for i,j in enumerate((0,1,3)):
  T=[scale(Iv(F(1),j),4),add(scale(Iv(F(1),j),q),scale(Uv(F(1),j),-3)),(0,0)]
  if z is None:
   for e in LL:T[2]=add(T[2],Iv(e,j))
  else:T[2]=slot_phase(q,z,LL,j)
  for c in CUT:
   h=max(F(0),min(F(1),(qmid-4*c)/3))
   T.append(add(scale(Iv(h,j),q-4*c),scale(Uv(h,j),-3)))
  for A,b in zip(ALL,T):S[i]=add(S[i],mul(A[i],b))
 assert sum(n1(w) for A in ALL for w in A)<50
 return S[0][0]+termmin(S[1],S[2],R)-EPS

SIN=lambda x:x-x**3/6
def rtU(n,G=10**10):return F(isqrt(n.numerator*G*G//n.denominator)+1,G)
DIR=[(1,0),(-1,0),(0,1),(1,1),(-1,1),(1,2),(-1,2),(2,1),(-2,1)]
from itertools import combinations
def lshape(r,R,T,shape):
 assert T>F(1,F(".467"))*(T-1+2/(3*L))
 P=[(a,b,F(c)-F(1,100)) for (a,b),c in zip(DIR,shape)]
 def lo(u,U0,v,V):
  s=(u*u+v*v)/2;S=(U0*U0+V*V)/2
  p,P0=s*s,S*S;q=S*rtU(S)
  def low(x):
   k=2*x/(3*U);K=2*x/(3*L)
   d=max(F(0),k*p-1,1-K*P0)
   return d*d+4*k*u*u*v*v-(x*(T-1)*P0+(1-x*T)*q+FEPS*P0)**2
  return min(low(r),low(R))
 x0=F('.467')
 assert x0**4+r*(T-1)+(1-r*T)*x0+FEPS<2*r/(3*U)
 assert (F('3.1')*x0)**2>2 and F('2.2')*x0>1
 stack=[(F(1),F("3.1"),F(0),F("2.2"),0)]
 ct=[0,0,0];depth=0;gap=1
 while stack:
  u,U0,v,V,dep=stack.pop()
  depth=max(depth,dep)
  if all(a*(U0 if a>=0 else u)+b*V<=c for a,b,c in P):
   ct[0]+=1;continue
  g=lo(u,U0,v,V)
  if g>0:
   ct[1]+=1;gap=min(gap,g);continue
  if dep>=28:
   # Every surviving full terminal box is included by increasing only the
   # supporting faces it actually meets. Earlier included/excluded boxes remain valid.
   ct[2]+=1
   for i,(a,b,c) in enumerate(P):
    val=a*(U0 if a>=0 else u)+b*V
    if val>c:
     scale=10**6
     upper=F(-((-val.numerator*scale)//val.denominator),scale)
     P[i]=(a,b,upper+F(1,10**5))
   continue
  if U0-u>=V-v:
   m=(U0+u)/2;stack.extend([(u,m,v,V,dep+1),(m,U0,v,V,dep+1)])
  else:
   m=(v+V)/2;stack.extend([(u,U0,v,m,dep+1),(u,U0,m,V,dep+1)])
 V=[]
 W=P+[(a,-b,c) for a,b,c in P if b]
 for (a,b,c),(e,f,g) in combinations(W,2):
  d=a*f-b*e
  if not d:continue
  x,y=(c*f-b*g)/F(d),(a*g-c*e)/F(d)
  if all(i*x+j*y<=k for i,j,k in W):V.append(((x+y)/2,(x-y)/2))
 V=sorted(set(V)); assert len(V)>=3
 print("adaptive polygon",ct,depth,float(gap),[str(c) for a,b,c in P],flush=True)
 return V
def first_region(r,T,outer):
 lo,hi,j=map(F,outer); d=ehi(r,T)
 amax=rtU((1+d)/2)
 b=lambda a:r*(T-1)+(1-r*T)*a
 u=2*r/U
 al,ah=F(".76"),F(".9")
 g=lambda x:x**4+b(x)-u+FEPS
 assert g(al)<0<g(ah)
 for _ in range(30):
  x=(al+ah)/2
  if g(x)<0:al=x
  else:ah=x
 th=next(F(n,10000) for n in range(450,1001) if u*SIN(4*F(n,10000))>b(amax)+FEPS)
 lo=min(lo,floor((1-th*th/2)/amax,10**6))
 hi=max(hi,ceil(1/al,10**6))
 j=max(j,ceil(th/al,10**6))
 assert lo*amax<=1-th*th/2 and al*hi>=1 and j*al>=th
 return [(a,b) for a,b in product((lo,hi),(-j,j))],amax


# Refined actual deficit span and rank-five support for the positive affine chart.
def sup_poly(c,l,h,n=60):
 if h<l:return F(0)
 return max(ev(c,t-F(1,2)) for t in grid(l,h,n))+cur(c)*((h-l)/n)**2/8+ERR
def cubU(x,G=10**8):
 l,h=0,64*G
 assert F(h,G)**3>x
 while h-l>1:
  m=(h+l)//2
  if F(m,G)**3>=x:h=m
  else:l=m
 return F(h,G)
def shelf4(q,zh):
 b=5-q
 ls=[((j-3)*q+16-5*j-j*zh)/3 for j in range(4)]
 ga=F(4,3)*QMAX*BB
 return q-sum(max(b,l) for l in ls)+4*eta+sum(l>b for l in ls[1:])*ga+F(20,EE**3)

def shelf_cheaps(q,zh,lam):
 # Preserves actual seed. For z=b the cheap loss is identically zero.
 # In z>b, true Lth weight is below 4m. Remove rank≤2 from its ball.
 # Frozen universal actual H0>.93 and actual root D<.68 buy absolute ν>4.69.
 low=F('4.69');
 assert F('.68')**4-F('.8')*(F('1.061')-1)-(1-F('.8')*F('1.061'))*F('.68')-F('.00057')>0
 assert F('4.13101')*F(251,250)+F('.93')/(1+F('.68'))-F('0.0000000063')>low
 rel=F(3,10**8)
 assert F('.76')*F(EE-1,EE)**3*8>6
 assert (4*(1+F(1,EE))/lam/rel)**4<EE**3
 s=shelf4(q,zh)
 assert 0<s<q and q-1-F('.25')<4
 return min(s**4*BB/(lam**3*(1-rel)**3*low**3),QMAX*BB/lam**3),s

def hard_budget(A,B,T,H,ql,qh,zl,zh,raw,rlo=F('.796'),direct_raw=None):
 C3=F(271442,10**9); C4=F(211475,10**8); E=(5*10**10)
 assert E*C3**3>=1 and E*C4**4>=1
 eta=F(3385,10**7); oth=(6*F('4.82')+100)/E
 gam=F(4,3)*F('4.82')*C4; cheap,actualShelf=shelf_cheaps(qh,zh,F(4,3))
 al=eta+gam+F(1,E**3)
 assert zl>al
 gamma2=C3*cubU(actualShelf**4/(zl-al)) if qh-4>2*zl else F(0)
 # Integrate the true earlier tail only up to the actual maximal overshoot,
 # without the factor 2 from replacing (x-alpha) with x/2.
 Pcut=qh-4-zl
 excess=(al*gam+F(3,2)*cubU(actualShelf**4*Pcut**2)*C3)/(1-eta)
 cheapSpan=cheap*(al+cheap)+F(3,2)*C3*cubU(actualShelf**4*cheap**2)
 D=U*sum(j*n1(v) for j,v in zip(J,T[1:]))
 semax=max(F(0),(qh-4-zl)/3); semin=max(F(0),(ql-4-zh)/3)
 s3max=max(F(0),(qh-4-2*zl)/3); s3min=max(F(0),(ql-4-2*zh)/3)
 u1=sup_poly(T,zl,zh)
 u23=max(sup_poly(T,semin,semax),sup_poly(T,s3min,s3max))
 u3=sup_poly(T,F(0),s3max)
 uC=sum(map(n1,T))
 endpoint=u23*gam+u3*gamma2+u1*cheap+D*(excess/3+cheapSpan)
 early=sup_poly(T,F(0),semax)
 late=sup_poly(T,(ql-4)/3,zh)
 lo_b=(ql-4)/3
 earns=[(max(zl,lo_b+2*zl/3),max(F(0),early))] if semax>0 else []
 if s3max>0:earns.append((max(zl,lo_b+zl/3),max(F(0),u3)))
 mw=primitive_cost_majorant(rlo,qh-4,earns,eta)
 if s3max>0:
  small=earns[:1]+[(max(zl,lo_b+zl/3,ql-4-semax-s3max),max(F(0),u3))]
  large=[(max(zl,lo_b+zl/3),max(F(0),u3))]
  mw=min(mw,max(primitive_cost_majorant(rlo,qh-4,small,eta),
                primitive_cost_majorant(rlo,qh-4,large,eta)))
 dw=primitive_cost_majorant(rlo,qh-4,[(max(2*zl,lo_b+4*zl/3),max(F(0),u3))],eta) if s3max>0 else F(0)
 coupled=mw*gam+dw*gamma2+min(late*cheap,u1*cheap+D*cheapSpan)
 active=min(endpoint,early*gam+u3*gamma2+late*cheap,coupled)
 baseline=uC*(gam+gamma2+cheap)
 ambient=F(0)
 # Exact one-sided path derivative: azimuth and affine variations are combined.

 A0=vm(A,T);D0=B[:]
 for c,h0 in H:
  assert c<1+zl
  A0=vm(A0,h0,-c); D0=vm(D0,h0)
 for a in [F(1)+zl,F('1.82')]:
  M=vm(A0,D0,a)
  path=[D0[0]]+[add(D0[k],mul(M[k],(0,-j*pi0))) for k,j in enumerate(J,1)]
  ambient=max(ambient,sup_poly(path,-F(1,2),F(3,2),80))
 negslope=max(F(0),sup_poly([scale(w,-1) for w in D0],-F(1,2),F(3,2),80))
 ambient=min(ambient,raw+negslope)

 def rank5score(l,h,k,q):
  if l>h:return F(0)

  def F0(u):
   X=vm(vm([scale(x,4) for x in A],T,k),B,q-3*u)
   for c,h0 in H:X=vm(X,h0,max(F(0),q-3*u-4*c))
   return X
  ends=[l]+sorted(set((q-4*c)/3 for c,h0 in H if l<(q-4*c)/3<h))+[h]
  val=F(0)
  for a,b in zip(ends,ends[1:]):
   W=[F0(a),F0(b)]
   D1=[scale(v,-3) for v in B]
   for c,h0 in H:
    if (q-4*c)/3>a:D1=vm(D1,h0,-3)
   K=sum((U*j)**2*max(n1(M[i]) for M in W)+2*U*j*n1(D1[i]) for i,j in enumerate(J,1))
   nn=32
   val=max(val,max(ev(F0(u),u-F(1,2)) for u in grid(a,b,nn))+K*((b-a)/nn)**2/8+ERR)
  return val
 u0=5-qh; k=1+int(semax>=u0)+int(s3max>=u0)
 R5=max(rank5score(u0,zh,k,q) for q in [ql,qh])
 R5=max(R5,max(rank5score(u0,F(1),0,q) for q in [ql,qh]))
 R0=4*sum(map(n1,A))+qh*sum(map(n1,B))+3*uC+sum(max(0,qh-4*c)*sum(map(n1,h0)) for c,h0 in H)
 # Integrate the exact piecewise upper on the actual clipping amount.
 Acoef=C3*cubU(actualShelf**4)
 bins=[Pcut*x for x in [F(0),F(1,20),F(3,20),F(7,20),F(13,20),F(1)]]
 def tw(l,h):
  u=max(F(0),min(h,al)-l)
  lo=max(F(0),l-al); hi=max(F(0),h-al)
  out=gam*u
  if hi>lo:
   ll=max(F(0),cubU(lo**2)-F(1,10**8))
   hh=cubU(hi**2)
   out+=min(gam*(hi-lo),F(3,2)*Acoef*(hh-ll))
  return out/(1-eta)
 clip=F(0); last=F(0)
 for l,h in zip(bins,bins[1:]):
  val=max(last,max(sup_poly([scale(w,-1) for w in vm(A0,D0,t+h)],-F(1,2),F(3,2),64) for t in [1+zl,1+zh]))
  clip+=(val-last)*tw(l,h)/(h-l);last=val
 ac0=ambient*excess
 assert direct_raw is not None
 ac=direct_raw+clip # uniform expected raw method
 rc=max(F(0),R5-5)*eta+R0*oth+F(10**6,E**3)
 common=rc+ac
 global losses
 losses.append(tuple(map(float,(ac0+active+rc,ac+active+rc,ac0,raw*excess,clip,active,rc))))
 return common+active,common+baseline

def whole_raw_slope(A,B,T,H,ql,qh,zl):
 # Algebraic cancellation for the expectation of the *unclipped* score survives
 # on every actual tall a. The clipping remainder is paid separately.
 C=vm(A,T); D=B[:]
 for c,h in H:
  C=vm(C,h,-c); D=vm(D,h)
 y0=ql/4-F(3,8)-F('1.82')
 y1=qh/4-F(3,8)-(1+zl)
 V=F(0)
 for a in [1+zl,F('1.82')]:
  M=vm(C,D,a)
  path=[D[0]]+[add(D[k],mul(M[k],(0,-j*pi0))) for k,j in enumerate(J,1)]
  V=max(V,sup_poly(path,y0+F(1,2),y1+F(1,2),70))
 return V

def true_raw_integral(A,B,T,H,ql,qh,zl,zh):
 # First count distinct actual below-4m base parents. All are low elements.
 E=(5*10**10); eta=F('.0003385'); c4=F(211475,10**8); c3=F(271442,10**9)
 g=F(4,3)*F('4.82')*c4; al=eta+g+F(1,E**3)
 base=5-qh; lengths=[((j-3)*qh+16-5*j-j*zh)/3 for j in range(4)]
 ideal=sum(max(base,l) for l in lengths)
 debit=4*eta+sum(l>base for l in lengths[1:])*g+F(20,E**3)
 shelf=qh-ideal+debit
 assert 0<shelf<qh and base>0
 # Actual rank-three B + cheap A is literally in [4m,c).
 acoef=c3*cubU(shelf**4)
 def tw(l,h):
  u=max(F(0),min(h,al)-l)
  lo=max(F(0),l-al); hi=max(F(0),h-al)
  val=g*u
  if hi>lo:
   L0=max(F(0),cubU(lo**2)-F(1,10**8));U0=cubU(hi**2)
   val+=min(g*(hi-lo),F(3,2)*acoef*(U0-L0))
  return val/(1-eta)
 C=vm(A,T); D=B[:]
 for c,f in H:C=vm(C,f,-c);D=vm(D,f)
 def cp(a):
  M=vm(C,D,a)
  return [D[0]]+[add(D[k],mul(M[k],(0,-j*pi0))) for k,j in enumerate(J,1)]
 ans=F(0); old=F(0)
 for x,y in cells(F(0),qh-4-zl,12):
  l=1+zl+x;h=min(qh-3,1+zh+y)
  if l>=h:continue
  d0,d1=cp(l),cp(h)
  K=sum((U*j)**2*max(n1(d0[k]),n1(d1[k])) for k,j in enumerate(J,1))
  Ka=K+2*sum((U*j)**2*n1(D[k]) for k,j in enumerate(J,1))
  Kq=K/16
  na,nq=20,4
  m=max(ev(cp(a),q/4-F(3,8)-a) for a in grid(l,h,na) for q in grid(ql,qh,nq))
  slope=max(F(0),m+Ka*((h-l)/na)**2/8+Kq*((qh-ql)/nq)**2/8+ERR)
  ans+=slope*tw(x,y);old+=tw(x,y)
 print('true shelf raw integral',float(shelf),float(ans),float(old),flush=True)
 return ans



def gated(q,z):return (z<=F('.36') if q<=F('4.8') else z<=F('.35'))

losses=[]
def verify(args,rcheck,Tcheck,outer,shape,gamma,wind,Pwin,dat,nq=18,nz=24,centered=False):
 ql,qh,zl,zh=map(F,args)
 gamma,wind,Pwin=map(F,(gamma,wind,Pwin))
 param=cond(qh,zl,zh,centered=centered,QL=ql)
 if param is None:
  print("contour impossible before reciprocal projection",args,flush=True)
  return True
 r,T,H=param
 Rlower=r
 assert R0<=r<RH and TL<T<=T0
 print('actual widened contour enclosure',args,r,T,flush=True)
 p1,amax=first_region(r,T,outer)
 p3=lshape(r,RH,T,shape)
 W=[p1,p3]
 assert all(sum(map(abs,v))<4 for shell in W for v in shell)
 if wind:
  assert Pwin*(2-(U*(qh-4)/6)**2/2)>=1+amax
 All=[vector([F(w,10**7) for w in dat[i:i+5]]) for i in range(0,30,5)]
 A,B,Tg,*H=All
 cert=[]
 for X in [Tg]+H:
  c=posall(X,-F(1,2),F(1,2),W,n=475)
  shift=max(F(0),F(1,10**8)-c)
  if shift:X[0]=add(X[0],(shift,0))
  cert.append(c+shift)
 assert n1(Tg[0])+max(map(n1,W[0]))*n1(Tg[1])+max(map(n1,W[1]))*n1(Tg[2])<24
 direct_raw=true_raw_integral(A,B,Tg,list(zip(CUT,H)),ql,qh,zl,zh)
 raw=whole_raw_slope(A,B,Tg,list(zip(CUT,H)),ql,qh,zl)
 MEPS=max(hard_budget(rr(A,r),rr(B,r),rr(Tg,r),[(c,rr(h,r)) for c,h in zip(CUT,H)],ql,qh,zl,zh,raw,Rlower,direct_raw)[0] for r in product(*W))
 hl=min(cert)
 assert hl>0
 al=F(20);ds=F(0);dt=F(0)
 for l,h,tt in [(F(0),F(1),0),(F(1),1+zh,1)]:
  cp=[l]+[c for c in CUT if l<c<h]+[h]
  for a,b in zip(cp,cp[1:]):
   C=vm(A,Tg,tt);D=B[:]
   for c,f0 in zip(CUT,H):
    if a>=c:C=vm(C,f0,-c);D=vm(D,f0)
   for x in [a,b]:al=min(al,posall(vm(C,D,x),F(-1),F(1),W,n=590))
   if tt and wind:
    C[0]=add(C[0],(-wind*Pwin,0));D[0]=add(D[0],(wind*Pwin,0))
   sd=ambient(C,D,ql/4-F(3,8),qh/4-F(3,8),a,b,na=360,nq=9)
   if tt:dt=max(dt,sd-(2+gamma))
   else:ds=max(ds,sd-1)
 shift0=max(F(0),F(1,10**8)-al)
 if shift0:A[0]=add(A[0],(shift0,0))
 MEPS+=4*shift0*F(3385,10**7)
 al+=shift0;ds+=shift0;dt+=shift0
 assert gamma+dt>=ds and al>0
 k0=F('4.165864')
 assert RH*k0**4<256
 m=F(20); coarse=F(20); checks=0
 for q0,q1 in cells(ql,qh,nq):
  qm=(q0+q1)/2
  for z0,z1 in cells(zl,zh,nz):
   if z1<(q0-4)/3:continue
   z0=max(z0,(q0-4)/3)
   ll=[z0]+[max(F(0),(q0-4-k*z1)/3) for k in range(1,4)]
   for q in [q0,q1]:
    w=(qm-4)**2/6+(q-qm)*(qm-4)/3
    coarse=min(coarse,acceptance(All,q,qm,ll,W)-MEPS-(1+ds)*(q+hscope(qh))-(gamma+dt-ds)*(q+hscope(qh)-GAM*k0)+wind*w)
    _,center,pay=slot_cell(q0,q1,z0,z1,Tg,W)
    for z in [z0,z1]:
     m=min(m,acceptance(All,q,qm,center,W,z)-MEPS-(1+ds)*(q+hscope(qh))-(gamma+dt-ds)*(q+hscope(qh)-GAM*k0)+wind*w-pay)
     checks+=1
 print("exact coupled-qz",args,checks,'loss',float(MEPS),'coarse',float(coarse),[float(v) for v in (r,T,hl,al,ds,dt,m)],flush=True)
 return m>0

DATA=[
[["4.75","4.8",".303",".324"],".84455","1.043142",["1.125","1.254",".085"],["2.669","-1.898",".384","2.826","-1.744","3.137","-1.436","5.422","-3.716"],"4.5141702","0",".987",[8987060,-645677,582142,3085791,3461872,-2298646,4731673,-2164949,-7976951,-4202602,17796416,13898392,-2477563,3537156,16502921,45235385,-35603091,1256575,7449665,-7472572,60000000,-9434780,-25638011,24336834,6853772,6000,0,0,0,0]],
[["4.75","4.8",".324",".342"],".83558","1.04593",["1.122","1.264",".092"],["2.724","-1.889",".415","2.895","-1.723","3.231","-1.389","5.539","-3.691"],"6.0729275","0",".988",[7177479,-268456,233596,1106589,3266104,-364051,3501701,-1216871,-6455698,-4546103,24648096,18119326,183219,6988256,21137630,60000000,-44420617,657333,10972273,-11112317,60000000,10646246,-37028266,11594800,8312817,6000,0,0,0,0]],
[["4.75","4.8",".342",".36"],".82685","1.04868",["1.118","1.274",".099"],["2.781","-1.881",".448","2.966","-1.702","3.33","-1.342","5.662","-3.667"],"6.6327061","0",".990",[6694285,0,-77997,0,3376421,42618,3066210,-766848,-4513051,-5195843,36100698,12874111,5522624,5325568,22977210,60000000,-41722439,288935,10825477,-12137849,60000000,35751796,-48240055,583716,14145739,6000,0,0,0,0]],
[["4.8","4.82",".294",".315"],".8447","1.043095",["1.125","1.254",".085"],["2.668","-1.898",".383","2.825","-1.745","3.135","-1.437","5.42","-3.716"],"3.8530655","0",".989",[9766313,-746714,708397,3833891,3541566,-3138520,5212448,-2552597,-8269295,-4046529,15090762,11315977,-3113021,1785930,13850748,35875364,-28944873,898518,6056486,-5343290,60000000,-15821609,-17375555,35558994,9920019,6000,0,0,0,0]],
[["4.8","4.82",".315",".332"],".83616","1.045749",["1.122","1.263",".091"],["2.72","-1.89",".413","2.89","-1.725","3.225","-1.392","5.531","-3.693"],"5.481886","0",".990",[7677056,-381395,692445,1914559,3138984,-690534,3691775,-1926393,-7517891,-3907300,20365606,16185926,-1421991,5418329,18369870,53353430,-40380277,220383,10477234,-9258052,60000000,868898,-27810521,27926444,14559679,6000,0,0,0,0]],
[["4.8","4.82",".332",".35"],".82712","1.048594",["1.118","1.273",".099"],["2.779","-1.881",".447","2.964","-1.703","3.327","-1.343","5.658","-3.668"],"6.3421991","0",".992",[6233720,-77926,409026,321216,2991720,908924,2838971,-1223234,-6081470,-4120908,31150357,12985020,2978181,4756745,21300490,60000000,-43960169,-252845,12153685,-10621745,60000000,25276293,-41327132,12494343,18051080,6000,0,0,0,0]]
]

# The original corner controls have precisely one genuine finite certificate gap.
# Keep its union of two closed z halves; all other row domains are unchanged.

# Cover all six old rectangles; split the only two wide contour failures.
slices={0:[(".303",".3135"),(".3135",".324")],3:[(".294",".3045"),(".3045",".315")]}
for i,row in enumerate(DATA):
 if i in slices:
  for zl,zh in slices[i]:
   box=row[:];box[0]=[row[0][0],row[0][1],zl,zh]
   ok=verify(*box,centered=True)
   print("E50_EARLY_CONDITIONAL",i,box[0],ok,flush=True)
   assert ok
 else:
  ok=verify(*row,centered=True)
  print("E50_EARLY_CONDITIONAL",i,row[0],ok,flush=True)
  assert ok

