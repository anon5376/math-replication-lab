
from fractions import Fraction as F
E=5*10**7; Q=F("4.63"); G=F(251,250)
B=F(".011892072"); C=F(".002714418"); J=F(".109050774"); eta=F(".001355")
m0=F(E**3,15); m4=F(E**4,100); Pi=F(355,113); Pl=F(333,106)
assert E*B**4>=1 and E*C**3>1 and E*J**8>=1
other=6*Q/E+B*B
assert 5*(1-other)>Q and (Q/5)**5*120<4**4
p=F(".4364"); assert other+4*J<p
def a5(p):return ((Q-4*(1-p))/5)**5*120/(24*(1-p))
for v,p1 in [(".68079",".008239"),(".11990",".001569"),(".11371",".001496")]:
    k=F(v); p1=F(p1)
    assert a5(p)<k**4 and other+k*B<p1
    p=p1
assert ((4*(1-p)/Q)*(1-F(1,E)))**4/24>F(".01")
assert a5(p)<F(".11365")**4
alpha=(6*Q+100)/E
assert alpha+F(".11365")*B<eta

rem=eta/(1-eta); mesh=4*Pi/m4/(1-eta)
rel=F(".00165"); rel2=rem+mesh
assert (rel-mesh)**2>rem**2*(1+(2/Pl)**2)
assert rel>rem*(1+2/(3*Pl))+mesh
assert F(".875")*rel<F(".001444") and F(".875")*rel2<F(".001188")
r=F(".95")
assert F(".478")**4>1-r+rel
assert r*F(7,11)-(1-r+rel)>((1+F(".478"))/2)**2
assert (4*G*(1-eta))**4>r*F("4.06")**4

lam=F(".90"); eSmall=F(".000030")
# m>=.01 e^4, N>=(1-eta)m, and d|\partial F|>=4N.
# Ranks at most two have cardinality <= e(e+1)/2.
assert (1+F(1,E))/2*B**3<eSmall*lam*4*(1-eta)/100
assert lam*B<F(".011")
assert Q/(1-eta)<5
T=F("1.04930")
assert (G/T)**4>F(".835")

def cbrt(x,G=10**9):
    lo,hi=0,128*G
    assert x>0 and F(hi,G)**3>x
    while hi-lo>1:
        y=(lo+hi)//2
        if F(y,G)**3>=x:hi=y
        else:lo=y
    return F(hi,G)

# The entire lower interval is the already verified all-rank strip at this E.
from functools import lru_cache
Q0=F("4.61"); Split=Q0
Tw=F("1.07430"); R=F(".762"); NU=F("4.45")
assert (G/Tw)**4>R
qmesh=F(2,m4); amesh=F(10,m4)
def shelf0(d):
    return 5*d-min(d,F(1,3))+4*alpha+eta+amesh
def chi0(q,S,nu):
    return min(q*B/lam**3,S**4*B/(lam*(1-eSmall)*nu)**3)
def deep0(z,g,S):
    h=z-eta-g-qmesh
    return g if h<=0 else min(g,C*cbrt(S**4/h))
weak=[]
for i in range(4610,4630):
    q,qh=F(i,1000),F(i+1,1000)
    D=qh-4;b=(q-4)/3;gam=lam*qh*B
    S=shelf0(D)
    loss=chi0(qh,S,F("4.06"))+gam+deep0(b,gam,S)+3*alpha+eta+amesh
    t=((qh+8)/3+loss)/(4*(1-alpha))
    assert t<Tw
    weak.append((loss,t,q,qh,F(2)*(q-4)/3-loss))
rw=F(".9694")
RH=F(".883")
assert rw**4>RH
assert 4*G*(1-alpha)/rw+min(q[4] for q in weak if q[2]>=Split)>NU
print('true weak scalar loss, t, q interval',list(map(float,max(weak))),flush=True)

# Actual y/Y interval quotas. For k=4 a cap on the width is independent
# of where the true y interval starts; for k<4 use only the true lower bound.
def bm(p,k):
    if k==4:return p**4
    if k==3:return p**3*(4-3*p)
    if k==2:return p*p*(6-8*p+3*p*p)
    return 1-(1-p)**4
@lru_cache(None)
def pcap(d,a,w=None,rr=R):
    upper=F(1)
    for k in (4,3,2,1):
        off=max(F(0),1-max(F(0),k*a-d))
        if k==4 and w is not None:off=min(off,4*w)
        cap=1-rr+rr*min(F(1),(off+qmesh)/(1-eta))
        if bm(upper,k)<=cap:continue
        lower=F(0)
        for _ in range(18):
            pt=(upper+lower)/2
            if bm(pt,k)>cap:upper=pt
            else:lower=pt
    return upper


def cut(d,z):return (max(F(0),(d-z)/3),max(F(0),(d-2*z)/3))
from math import factorial
pi=F(3141592653589793238,10**18)
def arct(a):
    return sum((-1)**k*F(1,a**(2*k+1)*(2*k+1)) for k in range(28))
assert abs(pi-16*arct(5)+4*arct(239))+F(16,5**57*57)+F(4,239**57*57)<F(1,10**18)
eT=F(1,10**9)
@lru_cache(None)
def trig(cen,u):
    x=pi*((2*(u-cen)+1)%2-1)
    assert abs(x)<4 and F(4)**44/factorial(44)<F(1,10**20)
    si=sum((-1)**k*x**(2*k+1)/factorial(2*k+1) for k in range(22))
    co=sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(22))
    return F(round(si*10**12),10**12),F(round(co*10**12),10**12)
@lru_cache(None)
def integral(cen,l):
    assert 0<=l<=Q-4
    return l+(trig(cen,l)[0]-trig(cen,F(0))[0])/(2*pi)-eT
@lru_cache(None)
def top(cen,l,h):
    assert l<=h and 0<=l<=h<=Q-4 and max(abs(l-cen),abs(h-cen))<F(1,2)
    if l<=cen<=h:return F(2)
    return min(F(2),1+max(trig(cen,l)[1],trig(cen,h)[1])+eT)
@lru_cache(None)
def bottom(cen,v):
    if v+cen>=F(1,2):return F(0)
    return max(F(0),1+trig(cen,-v)[1]-eT)

# Coupled same-density even root. The lower t for a given live rho is
# max(T,G*rho^(-1/4)), before the comparison optimizes over rho.
rs=(G/T)**4; Tg=F("1.076")
def rz(r,t,x):
    return x**4-r*(t-1)-(1-r*t)*x-rel
D2=F(".580")
assert R<rs<RH and R*Tg**4>G**4 and Tw<Tg
assert rz(rs,T,D2)>0 and rz(RH,T,F(1,2))<0
assert R>rel and Tg-1-Tg/2<0
q0=4*F(1,2)**3-1+R*T
assert q0>0
der=RH*F(1,2)/q0
budget=Q-4*(1-alpha)*T
assert budget*der<4*(1-alpha)
# On the shadow-saturated branch t=G*rho^(-1/4), x' is negative,
# and |x'|<=1/q0. The entire height product instead increases to rs.
assert F(3,4)*Tg/2<1 and budget/q0<(1-alpha)*T/rs*F(3,2)
# Minimize the analogous lower absolute budget on the same shadow-saturated
# curve. This derivative uses a capped valid H lower, never its unproved upper.
HCAP=F(3,4)
assert 4*(1-alpha)>HCAP*der/F(9,4)
assert (1-alpha)*T/rs>HCAP/(q0*F(9,4))
NU2=F("4.600")
assert NU<NU2 and HCAP>(NU2-4*(1-alpha)*T)*(1+D2)
def powerceil(x,k,n=26):
    a,b=F(0),F(2)
    assert 0<=x<=2**k
    for _ in range(n):
        mid=(a+b)/2
        if mid**k>=x:b=mid
        else:a=mid
    return b

@lru_cache(None)
def band_control(l,h):
    r=max(l,min(h,rs))
    low=max(T,powerceil(G**4/r,4)-F(2,2**26))
    a,b=F(0),F(1)
    for _ in range(26):
        q=(a+b)/2
        if rz(r,low,q)>0:b=q
        else:a=q
    return low,b

def union_mass(dl,dh,vl,vh,zl,rr):
    # If all four labels lie in one prefix's two distinct charge windows,
    # the accepted offset lies in one of five real slabs. No independent slots.
    pieces=[]
    for j in range(5):
        lo=min((d+8*vl)/3+j*(1-d) for d in (dl,dh))
        hi=max((d+12*vh-4*zl)/3+j*(1-d) for d in (dl,dh))
        lo,hi=max(F(0),lo),min(F(1),hi)
        if lo<=hi:pieces.append((lo,hi))
    e=F(0);last=F(0)
    for lo,hi in sorted(pieces):
        if hi>=last:e+=hi-max(lo,last);last=hi
    cap=1-rr+rr*min(F(1),(e+len(pieces)*qmesh)/(1-eta))
    return min(F(1),powerceil(cap,4))

def collision_cost(ql,qh,zl,zh,cen,nu,rr,gamma,sl,sh,firstmax):
    # One shared count ledger for the two physically translated windows.
    dl,dh=ql-4,qh-4
    assert sh<1-dh
    S0=shelf0(dh)
    Sb=S0-max(F(0),sl-eta-amesh)
    coeff=B/(lam*(1-eSmall)*nu)**3
    K=firstmax*4*coeff*S0**3
    f2=top(cen,F(0),sh)
    pay=F(0)
    for j in range(48):
        vl=zl+(dh-zl)*j/48; vh=zl+(dh-zl)*(j+1)/48
        a=(dl+2*vl)/3;w=max(F(0),(vh-zl)/3)
        pp=pcap(dh,a,w,rr)
        # Direct minimum for y in the shelf-shifted interval.
        bb=min((d+2*vl)/3+1-d for d in (dl,dh))
        qq=pcap(dh,bb,w,rr)
        total=union_mass(dl,dh,vl,vh,zl,rr)
        if K<=f2:
            p=min(pp,total);q=min(qq,total-p)
        else:
            q=min(qq,total);p=min(pp,total-q)
        credit=bottom(cen,vh)*(1-pcap(dh,vl,None,rr))
        pay=max(pay,f2*p+K*q-credit)
    return firstmax*coeff*Sb**4+gamma*pay

def weighted(ql,qh,zl,zh,cen,absolute,small,rr=R,rhi=RH,use_joint=True):
    dl,dh=ql-4,qh-4
    zl=max(zl,dl/3);zh=min(zh,dh)
    if zl>zh:return None
    b=dl/3
    sl,tl=cut(dl,zh);sh,th=cut(dh,zl)
    def cap(d,a,w=None):return pcap(d,a,w,rr)
    mandatory=integral(cen,zl)+integral(cen,sl)+integral(cen,tl)
    gamma=lam*qh*B
    S=shelf0(dh)
    if sl>0:
        ph=cap(dh,zl+5-qh)
        S-=max(F(0),sl-gamma*ph-eta-amesh)
    nu=NU if absolute else NU2
    firstmax=top(cen,b,zh)
    chi=min(chi0(qh,S,nu),max(F(0),zh-b)+qmesh)*firstmax
    H=mandatory-chi-6*alpha-amesh
    if zh>5-qh:H-=2*eta
    if absolute:
        target=(NU2-4*(1-alpha)*T)*(1+D2)
    else:
        t0,x=band_control(rr,rhi)
        target=(qh-4*(1-alpha)*t0)*(1+x)
    if sh>0:
        pa=cap(dh,max(zl,min(b+2*zl/3,dl-sh-th)),sh)
        pb=cap(dh,max(zl,b+zl/3),th) if th>0 else F(0)
        p1=max(pa,pb)
        f1=top(cen,F(0),sh);f2=top(cen,F(0),th)
        early=max(F(0),f1*p1-bottom(cen,min(dh,2*zh))*(1-cap(dh,zl)))
        pay=gamma*early
        if th>0:
            dd=deep0(zl,gamma,S)
            p2=cap(dh,max(2*zl,b+4*zl/3),th)
            d1=min(p1,cap(dh,2*zl,sh))
            late=max(F(0),f1*d1+f2*p2-bottom(cen,dh)*(1-cap(dh,2*zl)))
            dp=max(F(0),f1*d1-bottom(cen,dh)*(1-cap(dh,2*zl)))
            separate=dd*max(F(0),dp-early)+min(dd*f2*p2,integral(cen,th)+2*eT+2*qmesh)
            pay+=min(separate,dd*max(F(0),late-early))
        if H-pay<=target+F(".00003"):
            exc=F(0)
            for j in range(48):
                vl=zl+(dh-zl)*j/48;vh=zl+(dh-zl)*(j+1)/48
                w=max(F(0),(vh-zl)/3)
                p=cap(dh,(dl+2*vl)/3,w)
                ee=f1*p-bottom(cen,vh)*(1-cap(dh,vl))
                exc=max(exc,ee)
            pay=min(pay,integral(cen,tl)+gamma*exc)
            if use_joint:
                linked=collision_cost(ql,qh,zl,zh,cen,nu,rr,gamma,sl,sh,firstmax)
                pay=min(pay,integral(cen,tl)+linked-chi)
        H-=pay
    if absolute:H=min(H,HCAP)
    return H-target

def verify(absolute,l,r,qa=Q0,qb=Q,use_joint=True):
    jobs=[(qa,qb,(qa-4)/3,F(".41"),0,F(".125")),
          (qa,qb,F(".41"),qb-4,0,F(".24"))]
    l0,r0=l,r
    n=dep=0;mn=F(1); near=None
    while jobs:
        a,b,l,h,k,cen=jobs.pop()
        n+=1;dep=max(dep,k)
        g=weighted(a,b,l,h,cen,absolute,False,l0,r0,use_joint)
        if g is None:continue
        if g>F(".00002"):
            if g<mn:mn=g;near=(a,b,l,h)
            continue
        if k>=32:raise ValueError('unresolved',list(map(float,(a,b,l,h,g))))
        if 2*(b-a)>=h-l:
            mid=(a+b)/2;jobs.extend([(a,mid,l,h,k+1,cen),(mid,b,l,h,k+1,cen)])
        else:
            mid=(l+h)/2;jobs.extend([(a,b,l,mid,k+1,cen),(a,b,mid,h,k+1,cen)])
    print('weighted parent-sharing',absolute,l0,r0,n,dep,'min gap',float(mn), 'chart',list(map(float,near)),flush=True)
BANDS=[R,F('.800'),F('.815'),F('.827'),F('.834'),F('.839'),F('.848'),F('.861'),RH]
verify(True,R,RH)
for ll,rr in zip(BANDS,BANDS[1:]):verify(False,ll,rr)

