from fractions import Fraction as F
from functools import lru_cache
from math import factorial,isqrt
import sys
PL,PU=F(333,106),F(355,113)
ZE,ONE=F(0),F(1)
ERR1=F(".000243")
ETA,GRID=F(".000170"),F(1,10**14)
ERR2=ETA/(1-ETA)+GRID
D=tuple(map(F,["0",".125",".20",".25",".275",".30",".35",".40"]))
@lru_cache(None)
def trig(theta,cos,k):
    # |theta|<=3, alternating tails decrease beyond the 2nd term.
    theta=abs(theta)
    assert theta<=3
    return sum(((-1)**j*theta**(2*j+int(not cos))/factorial(2*j+int(not cos)) for j in range(k+1)),F(0))
def cmax(a,b):
    return ONE if a<=0<=b else min(ONE,trig(min(abs(a),abs(b)),True,10))
def cmaxabs(a,b):
    assert max(abs(a),abs(b))<PU/2
    return cmax(a,b)
def smin(a,b):
    assert 0<=a<=b<PL
    return min(trig(a,False,9),trig(b,False,9))
def smax(a,b):
    assert 0<=a<=b<PL
    return ONE if a<=PU/2 and b>=PL/2 else min(ONE,max(trig(a,False,10),trig(b,False,10)))
def sabsmax(a,b):
    assert a<=b and max(abs(a),abs(b))<PL/2
    return trig(max(abs(a),abs(b)),False,10)
def sabsmin(a,b):
    assert max(abs(a),abs(b))<PL/2
    return ZE if a<=0<=b else max(ZE,trig(min(abs(a),abs(b)),False,9))
@lru_cache(None)
def up_sqrt(a):
    M=10**10
    assert a>=0
    u=isqrt(a.numerator*M*M//a.denominator)
    return F(u+1,M)
def abs_cos(l,h):
    q=max(abs(l),abs(h))
    assert q<3
    return max(cmax(l,h),-trig(q,True,9))
def abs_sin(l,h):
    q=max(abs(l),abs(h));p=F(0) if l<=0<=h else min(abs(l),abs(h))
    assert q<3
    return smax(p,q)
DIR=list(map(F,["0",".25",".4",".5",".55",".60",".65",".70",".75",".8",".85",".9",".95","1.0"]))
GAM=list(map(F,["0",".05",".10",".125",".15",".20",".25"]))
def check(r,h,T,A,H,x0,l0,l1,Pmin=F(0),Zmin=F(".330"),sgn=1):
    assert F(".815")<=r<=h<=F(".884") and F("1.05035")<=T<=F("1.080600")
    assert F(".538")<=x0 and 0<r*T<=h*T<1
    assert 4*x0**3>1-r*T and (1-x0)*T+ERR2<1
    assert (1-r*T)*F(".615")+r*(T-1)+r*ERR2<F(".615")**4 and (1+F(".615"))/2<F(".9")**2
    assert 0<A<1 and 0<H<=F(".091")
    assert F("1.080600")*(1-F(".538"))<1
    a_up,c_up=1-r*T,h*(T-1)
    # Q1 is the positive first semicircle reference coefficient.
    qlo,qhi=2*r/PU,2*h/PL
    # Physical empty arc: labels in here are absent from every accepted
    # quartet. Removing them rescales rho with the very same shadow and W.
    K=F("-1.396");DEL=F(".427")
    assert PU*F(".30625") < -(K+DEL)
    assert PU*(1+F(".725")-F(".30625"))-2*PL < K-DEL
    # Same accepted support and t'<=T permit the independently proved .881.
    hi,lo=20000,0
    assert F(1-hi*F(1,10**6))**4<r/F(".881")
    while hi-lo>1:
        mid=(hi+lo)//2
        if F(1-mid*F(1,10**6))**4<r/F(".881"):hi=mid
        else:lo=mid
    dead=F(hi,10**6)
    c_lo=trig(DEL,True,9);c_hi=trig(DEL,True,10)
    # On the empty arc, (C-cos(theta-K))*(1-cos theta) is
    # bounded below by minus the following single actual dead cost.
    debit=dead*(1-c_lo)*(1-trig(abs(K)+DEL,True,9))
    assert F(".315")<=Zmin<=F(".375")
    yt0=PL*((F(".720")+2*Zmin)/3-F(".30625"))
    yt1=PU*(F(".725")+(F(".725")-Zmin)/3-F(".305"))
    assert 0<yt0<=yt1<PL and 0<yt0-K<3 and yt0+yt1-2*K<2*PL
    prof=[]
    for gam in GAM:
        assert gam<yt0 and max(abs(K-DEL-gam),abs(K+DEL-gam))<3
        m0=Pmin*(c_lo-trig(yt0-K,True,10))*(1-trig(yt0-gam,True,10))
        debt=dead*(1-c_lo)*(1-trig(DEL+abs(K-gam),True,9))
        prof.append((gam,m0,debt))
    todo=[(x0,F(".615"),l0,l1,-H,H,0)]; n=0;dep=0;pr=[0,0,0,0,0]
    while todo:
        x,y,l,k,f,g,j=todo.pop();n+=1;dep=max(dep,j)
        sigma=(1-r*T)*x+r*(T-1)+r*ERR2-x**4
        if sigma<0:pr[0]+=1;continue
        align=cmax(l-2*g,k-2*f)
        V=min(F(".9")**2,(1-x*x)/(2*(1-y*align)))
        if V<A*A:pr[1]+=1;continue
        # The other first equality is still the same B and C, not a new error budget.
        rcap=up_sqrt(V)
        first_rad=c_up+a_up*rcap+ERR1
        amin=max(ZE,qlo*trig(4*max(abs(f),abs(g)),True,9)-V*V)
        bmin=qlo*sabsmin(4*f,4*g)
        if amin*amin+bmin*bmin>first_rad*first_rad:pr[2]+=1;continue
        # Project the first disk into the actual root angle to strengthen
        # its absolute lower. The resulting real score has a negative a1
        # coefficient, so this is a common-law upper, not separate maxima.
        low4=qlo*trig(4*max(abs(f),abs(g)),True,9)-up_sqrt(first_rad*first_rad-bmin*bmin)
        for dd in DIR:
            aa0,aa1=dd+f+3*l/2,dd+g+3*k/2
            cc0,cc1=dd+2*l,dd+2*k
            const=a_up*rcap*abs_cos(aa0,aa1)+c_up*abs_cos(cc0,cc1)
            err=up_sqrt(sigma*(V*a_up/x*abs_sin(aa0,aa1)**2+c_up*abs_sin(cc0,cc1)**2)/2)
            rad=cmax(dd+4*f,dd+4*g)
            assert rad>0
            val=(qlo*trig(dd,True,9)-const-err-ERR1)/rad
            low4=max(low4,val)
        if low4>V*V:pr[2]+=1;continue
        af,bf=(f,g) if sgn>0 else (-g,-f)
        lf,hf=(l,k) if sgn>0 else (-k,-l)
        found=False
        for gam,m0,debt in prof:
            plow=trig(max(abs(af-K),abs(bf-K)),True,9)+c_lo*trig(max(abs(af-gam),abs(bf-gam)),True,9)
            assert plow>0
            b0=max(cmax(lf-K-gam,hf-K-gam),-1)
            smul=b0*(y if b0>=0 else x)
            lim=c_hi+debt+(smul+trig(K-gam,True,10))/2-m0
            if lim<0 or (lim/plow)<A or (lim/plow)**4<low4:
                pr[4]+=1;found=True;break
        if found:continue
        for d in D:
            v0,v1=f+3*l/2+d,g+3*k/2+d
            w0,w1=3*l/2+d-3*g,3*k/2+d-3*f
            if w0<0 or v0<0:continue
            z0,z1=l/2-g-d,k/2-f-d
            L=qlo*smin(v0,v1)-V*V*smax(w0,w1)-ERR1
            U=a_up*rcap*sabsmax(d,d)+c_up*sabsmax(z0,z1)
            W=sigma*(V*a_up/x*cmaxabs(d,d)**2+c_up*cmaxabs(z0,z1)**2)/2
            if L>U and (L-U)**2>W:pr[3]+=1;break
        else:
            if j>=31:
                print("joint-even residual",r,h,T,x0,l0,l1,list(map(float,(x,y,l,k,f,g))),flush=True)
                return False,n,dep,tuple(pr)
            lengths=(4*(y-x),k-l,2*(g-f));m=max(range(3),key=lengths.__getitem__)
            if m==0:
                z=(x+y)/2;todo.extend([(x,z,l,k,f,g,j+1),(z,y,l,k,f,g,j+1)])
            elif m==1:
                z=(l+k)/2;todo.extend([(x,y,l,z,f,g,j+1),(x,y,z,k,f,g,j+1)])
            else:
                z=(f+g)/2;todo.extend([(x,y,l,k,f,z,j+1),(x,y,l,k,z,g,j+1)])
    print("matched rejection pencil",r,h,T,x0,l0,l1,n,dep,pr,flush=True)
    return True,n,dep,tuple(pr)

T=F("1.080600")
from functools import lru_cache
def grid(x,p=10**6):
 return F(x,p)
@lru_cache(None)
def principal(R):
    m0=F(".01")*(5*10**7)**4
    assert F(10)/m0<GRID
    assert (ERR1-GRID)**2>(F(".884")*ETA/(1-ETA))**2*(1+(2/PL)**2)
    B=1-R*T; C=R*(T-1)
    assert R*T<1
    assert 2*R/PU>C+B+ERR1
    al,ah=0,10**6
    while ah-al>1:
        m=(al+ah)//2; v=grid(m)
        if v**4+B*v+C+ERR1<2*R/PU:al=m
        else:ah=m
    A=grid(al)
    assert (1-A)*T<1+2/PU
    xl,xh=0,10**6
    while xh-xl>1:
        m=(xl+xh)//2;v=grid(m)
        if v**4>B*v+C+R*ERR2:xh=m
        else:xl=m
    X=grid(xh)
    assert 4*X**3>B and (1-X)*T+ERR2<1
    M=up_sqrt((1+X)/2)
    j,k=0,250000
    level=(B*M+C+ERR1)/(2*R/PU)
    assert 1-F(1,6)>level
    while k-j>1:
        m=(j+k)//2; v=grid(m)
        if 4*v-(4*v)**3/6>level:k=m
        else:j=m
    phi=grid(k)
    assert 0<phi<F(".088")
    # All four candidate fourth-axis cones are unwrapped on the actual real support.
    a0,a1=F(".305"),F(".30625")
    D1=F(".725")
    assert 2-2*a1>F(1,2) and 3*(a0+F(1,2))>1+D1 and 0<D1-a1<F(1,2)
    sine=-F(1,4)*(3*trig(PU*a1,False,10)+(1-trig(PU*(D1-a1),True,9))/PL/(1-ETA)+GRID)
    fc=PU/8+(PU*a1)**3/6
    m=A*trig(phi,True,9)
    assert -1+R*(1+sine)>-m and 1-R+R*fc<m and -1+R/2>-m
    # No conjugation or root rotation of primitive support is necessary.
    print("true physical first-axis cone",R,float(A),float(phi),float(X),flush=True)
    return A,phi
def raw_even(r,x0):
    A,Phi=principal(r)
    x0=F(x0); AA=min(A,F(".8027"))
    assert x0*x0>2*AA*AA-1
    K=(x0*x0+2*AA*AA-1)/(2*AA*AA*x0)
    assert trig(F(1),True,10)<K
    a,b=0,1000000
    while b-a>1:
        n=(b+a)//2;r=grid(n)
        if trig(r,True,10)<K:b=n
        else:a=n
    ret=grid(b)+2*Phi
    assert ret<F(".91")
    return A,Phi,ret
bands=[tuple(map(F,v)) for v in [
(".815",".819",".648",".628"),(".819",".825",".635",".612"),(".825",".829",".619",".598"),
(".829",".834",".609",".588"),(".834",".835",".591",".570"),(".835",".837",".587",".565"),
(".837",".839",".576",".553"),(".839",".843",".574",".551"),(".843",".850",".557",".534"),
(".850",".856",".536",".512"),(".856",".862",".532",".510"),(".862",".869",".528",".506"),(".869",".877",".523",".500")]]
assert all(bands[i][1]==bands[i+1][0] for i in range(len(bands)-1))
peak=[tuple(map(F,v)) for v in [
(".829",".834",".575",".566"),(".834",".835",".575",".553"),(".835",".837",".575",".546"),
(".837",".839",".575",".530"),(".839",".843",".575",".529"),(".843",".850",".575",".516"),
(".832",".834",".572",".560"),(".834",".835",".572",".553"),(".835",".837",".572",".546")]]

records=[
    (".30",".330","1",".465",".555","1.080600",".837,.839"),
    (".30",".340","1",".460",".555","1.080600",".832,.834,.835,.837,.839,.843"),
    (".30",".330","1",".435",".555","1.052",".837,.839,.843"),
    ("0",".315","1",".470",".555","1.052",".837,.839,.843"),
    ("0",".315","1",".515",".555","1.080600",".835,.837"),
    ("0",".315","1",".490",".575","1.080600",".835,.837"),
    (".25",".330","1",".465",".555","1.080600",".837,.839,.843"),
    (".30",".325","1",".460",".555","1.080600",".834,.835,.837,.839,.843"),
    (".23",".340","1",".475",".555","1.080600",".832,.834,.835,.837,.839,.843"),
    (".30",".340","1",".430",".555","1.080600",".837,.839,.843"),

    (".38",".315","1",".530",".555","1.080600",".829,.832,.834,.835,.837,.839,.843,.850,.856"),
    (".40",".330","1",".465",".555","1.080600",".829,.832,.834,.835,.837,.839,.843,.850,.856"),
    (".40",".325","1",".500",".555","1.080600",".829,.832,.834,.835,.837,.839,.843,.850,.856"),
    (".48",".340","1",".420",".555","1.080600",".829,.832,.834,.835,.837,.839,.843,.850,.856"),
    (".40",".340","1",".420",".555","1.080600",".834,.835,.837"),
    (".45",".340","1",".400",".555","1.080600",".834,.835,.837"),
    (".38",".340","1",".450",".555","1.080600",".832,.834,.835,.837"),
    (".32",".330","1",".530",".555","1.080600",".834,.835,.837"),
    (".30",".340","1",".450",".542","1.080600",".832,.834,.835,.837,.839,.843"),

    (".25",".330","1",".490",".555","1.080600",".829,.832,.834,.835,.837,.839,.843"),
    (".25",".325","1",".495",".555","1.080600",".834,.835,.837,.839"),
]

bad=[];count=0
for j,(*rq,density_grid) in enumerate(records):
    p,z,sgn,q0,x0,t=map(F,rq)
    ds=list(map(F,density_grid.split(",")))
    for r,h in zip(ds,ds[1:]):
        A,PH,raw=raw_even(r,x0)
        if raw>q0:
            ok=check(r,h,t,A,PH,x0,q0,raw,p,z,sgn)[0]
            if not ok:bad.append((j,str(r),str(h)))
        print("Q725 typed status",j,r,h, (raw<=q0 or ok),flush=True)
        count+=1
assert count==80
print("completed Q725 signed 80 rows; failed",bad,flush=True)
assert not bad
