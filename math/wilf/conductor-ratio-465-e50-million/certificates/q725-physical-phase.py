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
def check(r,h,T,A,H,x0,l0,l1):
    assert F(".815")<=r<=h<=F(".884") and F("1.05035")<=T<=F("1.080600")
    assert F(".532")<=x0 and 0<r*T<=h*T<1
    assert 4*x0**3>1-r*T and (1-x0)*T+ERR2<1
    assert (1-r*T)*F(".615")+r*(T-1)+r*ERR2<F(".615")**4 and (1+F(".615"))/2<F(".9")**2
    assert 0<A<1 and 0<H<=F(".091")
    assert F("1.080600")*(1-F(".532"))<1
    a_up,c_up=1-r*T,h*(T-1)
    # Q1 is the positive first semicircle reference coefficient.
    qlo,qhi=2*r/PU,2*h/PL
    todo=[(x0,F(".615"),l0,l1,-H,H,0)]; n=0;dep=0;pr=[0,0,0,0]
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
    x0=F(x0); AA=min(A,F(".7999") if x0==F(".532") else F(".8027"))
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

mode=sys.argv[1]
if mode=="peak":
    rows=peak
else:
    x={"low":F(".542"),"high":F(".555"),"below":F(".538"),"lowest":F(".532")}[mode]
    add={"low":F(0),"high":F(0),"below":F(".010"),"lowest":F(".020")}[mode]
    rows=[(r,h,x,(v-F(".010") if mode=="high" else u)+add) for r,h,u,v in bands]
for r,h,x,goal in rows:
    a,ph,raw=raw_even(r,x)
    if raw>goal:assert check(r,h,T,a,ph,x,goal,raw)[0]
assert len(rows)==(9 if mode=="peak" else 13)
A,PH=principal(F(".825"))
assert A>F(".78169") and PH<F(".0795")

for rr,amp,phi in [(".825",".78169",".0795"),(".829",".7827",".079"),(".834",".7870",".0760"),(".835",".7877",".0756"),(".837",".7891",".0746")]:
  v,w=principal(F(rr))
  assert v>F(amp) and w<F(phi),(rr,v,w,amp,phi)
print("Q725 exact physical phase input",mode,"rows",len(rows))

