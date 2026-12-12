from fractions import Fraction as F
from math import factorial
PL,PU=F(333,106),F(355,113)
R=F(".831"); eta=F(".001504"); eps=F(".001827"); t=F("1.0784")
a0,a1=F(".295"),F(".29625")
def cm(x):return 1-x*x/2+x**4/24-x**6/720
def sm(x):return x-x**3/6
def su(x):return x-x**3/6+x**5/120
assert F("1.685")/3-a0<a1 and F("1.685")/2<a0+1 and F("1.685")-a1<F(3,2)
assert F(".685")-a1==F(".38875")
assert cm(a1*PU)>F(".596") and su(a1*PU)<F(".806")
assert 4*(cm(PU/8)-1)/PL>-F(".098")
assert (cm(F(".38875")*PU)-1)/PL>-F(".213")
assert ((-3*F(".806")-F(".098")-F(".213"))/4-F(1,10**10))/(1-eta)>-F(".69")
assert -1+R*(1-F(".69"))>-F(".743")
upper=(PU*a1)**3/6+PU*eta/(8*(1-eta))
assert 1-R+R*upper<F(".286")
assert -1+R*(1+(2*F(".596")-2)/4)>-F(".337")
C=2*R/PU; coarse=1-R+eps
assert C-coarse>F(".77")**4 and sm(F(".36"))>coarse/C
assert F(".77")*(1-F(".09")**2/2)>F(".766")
AA=R*(t-1)+eps; BB=1-R*t
U=F(".785"); DD=F(".604"); M=F(".896")
assert U**4+BB*U<C-AA
assert t*DD>t-1 and DD**4>AA+BB*DD and 4*DD**3>BB
assert M*M>(1+DD)/2 and t*M>t-1
assert sm(F(".308"))>(AA+BB*M)/C
# Direct Schur moment cone. Monotonicity in x>=.571 and |mu1|>=.785.
X=F(".571"); TH=F(".810")
assert 2*U*U-1<X*X
dircos=(X*X+2*U*U-1)/(2*U*U*X)
assert 1-F(".656")**2/2+F(".656")**4/24<dircos
assert F(".656")+2*F(".077")==TH
assert F(".847")*t<1
print("true physical principal first root and |arg mu2|<.810 for x>=.571",flush=True)
def upcos_turn(t):
   x=2*PL*abs((t+F(1,2))%1-F(1,2))
   return sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(11))
def gate(dl,dh,z,vl,vh,p,x):
    a=(dl+8*vl-F(3,2))/12
    b=vh+(dh-z)/3-(dh+F(1,2))/4
    assert a<=b
    m=(a+b)/2
    lo=-TH/(2*PL)-m
    hi=-m
    assert lo<=hi and lo.__ceil__()>hi
    c=max(upcos_turn(lo),upcos_turn(hi))
    return x*x+p*p-2*x*p*c-(1-p+p*PU*(b-a))**2
def run(z,p,d0):
    z,p,d0=map(F,(z,p,d0))
    assert X>p
    m=F(1);arg=None;n=0
    for k in range(10):
      dl=F(".68")+F(k,2000);dh=dl+F(1,2000)
      v0=d0
      while v0<dh:
        v1=min(dh,v0+F(1,1000))
        g=gate(dl,dh,z,v0,v1,p,X)
        if g<m:m,arg=g,(dl,dh,v0,v1)
        v0=v1;n+=1
    print("deep actual charge window",z,p,d0,n,float(m),list(map(float,arg)),flush=True)
    return m
def raw_lower(x):
 assert 0<=x<=F(16,5)
 return sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(10))
def raw_upper(x):
 assert 0<=x<=F(16,5)
 return sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(11))
def ordinary(d0,p,kap,upper_z):
    P,K=map(F,(p,kap)); d0=F(d0);zu=F(upper_z)
    # v<=actual s2: J2's lower end is >=z+s2. Its entire shallow prior is
    # uncounted (u>=z). Its u upper is v' + actual s2 - v <= d0+.120.
    assert K<F(".320") and d0+F(".122")-K<F(1,2)
    assert (F(".685")-F(".320"))/3<=F(".122") and (F(".680")-zu)/3>F(".10")
    shallow=P*(1+raw_lower(2*PU*(d0+F(".122")-K)))
    # On deeper J2 use theta>0; genuine v<=s2<=.120 is well left of alignment.
    angle=2*PL*(a0-K-F(".122"))
    assert angle>0 and TH+2*PU*(a1-K)<PL
    deep=X*(1-raw_upper(angle))
    m=F(2)
    # v>s2: short prior y<=actual s2 is uncounted (u<0). For the phase
    # guard theta may have either sign, as all such v use this genuine loss.
    assert (zu*1000).denominator==1
    for i in range(int(zu*1000)):
      l,h=F(i,1000),F(i+1,1000)
      if h<=F(".10"):continue
      u0,u1=a0-K-h,a1-K-l
      low=-TH+2*u0*(PU if u0<0 else PL)
      high=TH+2*u1*(PL if u1<0 else PU)
      assert -PL<low<=high<PL
      ang=max(F(0),low,-high)
      assert 0<K+h<F(1,2)
      z=X*(1-min(F(1),raw_upper(ang)))+F(".17")*max(F(0),1+raw_lower(2*PU*(K+h)))
      m=min(m,z)
    print("whole ordinary tall lower loss",float(shallow),float(deep),float(m),"all",float(min(shallow,deep,m)),flush=True)
    return min(shallow,deep,m)
assert run(".320",".4",".42")>0
assert ordinary(".42",".4",".125",".37")>F(".0139")

for rho,U,DD,M,fp,sp,budget in [
 (".834",".7873",".598",".894",".0754",".646",".0145"),
 (".835",".7880",".597",".894",".0749",".643",".0148")]:
    rho,U,DD,M,fp,sp,budget=map(F,(rho,U,DD,M,fp,sp,budget))
    A=rho*(t-1)+eps;B=1-rho*t;cc=2*rho/PU
    assert U**4+B*U<cc-A and DD**4>A+B*DD
    assert t*DD>t-1 and 4*DD**3>B and M*M>(1+DD)/2 and t*M>t-1
    assert sm(4*fp)>(A+B*M)/cc
    assert 2*U*U-1<X*X
    dircos=(X*X+2*U*U-1)/(2*U*U*X)
    assert raw_upper(sp)<dircos
    TH=sp+2*fp
    print("true physical even angle bound at density",rho,TH,flush=True)
    assert ordinary(".42",".4",".125",".37")>budget
