from fractions import Fraction as F
from math import factorial
PL,PU=F(333,106),F(355,113)
R=F(".829"); eta=F(".001517"); eps=F(".001843"); t=F("1.07905")
a0,a1=F(".29625"),F(".2975")
def cm(x):return 1-x*x/2+x**4/24-x**6/720
def sm(x):return x-x**3/6
def su(x):return x-x**3/6+x**5/120
assert F("1.690")/3-a0<a1 and F("1.690")/2<a0+1 and F("1.690")-a1<F(3,2)
assert F(".690")-a1==F(".3925")
assert cm(a1*PU)>F(".591") and su(a1*PU)<F(".809")
assert 4*(cm(PU/8)-1)/PL>-F(".098")
assert (cm(F(".3925")*PU)-1)/PL>-F(".217")
assert ((-3*F(".809")-F(".098")-F(".217"))/4-F(1,10**10))/(1-eta)>-F(".69")
assert -1+R*(1-F(".691"))>-F(".744")
upper=(PU*a1)**3/6+PU*eta/(8*(1-eta))
assert 1-R+R*upper<F(".286")
assert -1+R*(1+(2*F(".591")-2)/4)>-F(".342")
C=2*R/PU; coarse=1-R+eps
assert C-coarse>F(".77")**4 and sm(F(".36"))>coarse/C
assert F(".77")*(1-F(".09")**2/2)>F(".766")
AA=R*(t-1)+eps; BB=1-R*t
U=F(".783"); DD=F(".604"); M=F(".896")
assert U**4+BB*U<C-AA
assert t*DD>t-1 and DD**4>AA+BB*DD and 4*DD**3>BB
assert M*M>(1+DD)/2 and t*M>t-1
assert sm(F(".312"))>(AA+BB*M)/C
# Direct Schur moment cone. Monotonicity in x>=.562 and |mu1|>=.783 at the lowest band.
X=F(".562"); TH=F(".830")
assert 2*U*U-1<X*X
dircos=(X*X+2*U*U-1)/(2*U*U*X)
assert 1-F(".674")**2/2+F(".674")**4/24<dircos
assert F(".674")+2*F(".078")==TH
print("true physical principal first root and |arg mu2|<.830 for x>=.562",flush=True)

def lowcos(x):
 assert 0<=x<4
 return sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(10))
def upcos(x):
 assert 0<=x<4
 return sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(11))
def late(theta,short):
    # w=v+kappa. kappa lies in [.110,.150], s2>=.103 and v<=.37.
    # All y<=actual s2 are absent for these parents because v>s2.
    best=F(1);arg=None
    for i in range(212,526):
      l,h=F(i,1000),F(i+1,1000)
      w0,w1=a0-h,a1-l
      ph0=-theta+2*w0*(PU if w0<0 else PL)
      ph1=theta+2*w1*(PL if w1<0 else PU)
      assert -PL<ph0<=ph1<PL
      gap=max(F(0),ph0,-ph1)
      q=X*(1-min(F(1),upcos(gap)))
      if h<F(1,2):q+=short*max(F(0),1+lowcos(2*PU*h))
      if q<best:best,arg=q,(l,h)
    print('late actual ordinary, all centers: theta / min / w',theta,float(best),arg,flush=True)
    return best
assert late(TH,F(".17"))>F(".0123") and late(TH,F(".16"))>F(".0117")
assert U*(1-F(".078")**2/2)>F(".780") and F(".856")*t<1
for rho,uc,d,m,phase1,phase2 in [
 (".834",".7872",".599",".895",".0755",".649"),
 (".835",".7879",".5975",".894",".0750",".647"),
 (".837",".7893",".596",".894",".0740",".641")]:
    rho,uc,d,m,phase1,phase2=map(F,(rho,uc,d,m,phase1,phase2))
    A=rho*(t-1)+eps; B=1-rho*t;C=2*rho/PU
    assert uc**4+B*uc<C-A
    assert d**4>A+B*d and t*d>t-1 and 4*d**3>B
    assert m*m>(1+d)/2 and t*m>t-1
    assert sm(4*phase1)>(A+B*m)/C
    assert 2*uc*uc-1<X*X
    dircos=(X*X+2*uc*uc-1)/(2*uc*uc*X)
    assert upcos(phase2)<dircos
    l,h={F('.834'):(F('.0140'),F('.0134')),F('.835'):(F('.0142'),F('.0135')),F('.837'):(F('.0147'),F('.0140'))}[rho]
    assert late(phase2+2*phase1,F('.17'))>l and late(phase2+2*phase1,F('.16'))>h
    if rho==F('.835'):assert uc*(1-phase1**2/2)>F('.785')
