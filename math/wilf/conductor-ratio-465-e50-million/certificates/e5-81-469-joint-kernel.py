from fractions import Fraction as F
from math import factorial
PL,PU=F(333,106),F(355,113)
A0,A1=F(".29625"),F(".2975")
TH=F(".797");X=F(".562");S=F(".17");ET=F(".001517")
R=F(".835");DS=F(".030")
PI=F(355,113)
def c(x,n):
 assert 0<=x<4
 return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(n+1))
def bound(w0,w1):
    a,b=A0-w1,A1-w0
    phlo=-TH+2*a*(PU if a<0 else PL)
    phhi=TH+2*b*(PL if b<0 else PU)
    assert -PL<phlo<=phhi<PL
    b=max(F(0),phlo,-phhi)
    l=X*(1-min(F(1),c(b,10)))
    if w1<F(1,2):
        l+=S*max(F(0),1+c(2*PU*w1,9))
    return l
W=[(F(i,2000),F(i+1,2000)) for i in range(424,1050)]
space=[(a,b,bound(a,b)) for a,b in W]
b0=min(x[2] for x in space)
assert b0>F(".0142")
levels=[]
for j in range(1,61):
    lev=DS*j/60
    bad=[(a,b) for a,b,d in space if d<lev]
    if bad:
        a,b=bad[0][0],bad[-1][1]
        assert b>=a and a-F(".15")>2*F(".125")
        levels.append(b-a)
    else:levels.append(F(0))
def corr(p,hw):
    p,hw=map(F,(p,hw))
    total=F(0)
    for w in levels:
        if w<=0:continue
        u=min(F(1),(w+hw+F(1,10**10))/(1-ET))
        cap=(1-R-p**4-S**4+R*u)/(R*p)
        cubic=4*((1-p)**3-S**3)/R
        total+=max(F(0),min(cap,cubic))*DS/60
    return total
gamma=F(".69")*F("4.69")*F(".011892072")
sg=F("4.69")-4*(1-F(6*F("4.69")+100,50_000_000))*F("1.05005")

assert corr(".53",".04")<F(".005671")
print("same actual late parent kernel",float(corr(".53",".04")),flush=True)
