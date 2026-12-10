from fractions import Fraction as F
from math import factorial
PL,PU=F(333,106),F(355,113)
A0,A1=F(".2975"),F(".29875")
TH=F(".8022");X=F(".555");S=F(".17");ET=F(".001531")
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

def BND(w0,w1,tau,theta=TH,short=S):
    a,b=A0-w1,A1-w0
    phlo=-theta+2*a*(PU if a<0 else PL)
    phhi=F('.721')+2*b*(PL if b<0 else PU)
    assert -PL<phlo<=phhi<PL
    gap=max(F(0),phlo,-phhi)
    bb=X*(1-min(F(1),c(gap,10)))
    base=max(F(0),1+c(2*PU*w1,9)) if w1<F(1,2) else F(0)
    lifting=max(F(0),1+c(2*PU*(w1-F(".060")),9))
    assert lifting>=base
    return bb+short*base+tau*(lifting-base)
W=[(F(i,2000),F(i+1,2000)) for i in range(424,1052)]
TAB={}
for s in map(F,[".16",".17"]):
 for tau in map(F,["0",".035",".050",".060",".065",".070"]):
  vals=[BND(a,b,tau,TH,s) for a,b in W]
  for ds in map(F,[".030",".035",".038",".042",".045"]):
    lev=[]
    for j in range(1,61):
      cand=[k for k,lo in enumerate(vals) if lo<ds*j/60]
      if cand:lev.append((int(2000*W[cand[0]][0]),int(2000*W[cand[-1]][1])))
      else:lev.append((0,0))
    TAB[(int(s*1000),int(tau*1000),int(ds*1000))]=tuple(lev)
assert TAB[(170,0,30)][-1][0] > 2000*(F(".15")+2*F(19,150))
import json
import hashlib
serial=json.dumps([(k,v) for k,v in TAB.items()],separators=(",",":"))
assert hashlib.sha256(serial.encode()).hexdigest()=="37481a6ddc2da0d0cd11e858e42fa8083600e971c508bac3a64eb64a619941a0"
print("verified common half-turn layer table",len(TAB),hashlib.sha256(serial.encode()).hexdigest())
