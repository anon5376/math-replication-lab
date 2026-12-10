from fractions import Fraction as F
from math import factorial
from functools import lru_cache
PL,PU=F(333,106),F(355,113)
R=F(".7879"); PH=F(".075"); P=F(".53"); Z=F(".315")
@lru_cache(None)
def uppercos(t):
 x=2*PL*abs((t+F(1,2))%1-F(1,2))
 return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(11))
def row(dl,dh,v0,v1):
    a=(dl+8*v0-F(3,2))/12
    b=v1+(dh-Z)/3-(dh+F(1,2))/4
    assert a<b 
    cen=(a+b)/4
    x,y=-PH/(2*PL)-cen,PH/(2*PL)-cen
    assert x.__ceil__()>y
    U=max(uppercos(x),uppercos(y))
    rad=1-P+P*PU*(b-a)/2
    return R*R+P*P-2*R*P*U-rad*rad
for threshold in (F(".435"),):
   M=F(1);arg=None;N=0
   for i in range(5):
      D1=F(".685")+F(i,1000);D2=D1+F(1,1000)
      v=threshold
      while v<D2:
         w=min(D2,v+F(1,1000))
         m=row(D1,D2,v,w)
         if m<M:M,arg=m,(D1,D2,v,w)
         v=w;N+=1
   assert N==1265 and M>F(".0018599")
   print("true first-harmonic deep-window exclusion",threshold,N,float(M),list(map(float,arg)),flush=True)
