from fractions import Fraction as F
from math import factorial,isqrt
pl,pu=F(333,106),F(355,113)
D0,D1=F(".720"),F(".725")
d=F(".565"); phi=F(".074416"); a1=F(".788032")
def co(a,n): 
    assert 0<=a<4
    return sum((-1)**j*a**(2*j)/factorial(2*j) for j in range(n+1))
def si(a,n):
    assert 0<=a<4
    return sum((-1)**j*a**(2*j+1)/factorial(2*j+1) for j in range(n+1))
def up_sqrt(s,M=10**11):
    n=isqrt(s.numerator*M*M//s.denominator)
    return F(n+1,M)
def check(z,p,v,k):
    L=a1*co(d+phi,9)
    assert pu*(D1+(D1-z)/3-(D0+F(1,2))/4)+d<pl
    cost0=(D0/12+2*v/3-F(1,8))*pl+d
    assert 0<cost0<pl
    assert p*(1-co(cost0,10))>1-L, (z,p,v)
    # By the same true first primitive law the genuine parent depth is <v.
    u0=3*pl*((D0+2*z)/3-(D1+F(1,2))/4)
    u1=3*pu*(v+(D1-z)/3-(D0+F(1,2))/4)
    assert 0<u0<u1<min(F(4),3*pl/2)
    # On this interval cos(u)-k sin(u) has no interior maximum because
    # it is a positive multiple of cos(u+atan(k)) with 0<u+atan(k)<2*pi.
    m=max(co(u0,10)-k*si(u0,9),co(u1,10)-k*si(u1,9))
    M=up_sqrt(1+k*k)
    assert m<M
    cap=p*m+(1-p)*M
    margin=(1+k)/4-cap
    assert margin>0,(z,p,v,k,float(margin))
    print("true signed H-third",z,p,v,k,"cap",float(cap),"margin",float(margin),flush=True)
for row in [
(".315",".420",".5182","1.06"),
(".325",".414",".5245",".95"),
(".330",".410",".5285",".92"),
(".340",".407",".5318",".85"),
(".350",".405",".5338",".82"),
(".360",".400",".5393",".75")]:
    check(*map(F,row))
