from fractions import Fraction as F
from math import factorial
from functools import lru_cache
PL,PU=F(333,106),F(355,113)
DL,DH,Z,ZA=F(".685"),F(".690"),F(".315"),F(".375")
A0,A1=(DL+F(1,2))/4,(DH+F(1,2))/4
S2=(DH-Z)/3
TH=F(".830");X=F(".562");Klo,Khi=F(".110"),F(".150")
def poly(x,j):
 return sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(j+1))
@lru_cache(None)
def upcos_turn(t):
 x=2*PL*abs((t+F(1,2))%1-F(1,2))
 return poly(x,10)
def cosabove(l,h):
 assert l<=h
 if l.__ceil__()<=h:return F(1)
 return max(upcos_turn(l),upcos_turn(h))
def dist_outer(v):
 return (v/(2*(PU if v>=0 else PL)),v/(2*(PL if v>=0 else PU)))
@lru_cache(None)
def loosen(t):
 # On |phase|<=pi, outward upper bound on the radius of possible insufficient ambient loss.
 a,b=F(0),F(1,2)
 assert X*(b*b/2-b**4/24)>t
 for _ in range(13):
    u=(a+b)/2
    if X*(u*u/2-u**4/24)>=t:b=u
    else:a=u
 return b

def check(p,dlt):
    p,dlt=F(p),F(dlt)
    assert X>p
    skipped=phase=cone=disk=0;Bad=[]
    for iv in range(int((DH-Z)*1000)):
      V,W=Z+F(iv,1000),Z+F(iv+1,1000)
      a,b=(DL+8*V-F(3,2))/12,W+(DH-Z)/3-A1
      assert a<=b
      m=(a+b)/2
      rad=1-p+p*PU*(b-a)
      for ij in range(int((S2+Khi-Klo)*500)+1):
        v,h=Klo+F(ij,500),min(S2+Khi,Klo+F(ij+1,500))
        if v>h:continue
        e=W+S2-v
        if e<F(1,2):
           L=p*(1+poly(2*PU*e,9))
        else:L=F(0)
        if L>dlt:skipped+=1;continue
        e0,e1=A0-h,A1-v
        p0,p1=2*(PL if e0>0 else PU)*e0,2*(PU if e1>0 else PL)*e1
        assert -PL<-TH+p0<=TH+p1<PL
        B=loosen(max(F(0),dlt-L))
        l=max(-TH,-p1-B);r=min(TH,-p0+B)
        if l>r:phase+=1;continue
        c,d=dist_outer(l)[0],dist_outer(r)[1]
        U=cosabove(a-d,b-c)
        if 1-p+p*U<X:cone+=1;continue
        U=cosabove(c-m,d-m)
        gap=X*X+p*p-2*X*p*U-rad*rad
        if gap>0:disk+=1;continue
        Bad.append((V,W,v,h,l,r,L,gap))
    print("physical joint high score conditional atlased",p,dlt,"credit/phase/cone/disk",skipped,phase,cone,disk,"remaining",len(Bad),flush=True)
    if Bad:print("first and worst",list(map(float,Bad[0])),list(map(float,min(Bad,key=lambda b:b[-1]))),flush=True)
    return not Bad

assert Klo<Khi<Z
assert check(".30",".0150")
assert check(".53",".0500")
