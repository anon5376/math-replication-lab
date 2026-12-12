from fractions import Fraction as F
from functools import lru_cache
from math import factorial,isqrt
import sys
PL,PU=F(333,106),F(355,113)
Z=F(0); O=F(1)
def I(v):return (F(v),F(v))
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[1],-a[0]
def sub(a,b):return add(a,neg(b))
def sm(a,k):return (a[0]*k,a[1]*k) if k>=0 else (a[1]*k,a[0]*k)
def mul(a,b):
    c=[a[i]*b[j] for i in (0,1) for j in (0,1)]
    return min(c),max(c)
def div(a,b):
    assert b[0]>0
    return mul(a,(1/b[1],1/b[0]))
def sq(a):return ((Z if a[0]<=0<=a[1] else min(a[0]**2,a[1]**2)),max(a[0]**2,a[1]**2))
def norm(a,b):return add(sq(a),sq(b))
@lru_cache(None)
def sqrt(x,M=10**8):
    assert x>=0
    m=isqrt((x.numerator*M*M)//x.denominator)
    return F(m,M),F(m+1,M)
def rt(a):return sqrt(max(Z,a[0]))[0],sqrt(a[1])[1]
@lru_cache(None)
def poly(x,sg,up):
    assert abs(x)<3
    if x<0 and sg:return -poly(-x,sg,not up)
    x=abs(x)
    return sum((-1)**i*x**(2*i+sg)/factorial(2*i+sg) for i in range(11 if up else 10))
def cosine(a):
    m=Z if a[0]<=0<=a[1] else min(abs(a[0]),abs(a[1]))
    h=max(abs(a[0]),abs(a[1]))
    return poly(h,0,False),min(O,poly(m,0,True))
def sine(a):
    l,h=a
    lo=min(poly(l,1,False),poly(h,1,False));hi=max(poly(l,1,True),poly(h,1,True))
    if l<=PU/2 and h>=PL/2:hi=O
    if l<=-PL/2 and h>=-PU/2:lo=-O
    return max(-O,lo),min(O,hi)
def cis(a):return cosine(a),sine(a)
def ca(a,b):return add(a[0],b[0]),add(a[1],b[1])
def cs(a,b):return sub(a[0],b[0]),sub(a[1],b[1])
def cm(a,b):return sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))
def co(a):return sub(sq(a[0]),sq(a[1])),sm(mul(a[0],a[1]),2)
def cn(a):return norm(a[0],a[1])
def cv(a,b):return mul(a[0],b),mul(a[1],b)
def cmax_abs(a):return max(abs(a[0]),abs(a[1]))
def capslope(xlo,xhi,psi,phi,aa,bb,cc,ek):
    # prior retained same positive B,C upper masses; residual reference Re W1.
    ca0=add(phi,sm(psi,F(3,2)))
    A44=sq(aa)
    for d in map(F,["0",".125",".200",".275",".330"]):
        cap=add(ca0,I(d)); temp=sub(sm(phi,4),cap)
        residual=sub(mul(A44,sine(temp)),mul(ek,sine(neg(cap))))
        y=sub(sub(sm(psi,F(1,2)),phi),I(d))
        common=mul(sq(cosine(I(d))),sm(aa,bb/xlo))
        common=add(common,sm(sq(cosine(y)),cc))
        none=bb*sqrt(aa[1])[1]*cmax_abs(sine(I(d)))+cc*cmax_abs(sine(y))+F(".000243")
        q=max(Z,residual[0],-residual[1])
        if q>none and (q-none)**2>common[1]/2:return True
    return False
def cj(a):return a[0],neg(a[1])
def sign_min(a):return max(Z,a[0],-a[1])
def det(a,b):return sub(mul(a[0],b[1]),mul(a[1],b[0]))
def proj(a,b):return add(mul(a[0],b[0]),mul(a[1],b[1]))
def rotate_root(A,P):return cv(cis(P),rt(A))
def clip(a,b):
    l=max(a[0],b[0]);h=min(a[1],b[1])
    return None if l>h else (l,h)

def gate(r,h,T,xl,pl,ph,al,fp,mode):
    b=1-r*T;c=h*(T-1);eps=F(".000228"); K=F(".765")
    assert r*T>0 and b>0
    W1=(2*r/PU,2*h/PL)
    Xmax=F(".615")
    err2=F(".00017004")
    assert Xmax**4>b*Xmax+c+h*err2 and 4*Xmax**3>b
    assert K**4>b*K+c+W1[1]/3+eps and 4*K**3>b
    # Z^4 has negative real part in a strict disk. Since
    # Re((X+iY)^4)=(X^2-3Y^2)^2-8Y^4, both coordinates are bounded away from zero.
    gap=W1[0]/3-(b*K+c+eps)
    cut=F(".260") if gap>8*F(".260")**4 else F(".250")
    assert gap>8*cut**4
    todo=[((xl,Xmax),(pl,ph),(-fp,fp),(al**2,F(".81")),0)]
    nn=0;dep=0;mins=F(1);skip=0
    while todo:
        x,psi,phi,A,d=todo.pop();nn+=1;dep=max(dep,d)
        R=cs(cv(cis(sm(phi,4)),sq(A)),(W1,I(0)))
        if cn(R)[0]>(b*sqrt(A[1])[1]+c+eps)**2:skip+=1;continue
        u=cv(cis(sub(psi,sm(phi,2))),x)
        dd=cn(cs(u,(A,I(0)))); mass=sub(I(1),A)
        if dd[0]>mass[1]**2:skip+=1;continue
        rad=mass[1]-dd[0]/mass[1]
        cen=cm(cv(cs(cs(cv(u,I(2)),co(u)),(A,I(0))),div(rt(A),mass)),cis(sm(phi,3)))
        v=min(cen[0][0]-rad,cen[1][0]-rad) if mode=="both" else cen[1][0]-rad
        if v > -cut:mins=min(mins,v+cut);continue
        if d>=37:
            print("actual Schur quadrant residual",list(map(float,(*x,*psi,*phi,*A,v,cut))),nn,dep,flush=True)
            return False
        xx=[x,psi,phi,A]
        k=max(range(4),key=lambda j:[2,1,3,2][j]*(xx[j][1]-xx[j][0]))
        l,h=xx[k]; z=(l+h)/2
        xa=xx[:];xb=xx[:];xa[k]=(l,z);xb[k]=(z,h)
        todo.extend([(*xa,d+1),(*xb,d+1)])
    print("actual Q725 Schur quadrant proof",nn,dep,skip,float(gap),cut,float(mins),mode,flush=True)
    return True
assert gate(*map(F,sys.argv[1:9]),sys.argv[9])
