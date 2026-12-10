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
def variance_both(R,r3,w3,A,phi,psi,x,B,C,sigma,eps,hi):
    rt1=cm(cis(sm(psi,-2)),R)
    # Avoid interval cosine outside its certified (-3,3) Taylor domain.
    rt3=cm(co(co(cis(sm(psi,F(-3,2))))),r3)
    a=rotate_root(A,sub(phi,sm(psi,F(1,2))))
    d=cm(cis(sm(psi,F(-3,2))),w3)
    V1=cv(a,I(2));V2=cj(a)
    U=ca(cs(d,V1),V2)
    VV=cs(cs(cv(d,I(3)),V1),V2);V=neg(VV[1]),VV[0]
    G=cs(rt3,(rt1[0],sm(rt1[1],3)))
    err=2*sigma*max(O,sqrt(hi)[1]/x)+4*eps
    # Projecting off U spends only one common quadratic residual.
    wmax=sqrt(B*sigma/(2*x))[1]
    if sign_min(det(U,G))>wmax*cmax_abs(det(U,V))+err*sqrt(cn(U)[1])[1]:
        return True
    wmax=min(B,wmax)
    P,Q=(-B,B),(-wmax,wmax)
    # First relation in the actual rotated M1 frame. The true C1 is
    # within its positive-mass disk, not an independently saturated real part.
    J=cm(rt1,cis(sub(sm(psi,F(1,2)),phi)))
    erreps=C+eps
    for _ in range(2):
        d0=sign_min(sub(J[1],mul(rt(A),Q)))
        if d0>erreps:return True
        c= sqrt(erreps**2-d0**2)[1]
        P=clip(P,div(add(J[0],(-c,c)),rt(A)))
        if P is None:return True
        d1=sign_min(sub(J[0],mul(rt(A),P)))
        if d1>erreps:return True
        c=sqrt(erreps**2-d1**2)[1]
        Q=clip(Q,div(add(J[1],(-c,c)),rt(A)))
        if Q is None or norm(P,Q)[0]>B*B:return True
    D=cs(G,ca(cv(U,P),cv(V,Q)))
    if cn(D)[0]>err*err:return True
    j=det(U,V)
    if j[0]*j[1]>0:
        jsgn=1 if j[0]>0 else -1
        rat=sm(j,jsgn)
        e0=err*sqrt(cn(V)[1])[1];e1=err*sqrt(cn(U)[1])[1]
        pp=div(sm(add(det(G,V),(-e0,e0)),jsgn),rat)
        qq=div(sm(add(det(U,G),(-e1,e1)),jsgn),rat)
        P=clip(P,pp);Q=clip(Q,qq)
        if P is None or Q is None or norm(P,Q)[0]>B*B:return True
        D=cs(G,ca(cv(U,P),cv(V,Q)))
        if cn(D)[0]>err*err:return True
    return False


def prove(r,h,t,x0,lower,upper,ph,A0):
    x0,lower,upper,ph=map(F,(x0,lower,upper,ph))
    B=1-r*t;C=h*(t-1);E=F(".00018104")
    assert B>0 and 4*x0**3>B and (1-x0)*t+E<1
    assert 4*F(".765")**3>B
    K=F(".765")
    assert K**4>C+B*K+2*h/(3*PL)+F(".000243")
    R1=(2*r/PU,2*h/PL); W3=sm(R1,F(1,3))
    eps=F(".000243")
    assert F(".786")<A0<F(".80")
    todo=[((x0,F(".615")),(lower,upper),(-ph,ph),(A0**2,F(".81")),(-K,K),(-K,K),0)]
    n=0;dep=0;pr=[0]*9
    while todo:
        x,psi,phi,A,X,Y,d=todo.pop()
        n+=1;dep=max(dep,d)
        sx=x[0];sigma=B*sx+r*(t-1)+r*E-sx**4
        if sigma<0:pr[0]+=1;continue
        f4=sm(phi,4); z4=cv(cis(f4),sq(A))
        R=cs(z4,(R1,I(0)))
        if cn(R)[0]>(B*sqrt(A[1])[1]+C+eps)**2:pr[1]+=1;continue
        # Degree-two Schur is both a feasibility gate and the radius for the next disk.
        u=cv(cis(sub(psi,sm(phi,2))),x)
        dd=cn(cs(u,(A,I(0))))
        mass=sub(I(1),A)
        if dd[0]>mass[1]**2:pr[2]+=1;continue
        rad=mass[1]-dd[0]/mass[1]
        num=cs(cs(cv(u,I(2)),co(u)),(A,I(0)))
        cen=cm(cv(num,div(rt(A),mass)),cis(sm(phi,3)))
        xx=max(X[0],cen[0][0]-rad);xh=min(X[1],cen[0][1]+rad)
        yy=max(Y[0],cen[1][0]-rad);yh=min(Y[1],cen[1][1]+rad)
        if xx>xh or yy>yh:pr[3]+=1;continue
        X,Y=(xx,xh),(yy,yh);w3=(X,Y)
        if cn(cs(w3,cen))[0]>rad*rad:pr[3]+=1;continue
        nm=cn(w3)
        if nm[0]>K*K:pr[4]+=1;continue
        hi=min(K*K,nm[1])
        r3=ca(co(co(w3)),(W3,I(0)))
        if cn(r3)[0]>(B*sqrt(hi)[1]+C+eps)**2:pr[5]+=1;continue
        # Shared B,C error in the first/third difference, both angles true.
        delta=cs(r3,cm(cis(sm(psi,4)),R))
        local=cs(w3,cv(cis(add(psi,phi)),rt(A)))
        test=B*sqrt(cn(local)[1])[1]+sqrt(2*sigma*(hi*B/x[0]+C))[1]+2*eps
        if cn(delta)[0]>test*test:pr[6]+=1;continue
        # The same first/even directional bound, with the already fixed sigma.
        if True:
            a=add(phi,sm(psi,F(3,2)))
            passed=False
            for q in map(F,["0",".125",".200",".275",".330"]):
                cap=add(a,I(q)); temp=sub(sm(phi,4),cap)
                val=sub(mul(sq(A),sine(temp)),mul(R1,sine(neg(cap))))
                y=sub(sub(sm(psi,F(1,2)),phi),I(q))
                slope_sq=add(mul(sq(cosine(I(q))),sm(A,B/x[0])),sm(sq(cosine(y)),C))
                u=B*sqrt(A[1])[1]*cmax_abs(sine(I(q)))+C*cmax_abs(sine(y))+eps
                j=max(Z,val[0],-val[1])
                if j>u and (j-u)**2>sigma*slope_sq[1]/2:
                    passed=True; break
            if passed:pr[7]+=1;continue
        if variance_both(R,r3,w3,A,phi,psi,x[0],B,C,sigma,eps,hi):pr[8]+=1;continue
        arr=[x,psi,phi,A,X,Y]
        pos=max(range(6),key=lambda k:([10,2,4,6,2,2][k]*(arr[k][1]-arr[k][0])))
        if d>=42:
            print("third retained box",[(float(p),float(q)) for p,q in arr],n,d,pr,flush=True)
            return False
        if n%500==0:print("third interval progress",n,d,pr,flush=True)
        l,h0=arr[pos];m=(l+h0)/2
        l1=arr[:];l2=arr[:];l1[pos]=(l,m);l2[pos]=(m,h0)
        todo.append((*l1,d+1));todo.append((*l2,d+1))
    print("third same-law rejection cap",r,h,t,x0,lower,upper,n,dep,pr,flush=True)
    return True

assert prove(*map(F,(".834",".835","1.082083",".572",".530",".570",".07449",".787905")))
