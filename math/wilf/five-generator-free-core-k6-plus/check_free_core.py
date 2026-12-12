from fractions import Fraction as Q
from heapq import heappush, heappop
from math import gcd

def apery(A,m=None):
    m=min(A) if m is None else m
    d=[None]*m;d[0]=0;q=[(0,0)]
    while q:
        x,r=heappop(q)
        if x!=d[r]:continue
        for a in A:
            y=x+a;i=y%m
            if d[i] is None or y<d[i]:
                d[i]=y;heappush(q,(y,i))
    assert None not in d
    return d

def actual(A,queries):
    m=min(A);ap=apery(A);H=max(ap);F=H-m
    L=max(H,*queries)
    z=bytearray(L+1);z[0]=1
    for n in range(1,L+1):
        z[n]=any(n>=a and z[n-a] for a in A)
    assert all(ap[i]==next(j for j in range(i,L+1,m) if z[j]) for i in range(m))
    g=z[:F+1].count(0);W=4*(F+1)-5*g
    return F,g,W,z

def refs(k):
    v=[0]+[(k+3)//3]+[(j+2)//3 for j in range(2,k)]
    p=v.copy();p[1]=1
    j=[0,0,1]+[(q+1)//3 for q in range(3,k)]
    U=2*sum(v)+3*sum(p)+3*sum(j)
    x=8*k*(k-1)//2+2*k
    return x,U

controls=[(6,5,51),(6,5,765),(7,4,51),(7,4,765),(8,5,51),(8,5,765),(9,4,51),(10,3,51)]
for k,x,Z in controls:
    A,B,u=17,18,31
    assert gcd(k,x)==1 and gcd(A,B)==1 and Z%A==0 and B<u<x+((k+2)//3)*Z
    assert all((u-i*A)%B for i in range(u//A+1))
    a=3*x+k*Z;b=7*x+5*k*Z;h=2*x+k*Z;p=x+k*Z
    assert a%2 and 3*b==7*a+8*k*Z
    S=[8*k*A,8*k*B,8*k*u,a,b]; m=min(S)
    anch=[0,a,2*a,3*a,4*a,b,a+b,2*a+b]
    for r in range(8):
        actual_dif=[((((r-5*j)%8)*a+j*b)-anch[r])//8 for j in range(3)]
        assert actual_dif==([0,h,2*h] if r<2 else [0,h,p] if r<5 else [x,0,h])
    if k>=9:
        ell=k//3
        assert any(2*n+3*(ell-n)==k-2 for n in range(ell+1))
        q=b+2*a+8*((k-1)*x+ell*k*Z)-8*k
        assert q>=5*(m+b)-6
    else:
        beta=(8*k+5)*x+23*k*Z; R=A+Q(5*(m+b)-beta,8*k)
        f=max(apery([A,B,u]))-A
        assert R<x+2*Z
        if f>=R-A:
            q0=f-A*max(0,(f-R)//A+1)
            assert R-A<=q0<R
            q=beta+8*k*q0
            assert q>=5*(m+b)
        else:
            q=beta+8*k*f
            X,U=refs(k)
            assert X==4*k*k-2*k and U=={6:54,7:70,8:91}[k]
            assert (24*k-15)*x+(149*k-10*U)*Z+Q(32*k,3)*f-Q(40*k,3)*A+3>0
    F,g,W,z=actual(S,[q])
    assert not z[q] and F>=q and W>0
    for i,v in enumerate(S):
        D=bytearray(v+1);D[0]=1
        for n in range(1,v+1):D[n]=any(n>=w and D[n-w] for j,w in enumerate(S) if i!=j)
        assert not D[v]
    print(k,x,Z,"actual gap",q,"F,g,W",F,g,W)
