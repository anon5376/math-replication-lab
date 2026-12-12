from fractions import Fraction as F
from heapq import heappush, heappop
from math import comb
from itertools import product

def apery(m,a):
    got={0:(0,(0,)*len(a))}; pq=[(0,(0,)*len(a),0)]
    while pq:
        v,x,k=heappop(pq)
        if got[k]!=(v,x):continue
        for i,w in enumerate(a):
            y=tuple(n+(j==i) for j,n in enumerate(x))
            z=(v+w,y); r=(k+w)%m
            if r not in got or z<got[r]:
                got[r]=z; heappush(pq,(*z,r))
    assert len(got)==m and all(got[w%m]==(w,tuple(int(i==j) for j in range(4))) for i,w in enumerate(a))
    return got

tests=0
for m,a in [(49,(50,113,172,204)),(43,(56,219,221,222)),(44,(48,440001,440002,440003)),(46,(49,52,55,56)),(61,(62,66,75,76))]:
    G=apery(m,a); H=max(w for w,x in G.values()); D=[x for w,x in G.values()]; end={}
    for x in D:
        for i in range(4):
            k=(i,x[:i]+x[i+1:]); end[k]=max(end.get(k,0),x[i])
    data=[]
    wt=lambda x:sum(v*y for v,y in zip(a,x))
    for x in D:
        b=[end[(i,x[:i]+x[i+1:])] for i in range(4)]
        slack=[H-wt(x[:i]+(b[i],)+x[i+1:]) for i in range(4)]
        data.append((x[0],b[0],sum(slack[1:])-4*slack[0]))
    for p in range(1,11):
        lhs=F(a[0]*(p+5),p+2)*sum(comb(b,p+1) for i,b,h in data)
        rhs=F(H-a[0]*p,p+1)*sum(comb(b,p) for i,b,h in data)+sum(comb(i,p)*h for i,b,h in data)
        assert lhs==rhs
        tests+=1

t=F(221,10000);th=F(343,264);u=2*(1-t)/5
den=1+u+u*u+u**3
bp=1-(1+2*u+3*u*u)/den**2
mass=F(0);positive=0
for j in range(1,251):
    d=F(j,5000);v=u+d;eps=d/v
    assert 0<eps<F(1,3) and u/3>d
    q=v/(u/3-d);N=12*(q.numerator//q.denominator+1)
    low=max(0,th-1-th*(18*eps**2+(N-29)*eps**3)*(1-u**4))
    positive+=low>0;mass+=low/5000
radial=4*((th-1)*u**4/den+bp*mass)
for k in range(4):
    for minor in product((1,2),repeat=3-k):
        heavy=(2*k,(F(7,4)+F(k,2))/F(51,104)) if k else (0,)
        for s in heavy:
            v=1+sum(minor)+s
            prod=2**minor.count(2)
            if k:prod*=2**(k-1)*(s-2*(k-1))
            assert (F(3,2)*(v+1))**4/prod<6003
cap=F(6003)/(24*th*t**4)
assert positive==223 and radial>t and 807045116<=cap<807045117
print(f"Independent true-tail checks: {tests}; angular margin {float(radial-t):.12g}; cutoff {float(cap):.12g}.")
