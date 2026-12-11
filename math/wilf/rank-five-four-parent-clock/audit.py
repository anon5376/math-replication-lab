if not __debug__:
    raise RuntimeError("Run without the -O option.")

from math import factorial, isqrt
from fractions import Fraction as F

# All finite arithmetic below is integer or rational.
def atan(n,N=16):
    a=sum(F((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(N))
    return a,a+F(1,(2*N+1)*n**(2*N+1))
s,t=atan(5); u,v=atan(239)
A=10**12; P=3141592653589
assert P< A*(16*s-4*v)< A*(16*t-4*u)<P+1
assert 4**26*A < 12*factorial(26)
N=2048
def trig(i):
    n=2*P*(i if i<=N//2 else i-N)
    z=[0,0]
    for j in range(26):
        z[j%2]+=(-1)**(j//2)*((A*n**j)//((A*N)**j*factorial(j)))
    return z
U=[trig(i) for i in range(N)]
C=[-141521,-85787,-53391,-43375,-32813,-20325,-13552,-9843,-5933,-3620,-2609,-1148]
S=[-251617,-73767,-34774,-17739,-3063,2061,1613,2143,2155,969,641,633]
r=[isqrt(c*c+s*s)+1 for c,s in zip(C,S)]
assert sum(r)<=604000
assert sum(abs(c)+abs(s) for c,s in zip(C,S))<10**6
Q=sum(k*k*r[k-1] for k in range(1,13))
err=F(30,A)+F(40*Q,8*10**6*N*N)
def gap(i):
    z=413800*A
    for k in range(1,13):
        u,v=U[(k*i)%N]
        z+=u*C[k-1]+v*S[k-1]
    return min(F(69,100),F(i,N))-F(z,A*10**6)
g=min(gap(i) for i in range(N+1))
assert g>err
print('minorant: Cmicro, Qmicro, grid-gap, total-error',sum(r),Q,g,err)
def plus(*vs):
    return [sum(v[i] for v in vs if i<len(v)) for i in range(max(map(len,vs)))]
def prod(*vs):
    v=[1]
    for w in vs:
        if type(w)==int: w=[w]
        y=[0]*(len(v)+len(w)-1)
        for i,z in enumerate(v):
            for j,t in enumerate(w):
                y[i+j]+=z*t
        v=y
    return v
def pwr(v,n):return prod(*([v]*n))
def polys(a,b):
    D=[100,100]
    A=[a,b]
    U=plus(D,A);V=plus(D,prod(-1,A))
    R=plus(prod(4138,D),prod(-6900,V),prod(-4010,A))
    T=plus(prod(R,pwr(U,3)),prod(24000,A,V,pwr(U,2)),prod(8000,A,pwr(V,3)))
    W=plus(prod(25000,D),prod(-24997,A))
    return plus(prod(25000**4,pwr(T,5)),prod(-6040**5,D,pwr(U,15),pwr(W,4)))
pp=polys(77,100)
assert len(pp)==21 and min(pp)>0
print('occupancy polynomial:',len(pp),min(pp))
E=700**6; G=2**88
Y=F(11,10**5); Z=1-Y
# e>=E, m<=e^5/114 ; e>=G, m<=1000e^5 ; e>=G, m<=e^6/4046 ; respectively
assert G>E
def check(E,C,k):
    # m<=C e**k; verify e/(m**(1/7)+1)>15000
    assert (F(1,15000)-F(1,E))**7*E**(7-k)>C
check(E,F(1,114),5);check(G,F(1,4046),6)
assert (F(6,14007)-F(5,E))**6*E>720*Y/114
assert 14000*Y>F(3,2) and (F(5,7)-F(5,E))**6*E>F(720,114)
assert (F(1,2500)-F(5,G))**6*G>720000
assert (F(6,1)/F(80001,10000)-F(5,G))**6>F(720,4046)
assert 100*(G+4)**5 < 120*G**5
assert F(20001,10**4)*(1-F(1,10**5))>2
assert (E+3)**4<24*E**4
bad=F(41+10**7,E)
assert bad < F(1,10**10)
assert F(3,28000)+bad+F(10**6,E)<Y
BB=F(301,1000)
assert (F(3,2)+205*bad)/(5*Z)<BB
# Grid error in E U and cost correction.
m0=E**5//10**6
u=(Y+F(1,m0))/(2*Z)
assert u<F(1,10000)
assert (F(1004,25)*Y/Z+4*u)/5<F(1,1000)
assert 1-Y/Z>F(24997,25000)
assert F(7,5)*(F(1,2)-Y-F(1,m0))>F(699,1000)
assert F(2*23,177)>5*BB/6
# ln(2)<.7 and ln(3)<7/6 by exp series
for x,n in [(F(7,10),2),(F(7,6),3)]:
    assert sum(x**i/F(factorial(i)) for i in range(7))>n
slope=F(15,8); h=F(699,1000)
assert 4*F(7,10)-F(15,16)<slope
for j in (2,3,4):
   H=F(5999,1000)-(j+1)
   assert slope*BB/H+F(1,16)<F(j,6)
assert F(1,2)*BB/h+F(1,3)<F(5,6)
b=F(3999,1000); z=F(1,6)-F(1,16)
u=-b*slope;v=BB*slope+b*z-h/42;w=-BB*z
assert u<0 and v*v<4*u*w
print('finite reduction and entropy: discriminant',v*v-4*u*w)
