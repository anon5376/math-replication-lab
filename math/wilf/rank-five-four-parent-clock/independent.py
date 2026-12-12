if not __debug__:
    raise RuntimeError("Run without the -O option.")

from fractions import Fraction as R
from math import isqrt
C=[-141521,-85787,-53391,-43375,-32813,-20325,-13552,-9843,-5933,-3620,-2609,-1148]
S=[-251617,-73767,-34774,-17739,-3063,2061,1613,2143,2155,969,641,633]
P=R(355,113)
L=5000
A=10**16
b=isqrt(3*A*A)
a=sum(R((-1)**j,3**j*(2*j+1)) for j in range(26))
assert P-R(3,10**7)<2*R(b,A)*a<2*R(b+1,A)*(a+R(1,3**26*53))<P
z=2*P/L
assert z**6/720<R(1,A)
cs=int(A*(1-z*z/2+z**4/24))
ss=int(A*(z-z**3/6+z**5/120))
table=[(A,0)]
for i in range(1,L):
    u,v=table[-1]
    assert u*u+v*v<4*A*A
    table.append(((u*cs-v*ss)//A,(u*ss+v*cs)//A))
# Error <=4/A in the step by Taylor and truncation. Per-step error <=10/A.
error=R(10*L,A)+R(6,10**7)
norm=sum(R(isqrt(10**12*(x*x+y*y))+1,10**12) for x,y in zip(C,S))
assert norm<R(604,1000)
bound=norm*(error+(2*P*12)**2/(8*L*L))
mins=[]
for j in range(L+1):
    poly=A*413800
    for k in range(12):
        u,v=table[((k+1)*j)%L]
        poly+=u*C[k]+v*S[k]
    mins.append(min(R(j,L),R(69,100))-R(poly,10**6*A))
assert min(mins)>bound
print('independent trig margin >',int((min(mins)-bound)*10**9),'ppb; min knot',mins.index(min(mins)))

low=None
for i in range(7700,10000):
    a=R(i,10**4)
    b=R(i+1,10**4)
    # For x in [a,b], log(1/x)>=sum((1-b)^k/k), k=1..4.  Fixed margin .001.
    t=R(4138,10**4)-R(69,100)*(1-a)-R(401,1000)*b+R(6,5)*a*sum((1-b)**k/k for k in range(1,5))-R(1,1000)
    r=R(604,1000)**5*(1-R(99988,10**5)*a)**4
    assert t**5>r
    if low is None or t**5-r<low[0]:low=(t**5-r,i)
print('independent occupancy gap >.001 over 2300 closed intervals; minimum fifth-power cell',low[1])
# Coarse rounding, separately from the printed replay.
e0=700**6; e1=2**88; y=R(11,100000)
assert 7*e0>5
assert (R(1,15000)-R(1,e0))**7*e0**2*114>1
assert (R(1,15000)-R(1,e1))**7*e1*4046>1
assert (R(1,2340)-R(5,e0))**6*e0*114>720*y
assert 6*2340-7>14000 and 14000*y>R(3,2)
assert R(720,114*e0)<R(1,400)**6
assert R(720000,e1)<R(1,2600)**6
assert R(1,2600)+R(5,e1)<R(1,2500)
assert R(720,4046)<R(749983,10**6)**6
assert R(749983,10**6)+R(5,e1)<R(6,1)/R(80001,10000)
assert R(20001,10**4)*R(99999,10**5)>2
assert R((e1+4)**5,120*e1**5)<R(1,100)
assert R((e0+3)**4,24*e0**4)<1
assert R(11000041,e0)+R(3,28000)<y
assert (R(3,2)+205*R(10000041,e0))/(5*(1-y))<R(301,1000)
assert (R(1004,25)*y/(1-y)+4*R(1,10**4))/5<R(1,1000)
# Entropy: replace h7=.699 by the weaker .69.
B=R(301,1000); h=R(69,100); m=R(399,100)
for j in [2,3,4]: assert R(15,8)*B/(R(599,100)-j-1)+R(1,16)<R(j,6)
assert B/(2*h)+R(1,3)<R(5,6)
f=lambda t:(B-m*t)*(R(15,8)*t+R(1,16)-R(1,6))-h*t/42
A=(f(1)+f(-1))/2-f(0);D=(f(1)-f(-1))/2
assert A<0 and f(-D/(2*A))<0
print('independent entropy quadratic maximum with H7=.69, H3=3.99:',f(-D/(2*A)))
