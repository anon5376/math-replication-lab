from fractions import Fraction as F
from math import comb
from itertools import zip_longest

# Exact Fourier-disk, witness and derivative checks.
R, c = F(881,1000), F(31,30)
L, B = R*(c-1), 1-R*c
pl, pu = F(333,106), F(355,113)
for j, v, inner, outer in [(1,F('.926'),F('.8518'),F('.914')),
                           (3,F('.790'),F('.6132'),F('.734'))]:
    assert v**5 > 1-R+2*R/(j*pl)
    assert inner**5 < 2*R/(j*pu)-L-B*v
    assert outer**5 > 2/(j*pl)
b0 = F('.6094')
assert b0 > 1-1/c and b0**5 > L+B*b0 and 5*b0**4 > B
assert 1-(pu/20)**2/2 > F('.9876') and 1-(pu/10)**2/2 > F('.9506')
def witness(a,b,v,h):
    return ((1-h)*(a*F('.914')+b*F('.734'))-
            a*F('.8518')-b*F('.6132')+v*b0)
assert witness(12,4,9,F('.9876')) < -7
assert witness(7,2,1,F('.9506')) < -6
C = F(641,125)
U = (C/5)**5
assert R*U < 1
assert F(175,204) > F(6,7) and F(6,7)**5 > F(23,50)
assert c**5 < F(6,5) and 1-F(6,5)*(1-F(23,50)) > F(7,20)
assert 11*F(7,20)**2 > 15*F(7,25)**2

# Ordinary polynomials, coefficients low to high.
def add(a,b): return [x+y for x,y in zip_longest(a,b,fillvalue=0)]
def scale(a,s): return [c*s for c in a]
def times(a,b):
    out=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): out[i+j] += x*y
    return out
def power(a,n):
    ans=[F(1)]
    for _ in range(n): ans=times(ans,a)
    return ans

for A,Z,N in [(F(1,4),F(1,3),3),(F(1,3),F(1,2),2),(F(1,2),F(1),1)]:
    w=[A,Z-A]; i=w[:]; v=scale(power(w,3),F(2,3))
    for l in range(1,N+1):
        h=add([F(1,4)],scale(w,F(-l,4)))
        i=add(i,h)
        v=add(v,add(scale(times(w,power(h,2)),2),scale(power(h,3),F(-4,3))))
    G=add(times(power(w,2),i),scale(v,-1))
    M=power(scale(i,F(25,17)),5)
    S=add([1-U],scale(M,U))
    Q=add(times(power(S,3),i),scale(times(M,G),-F(12,5)*U))
    assert len(Q)==17
    b=[sum((Q[j]*F(comb(k,j),comb(16,j)) for j in range(k+1)),F(0))
       for k in range(17)]
    assert min(b)>F(1,250)
    print(f"{A}..{Z}: 17 positive, minimum at {b.index(min(b))}, {float(min(b)):.15g}")
