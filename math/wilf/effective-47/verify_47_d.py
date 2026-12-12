from fractions import Fraction as F
from math import comb
from itertools import zip_longest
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

eta=F(1,10**24); ell=F(1,10**10); loss=F(1,10**9); eps=F(1,10**7)
E=10**240; m0=F(E**3,15); Qmax=F(47,10); D=Qmax-4
t0,t1=F(127,120),F(417,400); chi=F('4.13578'); rb=F('.875')+2*eta
r0,r1=F('.847'),F('.85')+2*eta
P=F(355,113)**2; V0=F(37,1728); d0=F('.575')
def eq(x,r,t): return x**4-(1-t*r)*x-(t-1)*r-eps
assert 2*ell+4*(4*eta+10/m0)<loss
assert F(1,10**8)+5*eta<eps and loss+2*5*eta<2*loss
assert rb<(4/chi)**4 and 1-F(3,2)*(chi-4-loss-5*eta)/D<F('.71')
# Four-binomial shape check for the two intervals at the largest D.
for A,Z,N in [(F(1,3),F(1,2),2),(F(1,2),F('.71'),1)]:
 w=[A,Z-A]; i=w[:]; a2=power(w,2); a3=power(w,3)
 for l in range(1,N+1):
  h=add([F(1,3)],scale(w,F(-l,3))); i=add(i,h)
  a2=add(a2,power(h,2)); a3=add(a3,power(h,3))
 poly=add(add(scale(power(i,2),2),scale(i,-F(4,3))),
          scale(add(add(scale(times(i,a3),F(1,3)),scale(power(a2,2),-F(1,4))),
                    scale(i,-F(2,3)*V0)),-2*P*D**2))
 poly += [F(0)]*(5-len(poly)); assert len(poly)==5
 coeff=[sum((poly[j]*F(comb(k,j),comb(4,j)) for j in range(k+1)),F(0)) for k in range(5)]
 assert min(coeff)==0 and sum(x==0 for x in coeff)==1
 print('shape coefficients',A,Z,[float(v) for v in coeff])
H=F(2,3)*D*(2-2*P*D**2*V0)
assert 1+d0>F(4,3)
assert eq(d0,r0,t0)>0 and 4*d0**3>1-r0*t0 and t0*d0>t0-1
pbound=Qmax-(H-loss)/(1+d0)
assert pbound<F('4.169') and F('4.169')/(4*(1-eta))<t1
assert F('.85')-2*eta>r0
print('finite P0 bound at 4.7:',float(pbound))
rho_min=F('.79')
assert (t0+(loss+5*eta)/4)**-4>rho_min
for t,r,C,d in [(t0,r0,F('4.16954'),d0),(t1,r1,F('4.16586'),F('.56262'))]:
 assert r<(4/C)**4 and t*r<1
 l,u=F('.54'),F('.65')
 assert t*l>t-1 and eq(l,r,t)<0<eq(u,rho_min,t)
 den=4*l**3-1+t*rho_min
 assert den>0 and (t*u-(t-1))*(Qmax-C+5*eta)<den
 assert l<d<u and eq(d,r,t)>0 and 1+d>F(4,3)
 gap=H-(1+d)*(Qmax-C)
 assert gap>(F(121,100000) if r==r0 else F(202,100000))>2*loss
 print('finite branch gap:',float(gap),'even-root residual:',float(eq(d,r,t)))
