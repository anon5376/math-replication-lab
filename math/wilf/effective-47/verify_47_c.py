from fractions import Fraction as F
from math import comb
from itertools import zip_longest

# All scale/error assertions use the worst allowed e and lower bound on m.
E = 10**240
m0, eta, ell, loss, eps, nu = F(E**3,15), F(1,10**24), F(1,10**10), F(1,10**9), F(1,10**7), F(1,10**20)
Qmax, Qmin, t0 = F(47,10), F(4), F(127,120)
C, C3, R3, R4 = F(413578,100000), F(3091,1000), F(457,500), F('.907')
ts = t0+F(1,10**8)
assert 6*Qmax<29 and 2*Qmax<10
assert (Qmax/4)**4*24<4**3 and (Qmax/5)**5*120<4**4
assert F(44,E)+F(4,10**40)+F(4,10**90)<eta
assert F(29,E)+F(1,10**120)+F(4,10**30)<eta
assert (1-eta)*5>Qmax and Qmax/(1-eta)<5
assert F(2,15)*10**160>1
assert Qmax*F(1,10**60)+F(E,m0)<ell-2*eta
assert F(10,10**60)<eta and F(16,1)/m0<eta
assert (1-F(1,E))**-4<1+eta
assert ell+4*(2*eta+3/m0)<loss
assert (t0+loss/4)/(1-eta)<ts and (R4+2*eta)*ts<1
assert (R4+2*eta)<F('.908') and F('.875')+2*eta<(4/C)**4
assert R3<(3/C3)**3

# Cubic clipped and unclipped cases.
assert ell+7*eta+2/m0<eps
assert 3*ell+9*eta+9/E+6/m0<eps
assert (3/(F('3.7')+eps))**3>F('.53')
assert F(17,10)*(3-2*F(9,10)**3)+5*eps<3
assert F(41,30)*(3-2*F('.53'))+5*eps<3
assert F(2,3)*(loss+5*eta)+F('.85')<F('.851')
assert (Qmin+2*C3-9)/3>2*eps
assert ((Qmax-3)/2-eps)/(Qmax-C3)>F('.525')
assert (3*(1-eta)/Qmax)**2>F('.40')
assert (F('.525')+F(2,3))*F('.40')>F(4,9)
assert (F('.89')+F(4,3))*F('.40')>3*F('.11')*F('1.11')
def cg(q,p,j): return (q-C3)*(p+F(2*j,3))+(3/R3)*p*(1-p)*(j-p)-F(2*j+1,2)*(q-3)
def cgp(q,p,j): return q-C3+(3/R3)*(j-2*(j+1)*p+3*p*p)
p0,p1,p2=F('.525'),F(5,6),F('.89')
assert cgp(4,p2,2)<0
pturn=F(2,3)
tangent=cg(4,p0,1)+max(0,cgp(4,p0,1))*(pturn-p0)
assert cg(Qmax,p1,1)==cg(4,p1,1)
ends=[tangent,cg(4,pturn,1),cg(4,p1,1),cg(Qmax,p2,1),cg(4,p2,2)]
assert max(ends)<-F(99,10000)<-10*eps
print('finite rank, seed and cubic checks pass:',[float(p) for p in ends])
