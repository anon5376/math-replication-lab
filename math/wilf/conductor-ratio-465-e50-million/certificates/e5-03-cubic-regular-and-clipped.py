
from fractions import Fraction as F
E=5*10**7; Q=F("4.82"); G=F(7547,7500); R=F(".9125"); k=F("3.11233")
C=F(".002714418"); B=F(".011892072"); J=F(".052100074")
p=F(".219260"); eta4=F(".0015271"); eta=F(".002605")
m0=F(E**3,15); he=F(177,E); mesh=2/m0; guard=F(1,10**10)
assert E*C**3>1 and E*B**4>=1 and E*J**6>=1 and F(44,E)+4*J+4*C<p
mr=1/(6*(1-p))
def tube(q,j,m):
 return (q/j)**j*(24 if j==4 else 120)*m
for q,a,b,l in [(F(4),F(".53270"),F(".56603"),eta4),(Q,F(".91032"),F(".93541"),eta)]:
    d=q-3*(1-p)
    assert tube(d,4,mr)<a**3 and tube(d,5,mr)<b**4
    assert F(44,E)+a*C+b*B*B<l
m=(eta-eta4)/(Q-4)
# The true upper-coefficient functions in q are powers 4/3 and 5/4,
# both convex here. Their combined upper chord justifies the different net losses.
def etaU(q):return eta4+m*(q-4)
assert 2*R*eta+4*F(355,113)/m0<F(".0049")
assert k**3*R<(3*G)**3
assert 5*(1-6*Q/E-B*B)>Q
assert E>524288 and F(6*E-1,7)*(F(6*E-1,7)-1)*(F(6*E-1,7)-2)/6>m0
assert k*(1-eta)>3 and ((Q+3)/2+eta+mesh)/(1-eta)<4
assert F(".2")*(1-eta)>C*C
assert max(Q,F("1.05")*4)*C+F(15,E**2)<3*(1-eta) # L < true low shadow cardinality
DG=lambda q:etaU(q)+mesh
DH=lambda q:DG(q)+q*C
EL=lambda q:DH(q)+guard
DU=lambda q,p:DG(q)+p*q*C
TR=lambda q,p:EL(q)+F(2,3)*(DG(q)+2*DU(q,p)+he)
# Genuine clipped quota has the same-r height coupling.
d1=EL(Q)+DH(Q)+he;d2=he+3*R*(eta+EL(Q)+mesh)
J0=(3*G)**3; a=F("3.435")
fl=lambda q,x:(q-x)*(3-2*J0/x**3)
dl=lambda q,x:-3+6*J0*q/x**4-4*J0/x**3
assert 3<k<a<Q and 3-2*J0/k**3>0
cl=fl(Q,a)+max(dl(Q,a)*(3-a),dl(Q,a)*(Q-a))+3*d1+(Q-3)*d2
assert cl<3

# Regular branch: once the actual high color is known, every earlier pair can
# extend to a top only along that true high color. Pay p times the earlier quota.
def e(q,p,j):return (j+1)*DH(q)+j*TR(q,p)+he
p0,p2=F(".523"),F(".857")
p1=(F(5,6)-5*m-3*C)/(1+F(4,3)*C)
assert p0<F(2,3)<p1<p2<1
assert (4+2*k-9)/3>TR(Q,F(1))
assert min(((q-3)/2-DH(q)-he)/(q-k) for q in (4,Q))>p0
rl=F(".386")
assert (3*G*(1-eta)/Q)**2>rl
assert (p0+F(2,3))*rl>F(4,9)
assert (p2+F(4,3))*rl>3*(1-p2)*(2-p2)
def cg(q,p,j):
 return (q-k)*(p+F(2*j,3))+3/R*p*(1-p)*(j-p)-F(2*j+1,2)*(q-3)+e(q,p,j)
def cgp(q,p,j):
 return q-k+(3/R)*(j-2*(j+1)*p+3*p*p)+F(4*j,3)*q*C
assert cg(Q,p1,1)==cg(4,p1,1)
assert 1-F(7,6)+9*m+(5+F(8,3))*C<0
assert cgp(4,p2,2)<0 and cgp(4,1,2)<0
turn=F(2,3)
out=[cg(4,p0,1)+max(F(0),cgp(4,p0,1))*(turn-p0),cg(4,turn,1),cg(4,p1,1),cg(Q,p2,1),cg(4,p2,2)]
assert max(out)<0
print("E5e7 closed cubic tails and clipped",float(3-cl),list(map(float,out)),flush=True)

# Actual Q<=4 has no quintic. Its reloaded pre-seed is used in the literal 3m shelf.
first=F(".0014469"); pre=F(".0005663")
assert tube(4-3*(1-p),4,mr)<F(".53270")**3
assert F(35,E)+F(".53270")*C<first
assert tube(4-k*(1-first),4,R/6)<F(".20830")**3
assert F(35,E)+F(".20830")*C+mesh<pre
assert (1-pre)*k-pre>(F("3.21")+3)/2
assert F(".2")*(1-pre)>C*C
rho4=F(".95"); etaQ=20/F(E)+B*B
assert (1-etaQ)**4>rho4
err=2*etaQ+4*F(355,113)/m0
assert F(".474")**4>1-rho4+err and rho4*F(7,11)-(1-rho4+err)>((1+F(".474"))/2)**2
print('actual depth cubic reload and distinct quartic depth gate',float(pre),float(etaQ),flush=True)
