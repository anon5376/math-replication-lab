# Exact finite 27/5 rank-five robustness and multiplicity upgrade.
from fractions import Fraction as F
E=10**150; eta=F(1,10**24); ell=F(1,10**10); loss=F(1,10**9); eps=F(1,10**7)
mlo=F(E**5,1000); Qs=F(27,5); Rs=F('.881'); cs=F(31,30); L=Rs*(cs-1); B=1-Rs*cs
assert 7*Qs<38 and 2*Qs<11
for r,c in [(5,120),(6,720)]: assert (Qs/r)**r*c<4**(r-1)
assert 6*(1-eta)>Qs and F(38,E)+F(4,10**25)<F(1,20)
assert (F(25,27))**5*F('.7')**4/120>F(1,1000)
assert F(1038,E)+F(4,10**25)<eta and F(11,10**30)<eta
assert F(54,10*10**30)+F(E,mlo)<ell-2*eta
x=(F(1,64)-eta)**2/10
assert (1-eta)*(1+x)>1
assert ell+5*(2*eta+3/mlo)<loss and 2*loss+15*eta<eps
pl,pu=F(333,106),F(355,113)
for j,V,inn,out in [(1,F('.926'),F('.8518'),F('.914')),(3,F('.790'),F('.6132'),F('.734'))]:
    assert V**5>1-Rs+2*Rs/(j*pl)+eps
    assert inn**5<2*Rs/(j*pu)-L-B*V-eps
    assert out**5>2*(1+2*eta)/(j*pl)
b0=F('.6094')
assert b0**5>L+B*b0+eps
C=F(641,125); D=F('.4'); U=(C/5)**5
assert 12*(C-5-loss)/5>F('.3')
assert F(7,12)*F('.3')-loss>F('.17') and F('.17')>F(1,6)
assert D-(C-5)+loss<F('.28') and (1+D/12+loss/5)**5<F(6,5)
assert F(175,204)-6*loss>F(6,7) and F(6,7)**5>F('.46')
assert F(1,2)**5<1-Rs and (3*eta+1/mlo**2)/(60*F(1,2)**4*F('.07')**2)<F(1,10**20)
assert 5*(1+6*loss)**4*6*loss<31*loss and (1+6*loss)**5<1+31*loss
assert 1+F(6,5)*31*loss<F('1.001') and 3*F('1.001')**2/F('.46')<7
assert 60*F('.28')**2*(6*loss+F(2,10**20))+7*31*loss<3*eps
assert F(6,5)*(1+31*loss)<2 and F(1,500)>3*eps
print('effective 27/5 quintic shadow and explicit multiplicity wedge passed')

assert F(38,E)+F(1,10**25)<eta
assert (F(31,6)-5)*150==25 and (6-F(31,6))*150/5==25

assert (1-F(1,E))**-5<1+eta/2 and F(2,1000)*10**120>1
