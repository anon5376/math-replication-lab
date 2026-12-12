from fractions import Fraction as F
E=10**150; eta=F(1,10**24); ell=F(1,10**10); loss=F(1,10**9); eps=F(1,10**7); zeta=F(1,10**6)
Qmax=F(27,5); m0=F(E**3,40); C3=F('3.091'); R3=F('.914')
assert 7*Qmax<38 and 2*Qmax<11 and Qmax/(1-eta)<6
assert (Qmax/4)**4*24<5**3 and (Qmax/5)**5*120<4**4 and (Qmax/6)**6*720<4**5
assert F(53,E)+F(5,10**25)+F(4,10**56)+F(4,10**75)<eta
assert F(38,E)+F(1,10**75)+F(4,10**37)+F(4,10**60)<eta
assert (1-F(1,E))**-4<1+eta and 16/m0<eta
assert F(11,10**37)<eta and Qmax/10**37+F(E,m0)<ell-2*eta
assert (2*F(1,40))*10**100>1
assert (Qmax+8)/12==F(67,60)
assert (((Qmax+8)/12)+loss/4)/(1-eta)<F(67,60)+F(1,10**8)
assert ell+4*(2*eta+3/m0)<loss
assert ell+8*eta+2/m0<eps and 3*ell+12*eta+9/E+6/m0<eps
assert 4*ell+15*eta+16/E+8/m0<eps
assert F(1)-eta-2/m0>F('.599') and 6-Qmax-3*ell-eta-2/m0>F('.599')
assert Qmax-1+eps<F('4.401')
assert (4/(Qmax-1+eps))**4>F('.68')
assert (Qmax-4)*(4-3*F('.68'))+6*eps<4
assert 10*ell+20*eta+30/m0<zeta
assert R3<(3/C3)**3
assert F(27,10)+1+zeta<F('3.701')
assert (1-zeta)/(Qmax-C3)>F('.43') and (F(3,2)-zeta)/(Qmax-C3)>F('.64')
assert 2-6*F('.43')+3*F('.43')**2<0

# Cubic unclipped branch at Q<=5.
q=F(5); p0,p1,p2=F('.52'),F(5,6),F('.86')
assert (1-eps)/(q-C3)>p0 and (3*(1-eta)/q)**2>F('.35')
assert (p0+F(2,3))*F('.35')>3*p0*(1-p0)**2
assert (p2+F(4,3))*F('.35')>3*(1-p2)*(2-p2)
assert (F('4.7')+2*C3-9)/3>2*eps
assert 1+F(2,3)*(loss+6*eta)<1+eps
def G(q,p,j): return (q-C3)*(p+F(2*j,3))+3*p*(1-p)*(j-p)/R3-F(2*j+1,2)*(q-3)
def Gp(q,p,j): return q-C3+3*(j-2*(j+1)*p+3*p*p)/R3
m=F(2,3)
tang=G(4,p0,1)+max(0,Gp(4,p0,1))*(m-p0)
assert Gp(4,p2,2)<0 and G(4,p1,1)==G(q,p1,1)
end=[tang,G(4,m,1),G(4,p1,1),G(q,p2,1),G(4,p2,2)]
assert max(end)<-F(2,100)<-10*eps
print("scale and cubic Q<=5 check:",[float(x) for x in end])
assert F(39,E)+F(34,10**75)<eta
assert F(38,E)+F(1,10**75)+F(19,10**37)<eta
assert F(38,E)+F(1,10**75)+F(5,10**25)+F(4,10**56)+F(4,10**75)<eta
assert (3*(1-eta)/Qmax)**3>F(6,40)
print('all carry-split and mixed-rank scale bounds passed at 10^150')
