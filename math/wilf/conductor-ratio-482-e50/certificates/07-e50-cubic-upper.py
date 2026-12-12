from fractions import Fraction as F
E=(5*10**10); Qmax=F('4.82'); Qmin=F('4'); m0=F(E**3,15)
eta=F(2800,10**6); eta_pre=F(182,10**6); ell=F(1492,10**6)
Q=Qmax; C=F(271442,10**9); B=F(211475,10**8)
pre=F('.068'); A4=F('.656'); A5=F('.696'); mr=1/(6*(1-pre))
K6=F(164755,10**7);assert E*K6**6>=1 and 44/F(E)+4*K6+4*C<pre
assert E*C**3>=1 and E*B**4>=1
assert (Q-3*(1-pre))**4*24*mr/4**4<A4**3
assert (Q-3*(1-pre))**5*120*mr/5**5<A5**4
base=44/F(E)+A4*C+A5*B**2
assert base<eta_pre and base+2*Q*C<eta
assert 2*F('.914')*eta_pre+4*F(355,113)/m0<F(34,10**5)
assert eta_pre+Q*C+2/m0<ell and F(1,5)*(1-eta)>C*C
assert (F(E,E-1))**3<1+10/F(E) and 10/F(E)<eta
he=F(177,(5*10**10))
R3_pre=F('.914')
d1=ell+eta_pre+Q*C+he+2/m0
d2=he+3*R3_pre*(eta_pre+ell+2/m0)
clip=3*d1+(Q-3)*d2
C3=F("3.11065");R3=F(".914"); G=F(7547,7500)
assert R3<(3*G/C3)**3
assert (3/(Qmax-1+d1))**3>F(".48")
split=F(17,5)
assert (Qmax-3)*(3-2*(3/split)**3)+clip<3
assert (Qmax-split)*(3-2*F(".48"))+clip<3
# Actual unclipped uncolored three-slot height, baseline high, and excess j term.
dG=eta_pre+2/m0
dH=dG+Q*C; dU=dG+Q*C
d0=dG+2*dU+he # mandatory b without a seed, v,w need only the true pairs
trim=ell+F(2,3)*d0
angleloss=ell+dH+dU+he
high1=dH+he
errj=lambda j:(j+1)*dH+j*trim+he
assert (Qmax-3)/2+F(2,3)*angleloss<F(".914")
assert (Qmin+2*C3-9)/3>trim
assert ((Qmax-3)/2-high1)/(Qmax-C3)>F(".525")
low=F(".386")
assert (3*G*(1-eta_pre)/Qmax)**2>low
assert (F(".525")+F(2,3))*low>F(4,9)
assert (F(".89")+F(4,3))*low>3*F(".11")*F("1.11")
def cg(q,p,j):return (q-C3)*(p+F(2*j,3))+(3/R3)*p*(1-p)*(j-p)-F(2*j+1,2)*(q-3)
def cgp(q,p,j):return q-C3+(3/R3)*(j-2*(j+1)*p+3*p*p)
p0,p1,p2=F(".525"),F(5,6),F(".89")
turn=F(2,3)
assert cgp(4,p2,2)<0
assert cg(Qmax,p1,1)==cg(4,p1,1)
u=[cg(4,p0,1)+max(0,cgp(4,p0,1))*(turn-p0),cg(4,turn,1),cg(4,p1,1),cg(Qmax,p2,1),cg(4,p2,2)]
print("finite cubic endpoints",[float(a) for a in u],flush=True)
assert max(u[:4])<-errj(1) and u[4]<-errj(2)
print('separate actual cubic losses',float(clip),float(errj(1)),float(errj(2)))
assert E>=524288 and (F(6*E-1,7))*(F(6*E-1,7)-1)*(F(6*E-1,7)-2)/6>F(E**3,15)

