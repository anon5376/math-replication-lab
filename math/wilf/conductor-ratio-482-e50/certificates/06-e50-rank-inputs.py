
from fractions import Fraction as F
E=(5*10**10); Q=F('4.82'); B=F(211475,10**8); C=F(271442,10**9); J=F(45987,10**6)
eta=F(3385,10**7); p=F('.185'); A=F('.368'); Pi=F(355,113)
assert E*B**4>=1 and E*C**3>=1 and E*J**8>1
other=6*Q/E+B**2
assert 5*(1-other)>Q and other+4*J<p and (Q/5)**5*120<4**4
assert ((Q-4*(1-p))/5)**5*120/(24*(1-p))<A**4
pre=F('.000784')
assert other+A*B<pre
assert ((4*(1-pre)/Q)*(1-F(1,E)))**4/24>F(1,100)
assert ((Q-4*(1-pre))/5)**5*120/(24*(1-pre))<F('.16')**4
other=(6*Q+100)/E
assert other+F('.16')*B<eta

# Same omitted real grid. The actual W_j error is sharper than 2 eta.
pilo=F(333,106); eps=F(412,10**6); rem=eta/(1-eta)
mesh=F(16,E**3)/(1-eta)
assert (eps-mesh)**2>rem**2*(1+(2/pilo)**2)
assert eps>rem*(1+2/(3*pilo))+mesh

assert Q*other/(1-eta)<F(412,10**6)
print('E=5*10^10 real rank, height and Fourier margins on the narrow positive chart')

C=F(271442,10**9);m4=E**3; m3=F(E**3,15); K=F(164755,10**7)
FEPS=F(412,10**6);HTEPS=F(126,10**10);IEPS=F(2248,10**5);HEPS=F(4496,10**5)
assert E*K**6>=1 and F(44,E)+4*K+4*C<F('.068')
assert 1/(6*(1-F('.068')))<F('.2') and (Q/4)**4*24<4**3
assert Q*other/(1-eta)<HTEPS
lam=F(4,3);G=lam*Q*B;CH=Q*B/lam**3; al=eta+G+1/F(m4)
assert al<7*B and al+CH<10*B and G<7*B
assert 2*Q**4<11**3 and F(33,2)+98*K<19*(1-eta) and 60+Q**4/100<66
assert (Q-4)/9<5-Q and 2*(F('4.75')-4)/9<5-F('4.75')
assert Q**4<(F('.25')-al)*14**3 and Q**4<(F('.02')-al)*45**3
loss=2*eta+other+G+CH+14*C+50/F(m4)
low=eta+2*other+G+CH+45*C+50/F(m4)
assert loss<IEPS and 2*loss<HEPS
assert low<F('.031') and 2*low<F('.062')
assert (IEPS+HTEPS)/4<F(563,10**5) and (F('.031')+HTEPS)/4<F(776,10**5)
assert F('.76')*(((Q+8)/3+HTEPS+IEPS)/F(251,250))**4<256
assert ((Q+8)/3+HTEPS+IEPS)/4<F('1.074')
assert F('.879')*F('4.13101')**4<256
assert Q+2-F(3,2)*F(251,250)*F('4.13101')+F(3,2)*(HTEPS+IEPS)<F('.635')
r=F('.95')
assert F('.475')**4>1-r+FEPS
assert r*F(7,11)-(1-r+FEPS)>((1+F('.475'))/2)**2
assert r*F('4.05')**4<256 and F('4.05')*F(251,250)*(1-eta)>F('4.06')
assert (F('4.75')+8)/12+(F('.031')+HTEPS)/4<(Q+8)/12+F(2551,10**6)
print('true height, upper I/H, lower I/H',float(Q*other/(1-eta)),float(loss),float(2*loss),float(low),float(2*low))
# Keep the actual word proof, with real omitted grid.
Pilo=F(333,106)
b0,b1=F(3,4),F(82,100)
amin,amax=F(5,16),F(33,100)
sina,cosa=F(862,1000),F(508,1000)
sinlo=lambda c: Pilo*c-(Pi*c)**3/6
sinhi=lambda c: Pi*c-(Pilo*c)**3/6+(Pi*c)**5/120
coshi=lambda c: 1-(Pilo*c)**2/2+(Pi*c)**4/24
assert coshi(F(1,2)-amax)<sina and sinlo(F(1,2)-amax)>cosa
assert sinlo(F(26,100))>F(725,1000) and sinhi(F(26,100))<F(731,1000)
assert coshi(F(26,100))<F(69,100) and F(69,100)/Pilo<F(22,100)
slope=Pilo*cosa
u0=F(1,4); safety=F(2,100)
assert 0<F(7,16)<F(1,2)<F(74,100)<1
assert (3*b0-F(1,2))/4+u0>F(1,2) and (3*b1-F(1,2))/4+1<F(3,2)
aux=lambda u:-4*sina+slope*(b0+u)
assert aux(u0)-safety<=-3*sina+F(725,1000) and -3*sina+F(731,1000)<=aux(u0)
H_im=(-(4*sina+safety)*u0+slope*(b0*u0+u0*u0/2)-3*sina*(1-u0)-F(22,100))/4
# The very-tall-cutoff real slot lower sine function is negative everywhere.
# Missing grid rows therefore only remove negative contributions.
assert aux(u0)-safety<0 and -3*sina+1<0
assert (H_im-F(10,m4))/(1-eta)>-F(67,100)
r=F(796,1000); first=F(76,100);ap=F(97,1000);trans=first*(1-ap*ap/2)
assert -F(67,100)*r-(1-r)>-trans
assert (b1+1)/3-amin<amax
assert r*(2*cosa-2)/4-(1-r)>-trans
assert (Pi*amax)**3/6<1 and 1-r+r*(Pi*amax)**3/6+Pi*eta/(8*(1-eta))<trans
assert E>=524288 and F(6*E-1,7)*(F(6*E-1,7)-1)*(F(6*E-1,7)-2)/6>m3

print('upper hard scalar and physical first margins passed at 5*10^10')

