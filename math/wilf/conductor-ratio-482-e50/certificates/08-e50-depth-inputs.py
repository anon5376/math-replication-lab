from fractions import Fraction as F
E=(5*10**10); m0=F(E**3,15); Q=F(4); C=F(271442,10**9);B=F(211475,10**8)
rough=F('.068'); first=F(895,10**7); pre=F(588,10**7)
mr=1/(6*(1-rough));K6=F(164755,10**7);assert E*K6**6>=1 and 44/F(E)+4*K6+4*C<rough
assert E*C**3>=1 and E*B**4>=1
# Q<=4 has no rank five. Genuine rank-two parents spend their own low budget.
assert ((Q-3*(1-rough))/4)**4*24*mr<F('.328')**3
assert 35/F(E)+F('.328')*C<first and 2*F('.914')*first+4*F(355,113)/m0<F(34,10**5)
R=F('.914');k=F('3.11065');G=F(7547,7500);assert R*k**3<27*G**3
assert ((Q-(1-first)*k)/4)**4*24*(R/6)<F('.216')**3
assert 35/F(E)+F('.216')*C<pre
assert 20/F(E)+B**2<pre
assert (1-pre)**4>F('.95')
r=F('.95'); assert F('.474')**4>1-r+5*pre and r*F(7,11)-(1-r+5*pre)>((1+F('.474'))/2)**2
assert (3*G*(1-pre))**3>F('3.110')**3*R
assert F(2,15)>C**2 and 3*(1-pre)>2 and 4*C+E/m0<1
lam=F(1145,10**6)
assert pre+4*C+2/m0<lam
post=pre+8*C
p0=F('.5608')
assert (1-2*p0)*F('.5')+p0*(F('.11065')-F(177,(5*10**10)))>pre+4*C+2/m0
J=F(136,10**4)
color=3*lam+4*(post+2/m0)+10*pre
unc=lam+3*(pre+4*C+2/m0)+F(177,(5*10**10))
assert color<J and unc<J and F('3.25')+unc<F('3.255')
assert 9/F('3.255')**2>F('.84')>3*(1-p0)**2
assert R*(1+F('.11065')/3)**3<G**3
print('sharper actual depth-four pre-seed via the .914 density first pass',float(pre))
print('actual depth-four color and uncolored jitter',float(color),float(unc))

