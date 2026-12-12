from fractions import Fraction as F
Q=F("4.700"); q=F("4.695"); E=50_000_000
eta=F(".001545"); rho=F(".884"); T=F("1.05005")
ell=F(".08739"); B=F(".000181")
tall=2*(q-4)/3-ell
remaining=Q-4*T*(1-eta)-tall
assert tall>F(".3759") and remaining<F(".13035")
assert remaining**5<625*B**4*E*(1-eta)/rho
alph=(6*Q+100)/E
assert alph+B<F(".000184")
assert 2*(alph+B)+F(1,10**10)<F(".00057")
assert (F("1.0041335")/F("1.05020"))**4>F(".835")
print("true mark/shadow global quintic omission cap",float(tall),float(remaining),float(alph+B))

assert 625*E*(1-eta)/rho>100**5*B
assert 100-4*F("1.0802")>2
pl=F(333,106); mesh=F(1,10**10)
for cap,err in [(F(".000184"),F(".000225")),(F(".000283"),F(".000345"))]:
    J=cap/(1-cap)
    assert err>J*(1+2/(3*pl))+mesh and (err-mesh)**2>J**2*(1+(2/pl)**2)
assert (F("1.0041335")/F("1.05035"))**4>F(".83527")
