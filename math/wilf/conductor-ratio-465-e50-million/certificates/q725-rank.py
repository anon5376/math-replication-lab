import ast,hashlib,sys
from fractions import Fraction as F
from pathlib import Path

# Bytes of the preceding certified wide/rank calculator. Do not run its old
# driver on this chart: load the already proved scalar formulas and dual data.
old=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(old).hexdigest()=="6bf625bea593c9ba6fb4743632f3bc9f0b4ac535b12add818e3d61970044b33a"
src=old.decode()
pref=src.split("\nraw=scalar",1)[0]
for a,b in [
    ('Q=F("4.720")','Q=F("4.725")'),('range(4715,4720)','range(4720,4725)'),
    ('eta=F(".001602")','eta=F(".001620")'),('rel=F(".001947")','rel=F(".001974")'),
    ('F(".001704")','F(".001730")')]:
    assert pref.count(a)==1;pref=pref.replace(a,b,1)
ns={};exec(compile(pref,"Q725 exact inherited scalar formulas","exec"),ns,ns)
assert ns["Q"]==F("4.725")
E,Q,G,alpha,m4,Pu,Pl=(ns[k] for k in ("E","Q","G","alpha","m4","Pi","Pl"))
scalar,recharge,reload=(ns[k] for k in ("scalar","recharge","reload"))
# The two prior exact dual coefficient sets use identical formulas.
ray=[ast.literal_eval(m.value.args[0].args[0]) for m in ast.parse(src).body
 if isinstance(m,ast.Expr) and isinstance(m.value,ast.Call) and getattr(m.value.func,"id","")=="exec"]
assert len(ray)==2

def wide(R,T,error,eta,k):
    r,t,er,ee=map(F,(R,T,error,eta));rem=ee/(1-ee);mesh=4*Pu/(m4*(1-ee))
    assert er>rem*(1+2/(3*Pl))+mesh
    assert er>mesh and (er-mesh)**2>rem**2*(1+(2/Pl)**2)
    p=ray[k].splitlines(); assert p[1].startswith("UQ=F(") and p[2].startswith("err=F(")
    p[1]=f"UQ=F('4.725'); R=F('{R}'); c=F('{T}')";p[2]=f"err=F('{error}')"
    print("actual same-grid ray",R,T,error,eta,flush=True)
    exec(compile("\n".join(p),"Q725 exact same-grid ray","exec"),{})

def test(nu,t0,loss,plain,match):return scalar(*map(F,(nu,t0,loss,plain,match)),True)
stage=sys.argv[2]
assert stage in ("before-absolute","after-absolute")
if stage=="before-absolute":
    raw=test("4.045","1.084",".094","1.083721","1.083452")
    wide(".885","1.083452",".001974",".001620",0)
    assert (4*(1-ns["eta"]))**4>F(".885")*F("4.06")**4
    assert F(".885")*F("1.0310")**4<1
    recharge(F("1.0310"),raw,F(".885"),F(".000350"))
    assert alpha+F(".000350")<F(".000353")
    reload(F(".000353"))
    once=test("4.06","1.083452",".092","1.083267","1.083208")
    wide(".884","1.083208",".000430",".000353",1)
    # The preceding signed entropy and lower-density terminal certificates
    # have genuine eta scope .001545, terminal density through .875.
    # Verify the higher-density piece without assuming a later eta bound.
    assert F(".000353")<F(".001545")
    wide(".875","1.05005",".000430",".000353",0)
    from math import factorial
    assert sum(F(".0165")**j/factorial(j) for j in range(5))>G**4
    assert (G/F("1.05005"))**4>F(".83623")
    assert 4*(1-ns["eta"])*F("1.05005")>F("4.14")
    recharge(F("1.05005"),once,F(".884"),F(".000190"))
    assert alpha+F(".000190")<F(".000193")<F(".000283")
    reload(F(".000193"))
    twice=test("4.14","1.083208",".090","1.082800","1.082768")
    assert (G/F("1.05035"))**4>F(".83527")
    wide(".875","1.05035",".000235",".000193",0)
    recharge(F("1.05035"),twice,F(".884"),F(".000187"))
    assert alpha+F(".000187")<F(".000190")
    reload(F(".000190"))
    final=test("4.14","1.082768",".090","1.082800","1.082767")
    assert 625*E*(1-ns["eta"])/F(".884")>100**5*F(".000187")
    rw=F(".9697")
    assert rw**4>F(".884") and (G/F("1.082767"))**4>F(".7396")
    independent=4*G*(1-alpha)/rw+min(q[4] for q in final)
    assert independent>F("4.533")
    print("prior absolute inputs", "eta<=.000190", ".7396<rho<.884", "1.05035<t<1.082767", "nu>4.533",flush=True)
else:
    # This stage is conditional on the intervening independent absolute score.
    reload(F(".000190"))
    once=test("4.687","1.082767",".081","1.080631","1.080600")
    recharge(F("1.05035"),once,F(".884"),F(".0001674"))
    assert alpha+F(".0001674")<F(".000170")
    reload(F(".000170"))
    test("4.687","1.080600",".081","1.080625","1.080600")
    wide(".881","1.080600",".000207",".000170",1)
    assert (G/F("1.080600"))**4>F(".7456")
    assert 625*E*(1-ns["eta"])/F(".881")>100**5*F(".0001674")
    print("feedback inputs","eta<=.000170",".7456<rho<.881","1.05035<t<1.080600","nu>4.687",flush=True)
