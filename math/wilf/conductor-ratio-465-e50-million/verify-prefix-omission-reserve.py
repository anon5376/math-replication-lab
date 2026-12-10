from fractions import Fraction as F
from math import factorial
PL=F(333,106)
zeta=F(".715")/4-F(3,8)+3*F(".566")/(2*PL)
assert zeta<F(".07401")
assert F(".105")-(F(".715")-2*F(".300"))/3==F(1,15)
assert 4+2*F("5.15")/16<6

def cos_upper(x):
    assert F(0)<=x<F(2)
    return sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(11))

def extra(h):
    return F("5.15")*min(F(1,16),(3*h+F(".07401"))**2/3)

# Cosine decreases throughout the cited domain; the clipped quadratic
# increases. Nothing uses a floating evaluation or a pointwise sample.
M=512
l=F(1,15);r=F(".24");high=F(0)
for i in range(M):
    a=l+(r-l)*i/M;b=l+(r-l)*(i+1)/M
    U=(1+cos_upper(2*PL*a))*(3+extra(b))
    assert U<6, (a,b,U)
    high=max(high,U)
assert high<F("5.99")
print("cited old prefix combined 3-slot upper",float(high),"strict reserve",float(6-high))

# The optional file arguments audit the actual frozen core sources. In
# each source phasecut has one sentinel below -.566, namely -.65.
# It is outside every raw band, and every appended MATCH cutoff
# has magnitude at most .566. The retained left sentinel is not a right
# endpoint. The stated published calls each have z_min >= .300.
import ast,hashlib,sys
from pathlib import Path

expected={
 'e5-115-4710-core.py':'6723c155fe17816a54cf513401a1e7e8a3603216fa1e7f5ad352e1e96757e034',
 'e5-122-4715-higher-real-core.py':'e148ae132020fa5205621d0860b2f6c2a99deccaf581a71df2d36baee56db9df',
 'e5-123-4715-real-core.py':'9fcba10f23485e3b62af68c98a326f63d0deed86b0ea0a88502f2905e75ba9a0',
}
def val(a):
    if isinstance(a,ast.Constant):
        return a.value
    assert isinstance(a,ast.Call) and isinstance(a.func,ast.Name) and a.func.id=='F'
    return ast.literal_eval(a.args[0])
def literal_list(a):
    if isinstance(a,ast.ListComp):
        return ast.literal_eval(a.generators[0].iter)
    assert isinstance(a,ast.Call) and isinstance(a.func,ast.Name) and a.func.id=='list'
    return ast.literal_eval(a.args[0].args[1])
def assignments(tree,*names):
    for n in ast.walk(tree):
        if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in names:
            yield (n.targets[0].id,n.value)
def audit(fname):
    p=Path(fname); body=p.read_bytes()
    assert hashlib.sha256(body).hexdigest()==expected[p.name]
    tree=ast.parse(body)
    fns={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
    vals=dict(assignments(tree,'Q','PSICO','CENTERS','MATCH_X','MATCH_X_DEEP'))
    assert F(val(vals['Q']))<=F('4.715') and F(val(vals['PSICO']))<=F('5.15')
    cc=list(map(F,literal_list(vals['CENTERS'])))
    assert F('.105')<=min(cc)<=max(cc)<=F('.24')
    matches=[F(t[-1]) for k in ('MATCH_X','MATCH_X_DEEP') if k in vals for t in literal_list(vals[k])]
    for n in tree.body:
        if isinstance(n,ast.Expr) and isinstance(n.value,ast.Call) and isinstance(n.value.func,ast.Attribute):
            f=n.value.func
            if isinstance(f.value,ast.Name) and f.value.id in ('MATCH_X','MATCH_X_DEEP') and f.attr=='append':
                matches.append(F(val(n.value.args[0].elts[-1])))
    assert matches and max(matches)<=F('.566')
    real=fns['real_core']
    ph=next(a for k,a in assignments(real,'phasecut') if isinstance(a,ast.Call) and isinstance(a.func,ast.Name) and a.func.id=='list')
    assert {F(v) for v in literal_list(ph) if F(v)<F('-.566')}=={F('-.65')}
    ds=dict(assignments(real,'bands','bands2'))
    assert max(F(t[-1]) for a in ds.values() for t in literal_list(a))<F('.65')
    assert isinstance(ds['bands'],ast.ListComp) and isinstance(ds['bands2'],ast.ListComp)
    calls=[n for n in ast.walk(fns['weighted']) if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=='true_phase_bonus']
    assert len(calls)==1
    phase=calls[0].args[6]
    assert isinstance(phase,ast.Subscript) and phase.value.id=='phase' and ast.literal_eval(phase.slice)==1
    con=next(a for k,a in assignments(fns['true_phase_bonus'],'U'))
    assert F(val(con))==F('.130') < 5-F(val(vals['Q']))
    assert b'zip(phasecut,phasecut[1:])' in body and b'zip(lowxcut,lowxcut[1:])' in body
    assert b'zl=max(zl,dl/3);zh=min(zh,dh)' in body
    assert b'(k)*zh' in body or b'if k*zh>=m' in body
    print('literal score axes',p.name,'c',min(cc),max(cc),'smallest appended cut',-max(matches))
if len(sys.argv)>1:
    assert len(sys.argv)==4 and {Path(p).name for p in sys.argv[1:]}==set(expected)
    for p in sys.argv[1:]:audit(p)
