"""Static rational replay. The proposal solver is intentionally not imported."""
import json,sys
from pathlib import Path
from fractions import Fraction as F
from core import ROOT,verify,split
if not __debug__:raise SystemExit('assertions required')
R=Path(__file__).resolve().parent
args=sys.argv[1:]
if not args:args=[str(R/f'cover-{j}.json') for j in range(2)]
n=0;lower=None
def visit(box,t):
    global n,lower
    assert isinstance(t,list) and len(t)>0
    if type(t[0])==int:
        assert len(t)==3 and 0<=t[0]<len(box)
        for child,val in zip(split(box,t[0]),t[1:]):visit(child,val)
        return
    assert all(type(r)==list and len(r)==2 and type(r[0])==list and type(r[1])==str for r in t)
    y={tuple(k):F(v) for k,v in t}
    assert len(y)==len(t)
    p=verify(box,y)
    assert p>0,box
    n+=1;lower=p if lower is None else min(p,lower)
parts=set()
for f in args:
    t=json.loads(Path(f).read_bytes())
    assert set(t)=={'part','tree'} and t['part'] in (-1,0,1) and t['part'] not in parts
    j=t['part'];parts.add(j)
    visit(ROOT if j<0 else split(ROOT,0)[j],t['tree'])
assert parts in ({-1},{0,1}),parts
print('FULL EXACT SHARED PHYSICAL CUBIC CLOCK CONNECTOR',n,'closed boxes, strict margin >',str(lower),flush=True)
