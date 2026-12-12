from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json, os, subprocess

P = Path(__file__).resolve().parent
out = P / 'replay-results'
out.mkdir(exist_ok=True)
expected = {r['g']:r for r in json.loads((P/'receipt.json').read_text())}
widths = [g for g in range(1,35) if g % 3]
assert sorted(expected) == widths

def node(program,*args):
    return json.loads(subprocess.check_output(
        ['node', str(P/program), *map(str,args)], text=True))

def compute(req):
    g,a,b=req
    p=out/f'{g:02}-{a:04}-{b:04}.json'
    # Execute freshly, even if a prior run left a file.
    r=node('proof.mjs',g,a,b); r['g']=g
    assert r['accepted']==b-a and r['requested']==[a,b] and not r['fail']
    assert not any(r['numLeaf'][8:12])
    assert g >= 10 or not r['numLeaf'][13]
    u=p.with_suffix('.tmp'); u.write_text(json.dumps(r)+'\n'); os.replace(u,p)
    return r

jobs=[]
for g in widths:
    n=expected[g]['closed']
    jobs += [(g,a,min(a+48,n)) for a in range(0,n,48)]
with ThreadPoolExecutor(max_workers=4) as w:
    data=list(w.map(compute,jobs))
ledger=out/'all.ndjson'
ledger.write_text(''.join(json.dumps(r)+'\n' for r in data))
report=node('verify-roles.mjs',ledger)
assert [r['g'] for r in report]==widths
for r in report:
    e=expected[r['g']]
    assert not r['fail'] and not r['unfinished'] and r['complete']
    for k in ['closed','leaves','nodes','all','finite','directChecks','smallPriceLeaves']:
        assert e[k]==r[k], (r['g'],k)
print('All admissible widths through 34: exact role and price checks passed.')
