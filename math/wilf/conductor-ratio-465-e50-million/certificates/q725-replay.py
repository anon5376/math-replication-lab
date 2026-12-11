import argparse
import base64
import hashlib
import json
import subprocess
import sys
import zlib
from fractions import Fraction as F
from pathlib import Path

a=argparse.ArgumentParser()
a.add_argument("--manifest",default=str(Path(__file__).with_name("q725-replay.json")))
a.add_argument("--group", action="append", default=[])
a.add_argument("--verify-inputs-only",action="store_true")
s=a.parse_args()
manifest=Path(s.manifest).resolve()
base=manifest.parent
m=json.loads(manifest.read_text(encoding="utf-8"))
files=m["source_sha256"]
assert all(Path(k).name==k and k.endswith(".py") for k in files)
for file,sha in files.items():
    assert hashlib.sha256((base / file).read_bytes()).hexdigest()==sha, file

# Declared closed cover; its interval comparisons must also be replayed.
rect=[tuple(map(F,x[1:])) for x in m["closed_rectangle_cover"]]
rl,rh,zl,zh=map(F,(".7456",".881",".236",".725"))
cuts=lambda a,b,i:sorted(set([a,b]+[r[j] for r in rect for j in (i,i+1) if a<r[j]<b]))
rr,zz=cuts(rl,rh,0),cuts(zl,zh,2)
for a,b in zip(rr,rr[1:]):
    for c,d in zip(zz,zz[1:]):
        assert any(l<=a<b<=h and p<=c<d<=q for l,h,p,q in rect),(a,b,c,d)
assert F(".236")<(F("4.720")-4)/3 and F(".725")==F("4.725")-4
print("exact declared rational seams cover",len(rr)-1,"by",len(zz)-1,"cells",flush=True)
if s.verify_inputs_only:raise SystemExit

def arg(x):
    if x.startswith("@pack:"):
        name=x[6:]
        assert name in files
        return base64.b64encode(zlib.compress((base / name).read_bytes(), 9)).decode()
    return x

n=0
for call in m["calls"]:
    if s.group and call["group"] not in s.group:continue
    file,*params=call["argv"]
    assert file in files
    print("running",file,*params,flush=True)
    command=[sys.executable,"-I","-B",file,*map(arg,params)]
    if "literal_true_rows" in call:
        p=subprocess.run(command,cwd=base,check=True,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(p.stdout,end="",flush=True)
        selected=[x for x in p.stdout.splitlines() if x.startswith("typed true shared mass/phase frontier ")]
        assert len(selected)==call["literal_true_rows"]
        assert all("(True," in x and "(False," not in x for x in selected)
    else:
        subprocess.run(command,cwd=base,check=True)
    n+=1
assert n
print("verified",n,"exact invocations",flush=True)
