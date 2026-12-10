"""Replay the exact finite Wilf certificate with the Python standard library."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from json import loads
from pathlib import Path
from zlib import decompress
import sys

class Reader:
 def __init__(self,b):self.b=b;self.pos=0
 def item(self):
  assert self.pos<len(self.b), "missing coverage event"
  q=self.b[self.pos];self.pos+=1;return q
 def uint(self):
  s=0
  for j in range(12):
   n=self.item();s|=(n&127)<<(7*j)
   if n<128:return s
  raise AssertionError("broken proof-packet varint")
 def piece(self):
  n=self.uint(); old=self.pos; self.pos+=n
  assert self.pos<=len(self.b)
  return Reader(self.b[old:self.pos])
 def y(self,n):
  s=self.uint()
  assert 0<s<=n; a=[0]*n; l=-1
  for _ in range(s):
   i=self.item();v=self.uint()
   assert l<i<n and v>0; a[i]=v;l=i
  return tuple(a)
 def done(self):assert self.pos==len(self.b), ("unused tail",self.pos,len(self.b))



SOURCE = "lib/parent_graph.py"
PROXY = "numeric/08-quartic-structural-proxy.py"
SLABS = ("4700", "4850", "5000", "5050", "5250", "5350", "5400")
EXPECTED = (153, 186, 199, 251, 266, 263, 258)

def digest(data):
    return sha256(data).hexdigest()

def check_manifest(root):
    seen = set()
    for line in (root / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        checksum, filename = line.split("  ", 1)
        assert len(checksum) == 64 and filename not in seen
        assert "\\" not in filename
        assert all(p not in ("", ".", "..") for p in filename.split("/"))
        assert digest((root / filename).read_bytes()) == checksum, filename
        seen.add(filename)
    return seen

def run_arithmetic(root, inventory):
    checks = sorted(p for p in inventory if p.startswith("numeric/") and p.endswith(".py"))
    assert len(checks) == 13
    for source in checks:
        print("checking", source, flush=True)
        ns = {"__name__": "exact_arithmetic"}
        exec(compile((root / source).read_bytes(), source, "exec"), ns)
        if source == PROXY:
            assert (ns["n"],ns["depthmax"]) == (240501,48)
    src = (root / PROXY).read_text(encoding="ascii")
    anchor = "ROOT=((F(1),F('1.4'))"
    assert src.count(anchor) == 1
    for lo, hi, count, depth in (("7/10","17/20",431,19),("17/20","1",5949,25)):
        sub = src.replace(anchor, f"ROOT=((F('{lo}'),F('{hi}'))")
        ns = {"__name__": "exact_arithmetic"}
        exec(compile(sub, PROXY + " (lower conductor)", "exec"), ns)
        assert (ns["n"],ns["depthmax"]) == (count,depth)

def verify_slab(root, ns, record):
    ident, lower, upper, trail = (record[x] for x in ("id","lower_D","upper_D","file"))
    F=ns["F"]; linked=ns["linked_filter"]; split=ns["split4"]
    graph=ns["graph_box"]; gap=ns["graph_gap"]; rows=ns["NGR"]
    dl,dh = F(lower),F(upper)
    assert F(7,10)<=dl<=dh<=F(7,5)
    assert 2*ns["eta"]+2/(F(2,243)*10**480)<ns["small"]
    kl,kg,kh=ns["KLOW"],ns["KGATE"],ns["KHI"]
    basic=1-(kl-4)/dh
    assert (F(1,3)-F(1,10**6))/basic>F(".36")
    assert (F(5,9)-F(1,10**6))/basic>F(".61")
    assert F(1,4)<=min(F(1),1/dl)
    def make_root(k):
        return ((dl,dh), k, (F(1,4),min(F(1),1/dl)), (F(".36"),F(1)), (F(".61"),F(1)))

    compressed = (root / trail).read_bytes()
    assert digest(compressed)==record["compressed_sha256"]
    raw = decompress(compressed)
    prefix = f"W{ident}G1".encode("ascii")
    assert len(raw)==record["bytes"] and digest(raw)==record["decoded_sha256"]
    assert raw.startswith(prefix)
    proof = Reader(raw[len(prefix):])

    # Regenerate the entire top of the tree. No box is described by the tape.
    todo = [(make_root((kl,kg)),0,True),(make_root((kg,kh)),0,False)]
    pre={g:Counter() for g in (False,True)}; work=[]
    while todo:
        box,d,g=todo.pop(); pre[g]["visited"]+=1
        narrowed=linked(box,g)
        if narrowed is None:
            pre[g]["linked"]+=1
            continue
        if d==8:
            pre[g]["frontier"]+=1
            work.append((narrowed,d,g))
            continue
        todo.extend((child,d+1,g) for child in split(narrowed))
    assert proof.uint()==len(work)==record["frontier"]

    # Record 0 is a bisection, 1 a new sparse nonnegative integer dual,
    # and 2..5 an index into this task's four most recent new duals.
    # A linked rejection uses no event; both the frame and the tape must end.
    counts={g:Counter() for g in (False,True)}; maxdepth=0
    for task,(box,d,g) in enumerate(work,1):
        frame=proof.piece(); queue=[(box,d)]; recent=[]
        while queue:
            box,d=queue.pop()
            maxdepth=max(maxdepth,d); counts[g]["visited"]+=1
            narrowed=linked(box,g)
            if narrowed is None:
                counts[g]["linked"]+=1
                continue
            tag=frame.item()
            if tag==0:
                queue.extend((child,d+1) for child in split(narrowed))
                continue
            if tag==1:
                prices=frame.y(rows)
                recent.insert(0,prices); del recent[4:]
                counts[g]["fresh"]+=1
            else:
                assert 0<=tag-2<len(recent)
                prices=recent[tag-2]
                counts[g]["reuse"]+=1
            assert gap(graph(narrowed,g),prices)>0, (ident,task,d,ns["compact"](narrowed))
        frame.done()
    proof.done()

    nodes=leaves=0
    for g in (False,True):
        a,b=pre[g],counts[g]
        inv=a["visited"]+b["visited"]-a["frontier"]
        l=a["linked"]+b["linked"]+b["fresh"]+b["reuse"]
        assert inv==2*l-1
        nodes+=inv; leaves+=l
    assert (nodes,leaves,maxdepth)==(record["boxes"],record["leaves"],record["depth"])
    print(f"PASS Q=[{4+dl},{4+dh}]: {len(work)} tasks, {nodes} boxes, "
          f"{leaves} leaves, depth {maxdepth}",flush=True)
    for key in ("graph_geom","graph_windows","graph_pools","cap_tuple"):
        ns[key].cache_clear()
    return nodes,leaves

def main(root=None,argv=None):
    if sys.flags.optimize:
        raise RuntimeError("Exact verification requires assertions; do not use -O.")
    if root is None:
        root=Path(__file__).resolve().parent
    p = ArgumentParser(description=__doc__)
    p.add_argument("--arithmetic-only",action="store_true",
                   help="check numeric lemmas, but do not certify the full interval")
    args=p.parse_args(argv)
    inventory=check_manifest(root)
    assert {"README.md","replay.py",SOURCE,PROXY,"data/packets.json"} <= inventory
    run_arithmetic(root,inventory)
    if args.arithmetic_only:
        print("Arithmetic lemmas checked; graph interval not replayed.")
        return
    packet=loads((root / "data/packets.json").read_text(encoding="ascii"))
    assert tuple(r["id"] for r in packet)==SLABS
    assert tuple(r["frontier"] for r in packet)==EXPECTED
    cursor=Fraction(7,10)
    ns={"__name__":"exact_parent_graph"}
    exec(compile((root / SOURCE).read_bytes(), SOURCE, "exec"),ns)
    totals=[0,0]
    for record in packet:
        assert record["file"] in inventory
        assert cursor==Fraction(record["lower_D"])<Fraction(record["upper_D"])
        cursor=Fraction(record["upper_D"])
        for k,value in enumerate(verify_slab(root,ns,record)):
            totals[k]+=value
    assert cursor==Fraction(7,5) and totals==[20452,10233]
    assert not any(x in sys.modules for x in ("numpy","scipy"))
    print("PASS: complete exact Wilf band Q in [47/10,27/5] at e >= 10^150.",flush=True)

if __name__ == "__main__":
    main()
