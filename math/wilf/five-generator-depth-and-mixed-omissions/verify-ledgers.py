"""Cross-check both finite searches, the 977 exact duals, and two literal controls."""
import json
from pathlib import Path

def records(path):
    rows = [json.loads(s) for s in Path(path).read_text().splitlines() if s]
    if isinstance(rows[-1], list):
        return rows[-1]
    return rows

def compare(a_file, b_file, totals, low_W):
    a_rows, b_rows = records(a_file), records(b_file)
    assert [r["m"] for r in a_rows] == [r["m"] for r in b_rows] == list(range(31,70))
    for a,b in zip(a_rows,b_rows):
        assert (a["sup"],a["first"],a["branch"],a["leaves"],a["min"]["W"]) == (
            b["supports"],b["first"],b["branches"],b["leaves"],b["min"])
        assert a["bad"] == 0 and a["under"] == a["verified"]
    assert tuple(sum(r[k] for r in a_rows) for k in ("sup","first","branch","leaves","under")) == totals
    assert min(r["min"]["W"] for r in a_rows) == low_W

def membership(gens):
    member=[True]
    run=0
    while run < gens[0]:
        t=len(member)
        yes=any(t>=a and member[t-a] for a in gens)
        member.append(yes)
        run=run+1 if yes else 0
    c=len(member)-run
    for a in gens:
        assert not any(a>b and member[a-b] for b in gens)
    g=c-sum(member[:c])
    return c,g,4*c-5*g

if __name__ == "__main__":
    compare("lower-a.jsonl","lower-b.jsonl",(11096007,77581,742437,123229,123229),51)
    compare("upper-a.jsonl","upper-b.jsonl",(11096007,695043,8550755,1788559,1662305),62)
    d=json.loads(Path("rank-five.jsonl").read_text().splitlines()[-1])
    assert d==dict(nLabels=163724925,nOrbits=3260140,nCover=977,nCoverLabels=36100,
        certified=977,branches=0,deepest=0,failControls=0)
    assert membership((34,37,39,42,93))==(144,105,51)
    assert membership((31,44,48,58,77))==(163,118,62)
    print("Exact depth ledgers, rank-five duals and literal minima agree.")
