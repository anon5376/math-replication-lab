from collections import Counter
from itertools import permutations
from math import gcd

m=45
rows=Counter()
for g in (1,3,5,9,15):
    for b,c,d in permutations([r for r in range(1,m) if r!=g],3):
        R=(g,b,c,d)
        chain=[]; h=m
        for r in R:
            h=gcd(h,r); chain.append(h)
        if h!=1:
            continue
        j=chain.index(1)+1
        if (j==1 and not b<c<d) or (j==2 and not c<d):
            continue
        rows[tuple(chain)]+=1
assert len(rows)==21 and sum(rows.values())==199637
by_rank=Counter()
for chain,n in rows.items():
    by_rank[chain.index(1)+1]+=n
assert sum(by_rank[j] for j in (1,2,3))==182573 and by_rank[4]==17064
print("Independently verified all 199,637 normalized roles across 21 gcd chains.")
