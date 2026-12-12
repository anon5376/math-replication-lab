from collections import Counter
from itertools import permutations
from math import gcd
m=46; rows=Counter()
for g in (1,2,23):
    for b,c,d in permutations([r for r in range(1,m) if r!=g],3):
        R=(g,b,c,d); chain=[]; h=m
        for r in R:
            h=gcd(h,r); chain.append(h)
        if h!=1: continue
        j=chain.index(1)+1
        if (j==1 and not b<c<d) or (j==2 and not c<d): continue
        rows[tuple(chain)]+=1
assert rows=={(1,1,1,1):13244,(2,1,1,1):20769,(2,2,1,1):20286,(2,2,2,1):9660,(23,1,1,1):39732}
assert sum(rows.values())==103691
assert sum(rows[k] for k in rows if k[0]!=23 and k[2]==1)==54299
assert 3*(53-45)*23+264>2*17*23
print("Independently verified all 103,691 normalized roles and the rank-last positive margin.")
