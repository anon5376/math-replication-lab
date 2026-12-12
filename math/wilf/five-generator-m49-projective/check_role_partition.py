from itertools import permutations
from collections import Counter
from math import gcd
counts=Counter();shared=0
for g in (1,7):
    for b,c,d in permutations([r for r in range(1,49) if r!=g],3):
        R=(g,b,c,d);h=49;chain=[]
        for r in R:
            h=gcd(h,r);chain.append(h)
        if h!=1:continue
        j=chain.index(1)+1
        if (j==1 and not b<c<d) or (j==2 and not c<d):continue
        counts[tuple(chain)]+=1
        shared+=g==7 and j==3 and (c-d)%7==0
assert counts=={(1,1,1,1):16215,(7,1,1,1):43470,(7,7,1,1):9450,(7,7,7,1):840}
assert sum(counts.values())==69975 and shared==1260
for j,k in permutations(range(1,7),2):
    D={0};curr={0:0}
    for d in range(1,7):
        D=D|{(z+j)%7 for z in D}|{(z+k)%7 for z in D}
        for z in D:curr.setdefault(z,d)
    assert len(curr)==7 and sum(curr.values())<=12
assert 81*64+360>49*(41+72) and 9*71-72+43==610
print("Independent four-chain, shared-residue and prime quotient checks passed.")
