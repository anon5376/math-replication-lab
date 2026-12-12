from itertools import permutations
from collections import Counter
from math import gcd
M=48; chains=Counter(); partition=Counter(); quotient=Counter()
for g in range(1,M):
 if M%g:continue
 for b,c,d in permutations([r for r in range(1,M) if r!=g],3):
    G=(g,b,c,d);h=M;chain=[]
    for r in G:
        h=gcd(h,r);chain.append(h)
    if h!=1:continue
    k=chain.index(1)+1
    if (k==1 and not b<c<d) or (k==2 and not c<d):continue
    T=tuple(chain); chains[T]+=1
    if k==4:L="rank4"
    elif g==24:L="g24"
    elif g==16:L="g16"
    elif g==1:L="unit"
    else:
        L="residual"
        order=sum(1 for u in range(1,M) if gcd(u,M)==1 and (u-1)*g%M==0)
        quotient[T]+=1
    partition[L]+=1
assert len(chains)==86 and len(quotient)==21
assert partition=={"rank4":97312,"g24":48224,"g16":46992,"unit":15180,"residual":288816}
assert sum(partition.values())==496524
assert sum(n//sum(1 for u in range(1,M) if gcd(u,M)==1 and (u-1)*T[0]%M==0) for T,n in quotient.items())==84898
print("Independent full 86-chain inventory, disjoint role assignment and orbit count passed.")
