"""Independent counts and direct membership controls for the m=50 proof."""
from collections import Counter
from itertools import permutations
from math import gcd, perm
M = 50
partitions = Counter()
chains = set()
for g in (1, 2, 5, 10, 25):
    for tail in permutations(set(range(1, M)) - {g}, 3):
        R = (g,) + tail
        h1 = gcd(g, R[1])
        h2 = gcd(h1, R[2])
        if gcd(h2, R[3]) != 1:
            continue
        ch = (g, h1, h2, 1)
        chains.add(ch)
        rank = ch.index(1) + 1
        if tuple(sorted(R[rank:])) != R[rank:]:
            continue
        if rank == 4:
            key = "last"
        elif g == 25:
            key = "order2"
        elif sum(x & 1 for x in R) == 1:
            key = "soleOdd"
        elif rank == 3 and g == h1 == 10 and (R[2] - R[3]) % 10 == 0:
            key = "shared"
        else:
            key = "mesh"
        partitions[key] += 1
assert len(chains) == 19
assert perm(49, 4) - perm(24, 4) - perm(9, 4) + perm(4, 4) == 4_827_000
assert partitions == {"last": 31750, "order2": 57960, "soleOdd": 47399, "shared": 240, "mesh": 137672}
assert sum(partitions.values()) == 275021

def aperture(gens):
    member = [True]
    run = 0
    w = [0] + [None] * 49
    while run < 50:
        t = len(member)
        yes = any(t >= a and member[t-a] for a in gens)
        member.append(yes)
        if yes and w[t % 50] is None:
            w[t % 50] = t
        run = run + 1 if yes else 0
    c = len(member) - run
    return c, 5 * sum(member[:c]) - c, w

c, W, actual = aperture((50, 52, 54, 55, 57))
assert (c, W, actual[10]) == (404, 521, 110)
_, _, even_only = aperture((50, 52, 54, 55))  # The 55 pair is already a real carry.
assert even_only[10] == 110
even_cost = next(52*i+54*j for i,j in sorted(((i,j) for i in range(50) for j in range(50)), key=lambda ij: 52*ij[0]+54*ij[1]) if (52*i+54*j)%50 == 10)
assert even_cost == 160
assert max(aperture((50, 75, 76, 80, 83))[2]) == 398
print("m50 independent counts and literal membership", dict(partitions), (c, W))
