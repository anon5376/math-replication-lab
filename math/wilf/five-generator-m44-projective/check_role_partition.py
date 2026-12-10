from collections import Counter
from itertools import permutations
from math import gcd

# Canonical ordering is only a labeling convention for equal-role slots.
counts = Counter()
g4_first_two = Counter()
for g in (1, 2, 4, 11, 22):
    for b, c, d in permutations([r for r in range(1, 44) if r != g], 3):
        R = (g, b, c, d)
        h = 44
        for j, r in enumerate(R, 1):
            h = gcd(h, r)
            if h == 1:
                break
        else:
            continue
        if j == 1 and not b < c < d:
            continue
        if j == 2 and not c < d:
            continue
        if j == 4 and not b < c:
            continue
        counts[g, j] += 1
        if g == 4 and j == 3:
            g4_first_two[gcd(g, b)] += 1
        if g == 4 and j == 4:
            g4_first_two[4 + gcd(gcd(g, b), c)] += 1
expected = {(1,1):11480,(2,2):18040,(2,3):17600,(2,4):4180,
            (4,2):18040,(4,3):17600,(4,4):4180,
            (11,2):32800,(11,3):3200,(11,4):40,
            (22,2):16400,(22,3):20800,(22,4):4220}
assert counts == expected and counts.total() == 168580
assert g4_first_two == {2:9680,4:7920,6:3388,8:792}
assert 231*51 == 154*76 + 77
print("Independently verified all 168,580 normalized role assignments and gcd-4 splits.")
