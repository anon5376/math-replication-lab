# Wilf’s conjecture for multiplicity 50 and embedding dimension five

**Theorem.** Every numerical semigroup of multiplicity 50 and embedding dimension five satisfies $W=5n-c\ge9$ at every conductor. This is not a claim about the exact normalized margin or other multiplicities.

## Disjoint physical partition

Order the four nonmultiplicity primitives by real price and record every prefix gcd. Their nonzero residues are distinct. The literal and divisor-step counts agree on 19 chains, 4,827,000 physical ordered residue supports, and 275,021 normalized marked roles. The physical compact minima C0 of the actual largest Apéry value and H0 of the first-spanning price are attained by genuine primitive tuples with independent literal membership witnesses.

Use these disjoint proof priorities:

| Case | Marked roles | W lower |
| --- | ---: | ---: |
| First spanning rank four | 31,750 | 14 |
| Cheapest gcd25, remaining lower ranks | 57,960 | 13 |
| Exactly one odd primitive, remaining roles | 47,399 | 9 |
| Cheapest gcd10, rank3 with pre-gcd10 and shared high quotient residue | 240 | 647 |
| Residual price sheets | 137,672 | 9 |

**Rank four:** over the earlier subgroup of index h, include the real ha loop in the subgroup graph and translate exact subgroup labels by ta in each digit. The subgroup's actual labels are spaced by at least h, giving the four-direction endpoint bonus $3h(n-1)/n$ with n=50/h. Therefore $W\ge3((h-1)a-49)/2+3h(n-1)/n\ge14$ since actual a≥54.

**Cheap order two:** with cheapest a and second b, the 25-element quotient requires some residue of costly degree at least four. Thus $C\ge4b$ and the exact real compact lower C≥398. The cheap exponent mean is at most one half by true order two. Each distinct costly endpoint integer deficit has at most $3+\lfloor C/b\rfloor$ entries; the exact capacity packing, a=75 or a≥125 and b≥a+1 give W≥13.

**Only one odd:** its actual pairing loop is 2a. True even labels have spacing 2 and n=25; the odd ones are translates by a. The discrete deficit gives $W\ge3(a-49)/2+144/25$ and a≥51, hence W≥9. Its physical place in the price order is unrestricted.

**Shared high in index 10:** the two cheap directions span a prime subgroup of size 5. Ten-high actual blocks exceed the cheap diameter. In digit nine at phase $4(E-B)/10$ (in subgroup coordinates), the first zero cheap completion needs four higher copies; every nonzero cheap completion costs at least A1. Thus its real max deviation d≥40. The two-cheap mean is at most $6A_2/5$. Charging the last digit mean by d gives $W\ge 13.5B-5.4A_2+3.5d-73.5\ge647$ using A2≤B−1 and B≥71. In another real m50 rank-three shared-coset case, <50,52,54,55,57>, the physical carry 110 beats the cheap 160 at residue 10. Cheap-only projected completion is not used in that case.

## Exact residual price cover

Divide all actual prices by the true first-spanning anchor, independently of modular unit reindexing. Actual $W=A_j(4D-5T/50)-147/2$. The sufficient physical scales are the true C0, absolute anchor bound, cheapest relative price, and when present actual second price relative to the anchor. Each score certifies $A_j(4D-5T/50)\ge82$. The earlier-price lower lift is minimized over real ordered unit images and does not require those arithmetic lifts to stay primitive. A finite later-price cap comes from the all-unit-price full prefix; an omitted-axis route with real cost no more than a generator makes that generator redundant by adding 50. Infinite omissions never cut.

Clipped upper label mass and lower max produce an exact convex affine score on each closed dyadic box, at its lower endpoint or derivative quantile. The coverage is a continuum cover, not a sample of meshes. Normalizing residue-unit stabilizers fixes the first full prefix and hence acts freely; all residual analytic exclusions are made before orbit reduction. Both original and unit-rotated exact Dijkstra and all four omitted labels are cross-checked. No actual high direction is merged merely because it shares a projected class. All 23,473,814 visited boxes in 67,352 residual orbit representatives close. A true positive two-slope family tends to 31/80, so a projective 2/5 floor is expressly not assumed.

## Replay

Run `node wilf-m50-e5-projective-theorem-20261211.mjs` alongside these immutable sources. It checks each source hash, compact physical equality witnesses, exact disjoint scopes and all closed box ledgers.

- `wilf-m50-e5-disjoint-census-and-compact-20261211.mjs` SHA-256 `44e7210dcc31da7d52974e4d3d10316f75111a60b3d07f717de3fa0ca29b57c0`
- `wilf-m50-e5-real-carry-low-order-analytic-20261211.mjs` SHA-256 `2e2f70e93797d6e8d2342d5c8d8908e76a571af1bfbfd4023b57c978ae667506`
- `wilf-m50-e5-residual-orbit-price-sheets-20261211.mjs` SHA-256 `3c8fa12090727edb3d584692a8a131188d3d9c2921b2ade48c50222095af3825`

Combined runner SHA-256 `ed59d217e6ecd69b03fae1851724d94a9647c2a049de64f222a3d947a24680a2`.

The separate `python3 -I -B independent-recheck.py` recomputes the disjoint role counts and three literal membership checks without the certificate's residue graph. The finite residual boxes are covered by the Node replay, not by this supplementary check.
