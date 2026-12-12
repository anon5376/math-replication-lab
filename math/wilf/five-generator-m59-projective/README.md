# All-conductor positive Wilf margin at multiplicity 59, embedding dimension 5

**Theorem.** Every genuine numerical semigroup of multiplicity 59 and embedding dimension 5 satisfies $W=5n-c\ge28$. For the *separate* normalized benchmark, $W/c<609/2122$ is impossible whenever $C=\max\operatorname{Ap}(S,59)\ge1519$. The bounded normalized remainder is not claimed here.

## Actual support and exact least $C$

Sort the four non-multiplicity primitives as $A_1<A_2<A_3<A_4$. Their residues are distinct and nonzero, since a repeated residue would make the larger primitive redundant by adding 59. If $a=A_1\bmod59$, relabel residues by the inverse of $a$, making the cheapest normalized residue 1. When a remaining normalized residue is $r$, its actual cost is at least $59+a+\delta_r$, where $\delta_r=a(r-1)\bmod59$ is taken in $[1,58]$. This follows from its positive difference from the cheapest real cost and same physical residue. Thus the compact quadruple consisting of $59+a$ and these three bounds is componentwise no larger, in the same physical residues, than any true tuple on this marked support. All four compact costs are genuine primitives: their pairwise differences are smaller than 59, their residues are nonzero and distinct, and the sum of two costs exceeds their maximum. Lowering costs by these multiples of 59 makes every old element reachable, so the compact model attains the least conductor on that actual marked support.

Independent BFS and cyclic bitset first-arrival agree on all 1,726,340 unweighted labels in 29,260 normalized supports; the minimum diameter is 5. The minimum top-layer population at diameter 5 is 5. Since only four length-five exponent vectors can have total offset at most 2 above $5A_1$, that also gives the simple bound $C\ge5A_1+3$. In the stronger exact compact replay, the independently verified degree bound $D A_1$ excludes a compact tuple only when strictly above a previously realized $C$. There are 1,697,080 physical compact tuples: 40,524 arrays evaluated independently by both cyclic min-addition and ordinary shortest paths, and 1,656,556 above the incumbent by this bound. The exact minimum is **345**, achieved by $\langle59,60,64,75,78\rangle$. Its complete direct membership proof is in the ledger. The compact model argument extends this minimum to every genuine actual semigroup in the specified scope.

## Continuous projective floor

Keep the normalized residues but divide **all real costs** by $A_1$. Then projected shortest-path labels are the true Apéry labels divided by $A_1$, with residue relabeling. An omitted-axis word at the same residue of cost at most a true projected price yields a real decomposition using a nonnegative multiple of 59. In particular the genuine price at normalized residue $r$ is strictly below $r$.

The near case has prices $(1,s,x,y)$, $1\le s\le3/2$ and $x,y\ge s$. For the last two prices, a cheap-pair replacement at $s=3/2$ gives a safe upper truncation preserving all virtual distances. The wide case has three prices above $3/2$, each capped by its own normalized residue. In either cone an upper-corner omitted-axis label bounds the actual omitted label and gives a strict-primitive exclusion or a safe endpoint reduction. Equality is handled by the true strict primitive requirement; the near case includes the $3/2$ price boundary.

For a real price box with lower-corner maximum $D_l$ and upper labels $v_r$, any virtual maximum $D\ge D_l$ has mass at most $\sum_r\min(v_r,D)$. The exact convex lower-score function $649D-15\sum_r\min(v_r,D)$ minimizes at $D_l$ or the applicable upper-label order statistic, with ties allowed. A nonnegative minimum proves $\rho=4-5S/(59C)\ge1/3$. Exact cyclic corner addition checks this on dyadic subdivisions closed on both sides, not just on sampled prices.

| Cone | Supports | Boxes | Exact corner evaluations | Mass-certified leaves | Strict-primitive leaves |
|---|---:|---:|---:|---:|---:|
| Near | 87,780 | 5,541,660 | 5,714,291 | 2,781,209 | 33,511 |
| Wide | 29,260 | 8,772,156 | 7,879,973 | 4,156,898 | 243,810 |

Both exact covers close all leaves with no unresolved mesh. All normalized support counts and per-mark binary partitions are checked by the replay code.

## Wilf and separate normalized arithmetic

Here $c=C-58$, $g=S/59-29$, and $W=\rho C-87$. The exact physical minimum $C\ge345$ and the projective floor $\rho\ge1/3$ give $W\ge28$, with no restriction on conductor or heights. This is a lower bound, not a claimed attained Wilf minimum.

Separately, $2122W-609c\ge(295C-447876)/3$, which is nonnegative at $C\ge1519$. This does not imply absence of a positive normalized improvement at smaller $C$.

## Exact replays

The combined source checks both price covers and the minimum at 59. The companion compact replay checks minima at both 59 and 61 (without making a margin assertion at 61). The independent C++ implementation uses ordinary exact Dijkstra for all price corners, simultaneous strict-primitive omission caps, and an independent compact check at 59.

```sh
sha256sum -c SHA256SUMS
node wilf-m59-e5-projective-theorem-20261211.mjs
node wilf-m59-m61-e5-compact-minimum-20261211.mjs
g++ -O3 -std=c++17 -Wall -Wextra -Werror independent.cc -o independent
./independent
```

