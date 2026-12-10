# All-conductor positive Wilf margin at multiplicity 61, embedding dimension 5

**Theorem.** Every genuine numerical semigroup of multiplicity 61 and embedding dimension 5 satisfies $W=5n-c\ge23$. The separate strict normalized benchmark $W/c<609/2122$ is impossible for $C=\max\operatorname{Ap}(S,61)\ge2854$, and no normalized claim is made below that bound.

## Exact physical conductor scale

Sort the non-multiplicity primitives as $A_1<A_2<A_3<A_4$. Their residues are nonzero and distinct since a larger generator sharing a residue is redundant by adding 61. Let $a=A_1\bmod61$, and relabel by the inverse of $a$ so the cheapest residue becomes 1. A remaining normalized residue $r$ has true cost at least $61+a+\delta_r$, where $\delta_r$ is the least positive residue of $a(r-1)\pmod{61}$. Together with the cheapest cost $61+a$, these compact weights are true primitives and no larger than the original weights in the same physical residues. Indeed their differences are smaller than 61 and their largest is below twice their smallest. The orbit relabeling does not identify any actual unequal costs. By semigroup monotonicity the compact tuple attains the least $C$ on its actual marked support.

Independent queue BFS and cyclic bitset first-arrival agree on all 1,983,049 labels over the 32,509 normalized supports. The minimum diameter is 5 and its top layer has at least six residues. At most four length-five vectors have cost offset at most 2 above $5A_1$, giving $C\ge5A_1+3$. The sharper compact replay uses the exact unweighted diameter $D$ to skip a compact candidate only when $D A_1$ exceeds a witnessed $C$. It independently compares all 33,920 evaluated compact arrays by cyclic addition and heap shortest paths, and excludes 1,916,620 alternatives. The exact global minimum $C=360$ is realized by $\langle61,62,66,75,76\rangle$, with exact direct membership in the ledger. No uniqueness of all actual semigroups attaining that conductor is assumed.

## Exact continuous virtual floor

In addition to relabeling residues, divide all actual prices by $A_1$; projected labels therefore scale true Apéry values uniformly. A genuine omitted-axis inequality is strict: a cheaper or equal same-residue word omitting a generator gives an actual decomposition after adding a nonnegative multiple of 61. Thus each remaining price is strictly below its normalized residue, supplied by repeated cheapest steps.

The near cone has prices $(1,s,x,y)$, $1\le s\le3/2,\ x,y\ge s$. The high prices can be capped using the cheap-pair labels at $s=3/2$, since a lower cheap price only makes the alternative word cheaper. This includes all price ties at the boundary. The wide cone uses three independent prices above $3/2$ and caps them by their normalized residues. In either cone, a same-residue omitted-axis route at the upper corner bounds the possible true primitive price from above; this justifies strict-primitivity removal and safe endpoint tightening.

If $D_l$ is the lower-corner maximum and $v_r$ the upper labels, monotonicity bounds any intervening maximum $D$ and mass $T$ by $D\ge D_l$, $T\le\sum_r\min(v_r,D)$. Minimize the exact convex function $3599D-80\sum_r\min(v_r,D)$ over $D\ge D_l$, using its relevant order statistic or $D_l$. Nonnegative minimum proves $\rho=4-5T/(61D)\ge5/16$. All finite integer corner arrays are exact cyclic shortest labels; both halves of each dyadic split are closed, so the certificate covers the actual real regions, including ties and not just a sampled grid.

| Cone | Supports | Visited boxes | Exact corner evaluations | Mass-certified leaves | Strict-primitive leaves |
|---|---:|---:|---:|---:|---:|
| Near | 97,527 | 5,729,177 | 5,948,231 | 2,876,270 | 37,082 |
| Wide | 32,509 | 9,380,161 | 8,440,609 | 4,437,272 | 269,063 |

Both complete cones have no unresolved leaf. The exact replay checks all support identities and per-mark binary coverage.

## Conclusions

Since $c=C-60$, $g=S/61-30$, and $W=\rho C-90$, the independent hard bounds give $W\ge(5/16)360-90=45/2$, hence integral $W\ge23$ at every conductor. This is a lower bound, not a claimed attained minimum. Separately, $2122W-609c\ge(866C-2471040)/16$, nonnegative for $C\ge2854$; the smaller-conductor normalized record search is distinct.

## Exact replays

The combined Node.js file replays both continuous covers and the exact compact minimum. The independent C++ verifier uses direct Dijkstra at every price corner, simultaneous omitted-axis caps and an independent compact minimum check.

```sh
sha256sum -c SHA256SUMS
node wilf-m61-e5-projective-theorem-20261211.mjs
g++ -O3 -std=c++17 -Wall -Wextra -Werror independent.cc -o independent
./independent
```

