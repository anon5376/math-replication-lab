# Positive Wilf margin at multiplicity 47, embedding dimension 5

**Theorem.** Every numerical semigroup of multiplicity 47 and embedding dimension 5 has $W=5n-c\ge2$ at every conductor. The separate strict normalized improvement $W/c<609/2122$ is impossible for $C=\max\operatorname{Ap}(S,47)\ge771$. No assertion about that benchmark below this cutoff is made.

Write the four non-multiplicity primitives as $A_1<A_2<A_3<A_4$. Their residues are distinct and nonzero since a larger same-residue generator would be redundant by adding 47. Multiply **residue labels** by the inverse of $A_1\bmod47$, making the cheapest residue 1. Independently divide all four actual costs by $A_1$. Projected graph labels are exactly the true Apéry labels divided by $A_1$, with no identification of unit-rotated numeric costs. The price of a genuine axis must be strictly below every omitted-axis route of its own residue. An alternate word at or below that price gives a physical nonnegative multiple of 47 as the difference, hence a decomposition. In particular the genuine price of normalized residue $r$ is strictly below $r$.

## Exact continuous floor

Let $D$ and $T$ be the maximum and sum of graph distances. Certify $4-5T/(47D)\ge23/64$. In a price rectangle, let $D_l$ be the maximum at its lower corner and let $v_r$ be its upper-corner labels. For all intervening prices monotonicity gives $D\ge D_l$ and $T\le\sum_r\min(v_r,D)$. The convex lower bound
$$
10951D-320\sum_r\min(v_r,D)
$$
is minimized on $D\ge D_l$ at $D_l$ or the first applicable upper-label order statistic. Equal labels and equal-cost shortest words do not require distinctness. Corner arrays are exact cyclic min-additions: adding an edge of residue $r$ and cost $p$ uses $\min_{0\le j\le46}(f_{z-jr}+jp)$ for each residue $z$; a larger coefficient is dominated by subtracting 47 copies.

The near cone has $1\le s=A_2/A_1\le3/2$ and two independent prices $x,y\ge s$. Each higher price may be clamped by the appropriate cheap-pair virtual label at $s=3/2$ without changing graph distances. Scaling by 256 gives exact dyadic bounds, and the closed boxes include equality at $3/2$. The wide cone has independent other prices above $3/2$, each capped by its own normalized residue. In either cone a strict omitted-axis bound evaluated at the upper corner can remove an entire box if its lower own price is already too large, or tighten the own upper endpoint safely. Exact closed binary subdivisions and the continuous inequalities cover all possible genuine projected directions.

| Cone | Normalized supports | Visited boxes | Exact corner evaluations | Mass-bound leaves | Primitive-redundancy leaves |
|---|---:|---:|---:|---:|---:|
| Near | 42,570 | 2,635,326 | 2,703,555 | 1,323,542 | 15,406 |
| Wide | 14,190 | 3,720,272 | 3,364,846 | 1,773,588 | 93,643 |

No unresolved box or virtual primitive obstruction survives. Each normalized cheap residue's support count and binary coverage identity are checked by the replay. These are continuous price certifications, not enumerations of physical semigroups.

## Physical conclusion and separate normalized threshold

An Apéry word never needs the multiplicity itself. If $C\le4A_1+4$, length at least five is impossible, while lengths at most three have only 35 nonnegative four-exponent vectors. A length-four word in this range has offset at most 4 from $4A_1$. Since the relative costs of the higher three generators are at least $1,2,3$, respectively, there are at most $1+1+2+3+4=11$ possible length-four vectors. Total at most 46 vectors cannot reach every one of 47 Apéry residues. Therefore $C\ge4A_1+5\ge197$.

Writing $\rho=4-5\sum w_r/(47C)$ for the physical distances, we have $c=C-46$, $g=\sum w_r/47-23$, and $W=\rho C-69$. Hence $W\ge(23/64)197-69=115/64$, and integrality gives $W\ge2$.

Independently, $2122W-609c\ge(9830C-7577856)/64$, nonnegative for $C\ge771$. This does not exclude normalized records at smaller conductors, and no assertion of a sharp positive Wilf minimum is made.

Replay: [wilf-m47-e5-projective-theorem-20261211.mjs](wilf-m47-e5-projective-theorem-20261211.mjs), SHA-256 `555124d8547b51d72d37d8bc41085c01a719dc500b7dac0d792bfb6da787256c`. The replay emits the full per-residue verification ledger.


## Independent replay

The C++ verifier uses ordinary Dijkstra for every corner and simultaneous omitted-axis caps. It reproduced all near and wide support, branch and leaf totals above.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror independent.cc -o independent
./independent
```
