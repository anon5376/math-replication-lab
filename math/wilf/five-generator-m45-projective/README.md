# Wilf's conjecture for multiplicity 45 and embedding dimension five

**Theorem.** Every numerical semigroup of multiplicity 45 and embedding dimension five satisfies $W=5n-c\ge9$, with no conductor cap. This is a single-composite-multiplicity result, not an exact normalized optimum and not a proof at other multiplicities.

Order the four non-multiplicity primitives by actual prices. Their residues are distinct and nonzero. Their prefix gcds run along one of the 21 chains in the independent count; the first stage j reaching gcd one is called the anchor. Unit reindexing makes the cheapest residue its gcd with 45, but does not rotate any actual price. The inventory uses literal ordered physical supports and a separate divisor-path count and gives 3,232,320 physical ordered supports and 199,637 normalized marked roles. Sort only the unmarked later residue slots at ranks 1 and 2, without constraining their relative prices. The prefix chain retains all actual earlier gcd drops; ranks 3 and 4 keep all earlier physical slot order.

For any fixed physical residue ordering, choose the minimum increasing positive costs in that order above 45, and obtain a coordinatewise lower tuple. Its exact Apéry maximum, together with true primitive bounds, gives a lower bound on the physical $C=\max\operatorname{Ap}$. Similarly the compact anchor gives a lower bound on the real $A_j$. This works even if a compact tuple has a redundant primitive. The separate exact compact source proves and attains both minima for each chain with actual minimal tuples and independent direct membership witnesses.

## Ranks 1 through 3

Normalize all prices by $A_j$, not by rotating physical residues. Earlier prices lie in [0,1], each later price lies in [1, length of an all-unit-price shortest route in the full anchor prefix to that residue], and the anchor is one. The all-unit prefix is truly full, unlike the cheap subgroup, and provides the safe upper route bound. At least one residue outside the earlier subgroup requires a price-one or dearer step even if some earlier prices vanish, so the virtual max $D\ge1$.

Write $T$ for the sum of the 45 virtual Apéry distances, $B=4D-5T/45$, and $s=A_1/A_j$. Actual $W=A_jB-66$ by the elementary residue-string genus formula. In the prospective box each of the following is individually sufficient to prove $W\ge9$:
$$
C_0 B\ge75D,\qquad H_0 B\ge75,\qquad (45+g)B\ge75s,
$$
where $C_0,H_0$ are exact compact minima for the physical chain, and $g$ is the cheapest gcd. The first follows from $C=A_jD\ge C_0$, the second from $A_j\ge H_0$, and the third from $A_1\ge45+g$ and $s>0$. The third is not used at unit rank 1.

For a lower and upper price corner $l,u$, the true maximum is at least $D(l)$ and the true mass bounded above by $\sum_r\min(D,w_r(u))$. Each affine score's exact lower bound is obtained at $D(l)$ or a turning point of the convex clipped sum; in the third score use the upper bound for $s$. Exact integer dyadic arithmetic covers the continuum, not just mesh points. Upper-corner omitted-axis labels are safe strict-primitive caps: at equality as well as below, a physical route yields a decomposition by copies of 45. Infinite omitted labels never cut. Cyclic shortest path additions include every gcd coset, and deleting full additional periods holds for nonnegative virtual weights including zero. An exact corner satisfying none of the three true scores and strict omitted labels would halt and be independently checked, as would an unresolved final box. All boxes close. Independent deterministic endpoint and middle corner checks run ordinary Dijkstra on the full graph and verify all four omitted labels, including unreachable cases.

| Chain | $C_0$ | $H_0$ | Roles | Boxes | Ratio leaves | Anchor leaves | Cheap leaves | Redundant leaves | Independent full+omit checks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1→1→1→1 | 224 | 46 | 12341 | 3795895 | 1409379 | 404218 | 0 | 90521 | 408 |
| 3→1→1→1 | 236 | 49 | 25830 | 8761446 | 3110274 | 81014 | 896196 | 306154 | 900 |
| 3→3→1→1 | 239 | 52 | 15990 | 2265096 | 817251 | 1902 | 272685 | 48705 | 540 |
| 5→1→1→1 | 238 | 51 | 30996 | 6890632 | 2765308 | 81387 | 475722 | 138397 | 1080 |
| 5→5→1→1 | 284 | 56 | 10332 | 467356 | 193344 | 0 | 41288 | 4212 | 432 |
| 9→1→1→1 | 272 | 55 | 25830 | 2357940 | 950605 | 37454 | 186095 | 17731 | 900 |
| 9→3→1→1 | 256 | 58 | 12300 | 970200 | 364020 | 0 | 117498 | 9732 | 450 |
| 9→9→1→1 | 337 | 64 | 3690 | 47058 | 23232 | 0 | 2142 | 0 | 180 |
| 15→1→1→1 | 284 | 61 | 20664 | 1110426 | 404924 | 59568 | 94377 | 6676 | 720 |
| 15→3→1→1 | 286 | 64 | 14760 | 891768 | 331860 | 0 | 113484 | 7920 | 540 |
| 15→5→1→1 | 299 | 66 | 8856 | 259800 | 99948 | 0 | 34380 | 0 | 324 |
| 15→15→1→1 | 464 | 76 | 984 | 6504 | 3624 | 0 | 120 | 0 | 72 |

These are 182,573 roles and 27,824,121 closed boxes. They are not counts of individual semigroups.

## Rank 4

Let the first three edges span a subgroup of index $h$ and the final anchor be $a$, generating the quotient. A residue in digit t has t mod h copies of a. The actual Apéry labels are precisely the subgroup labels computed with the three initial edges and the physical loop $ha$, plus $ta$ in each disjoint digit t. Thus if $D_H,\mu_H$ are the subgroup maximum and mean, $C=D_H+(h-1)a$ and the full mean is $\mu_H+(h-1)a/2$. Lex-minimum subgroup words form a downset with four directions. Averaging coordinate fibre endpoints gives $5\mu_H\le4 D_H$: the average of each exponent along its initial interval is half the endpoint. Therefore $W\ge 3(h-1)a/2-66$. The physical anchor minima make this at least 99 in all nine rank-four chains (17,064 roles). The carry replay compares 27 full physical controls against direct membership, including unbalanced large lifts. These nine chains are disjoint from all price branches and exhaust the remaining normalized roles.

A genuine side control $\langle45,54,45k+1,45k+3,45k+4\rangle$ has projective ratio tending to $7/18<2/5$ and strictly positive $W=35k+270$. Thus the result does not assume a uniform $2/5$ floor or infer a normalized benchmark. Separate quotient-carry counter-controls show why quotient-shortest sections require actual lift comparisons.

## Exact replay

Put the four listed frozen sources beside the combined runner and execute `node wilf-m45-e5-projective-theorem-20261211.mjs`. It verifies all source hashes, executes the proof and independently cross-checks the chain, compact, and rank ledgers, including physical equality witnesses and the exact disjoint 21-chain partition.

- `wilf-m45-e5-gcd-chain-inventory-20261211.mjs` SHA-256 `654e3e9e901ffa3e40999c7bc0d8e10bbf844f9e638b057479155637b08f38f0`
- `wilf-m45-e5-ordered-compact-by-chain-20261211.mjs` SHA-256 `738063806a9b82a79a0d60b5a9336ba5c796c8dbec878420bb6b91f76fe9e133`
- `wilf-m45-e5-last-anchor-all-chains-20261211.mjs` SHA-256 `283ece687abae73b091f130c0eccc6e9ae248672143417fe78487d2e6169869e`
- `wilf-m45-e5-prices-ranks123-20261211.mjs` SHA-256 `33a4959131a6048100439b5bbeb3298e63a0db3c2d86ad4878670d959830f0a9`

Combined runner SHA-256 `b7144f9f8bf1abb8e8918b561aa1b9592e7eb390210c9db40a7d17579454ec7a`.

Run `python3 check_role_partition.py` for a separate enumeration of normalized roles.
