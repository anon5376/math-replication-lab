# Wilf’s conjecture for multiplicity 46 and embedding dimension five

**Theorem.** Every numerical semigroup of multiplicity 46 and embedding dimension five satisfies $W=5n-c\ge9$ at every conductor. This is a single-modulus result, not a general Wilf proof and not a normalized-margin optimum.

Order the four non-multiplicity generators by their actual prices and record every prefix gcd with 46. Their residues are distinct nonzero residues. Counting all physical ordered marks and independently counting each divisor step gives 3,400,320 physical ordered supports and 103,691 normalized roles in five chains. A unit sends the cheapest residue to its gcd with 46, without altering any true price. The first spanning index j is the first prefix with gcd one; normalize prices separately by its true price $A_j$. The actual compact lower bounds on $C=\max\operatorname{Ap}$ and $A_j$ are obtained by coordinatewise least lifts for each physical ordered residue choice. These bounds do not need the least lifts to remain primitive. Independent literal membership witnesses attain both minima in every chain.

## Disjoint partition

- Cheapest unit, and cheapest gcd2 with ranks 2 and 3: 54,299 roles; the scale-sensitive mesh proves $W\ge9$.
- Cheapest gcd2 with rank 4: exactly one odd generator and 9,660 roles; the true parity carry and discrete fibre proof give $W\ge18$.
- Cheapest gcd23, necessarily rank 2: 39,732 roles; an order-two flip and integer endpoint occupancy give $W\ge12$. A separate exact projective replay for this branch also verifies $W\ge9$ but is not counted a second time in the partition.

A gcd46 generator after 46 would be redundant. The only remaining proper gcds are 2 and 23; the residue of gcd23 is unique, so the next distinct true residue necessarily spans with it. Counts are on marked supports and never counts of semigroups.

## Exact scale-sensitive price boxes

Use $D,T$ for the normalized maximum and sum, $B=4D-5T/46$, and $s=A_1/A_j$. Then $W=A_jB-135/2$. Given exact physical lower bounds $C_0,H_0$ from the least-lift packet, any one of
$$
C_0 B\ge76D,\qquad H_0 B\ge76,\qquad (46+g)B\ge76s
$$
suffices for $W\ge9$ by integrality, where g is the cheapest gcd. Respectively these use $C=A_jD\ge C_0$, $A_j\ge H_0$, and $A_1\ge46+g$. Do not use the last score in the unit chain.

Earlier costs lie in [0,1], the normalizing anchor is one, and each later price lies between one and the corresponding all-unit-price route length in the full prefix. The compactification keeps physical order on earlier coordinates and sorts only unmarked later residues in ranks 1 and 2. Before the full prefix there is a proper subgroup, so $D\ge1$ even if virtual earlier costs vanish. A true omitted-axis same-residue word with cost no greater than its primitive contradicts primitivity after adding a nonnegative multiple of 46. Hence upper-corner omitted distances give safe strict caps or primitive exclusions; infinity does neither. Exact distances use a cyclic transform on every gcd coset, not just on the one through zero.

For a box l,u, the unknown $D\ge D(l)$ and the mass is at most $\sum_r\min(D,w_r(u))$. Minimize the corresponding convex affine score at the lower endpoint or the appropriate derivative order statistic; in the cheap score use the upper bound for s. Both dyadic children retain their shared face and cover all actual prices, not samples. Independent exact Dijkstra checks complete endpoint/support corner arrays plus the four omitted graphs, including zeros and unreachable residues. A strict primitive box-corner failure or unresolved terminal box is fatal to the proof. Neither occurred.

| Chain | Exact $C_0$ | Exact $H_0$ | Roles | Boxes | Ratio leaves | Anchor leaves | Cheap leaves | Primitive leaves | Independent checks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1→1→1→1 | 237 | 47 | 13244 | 4033080 | 1498164 | 419535 | 0 | 105463 | 438 |
| 2→1→1→1 | 248 | 49 | 20769 | 8307421 | 2897111 | 84263 | 491022 | 691699 | 690 |
| 2→2→1→1 | 245 | 51 | 20286 | 5219436 | 2063736 | 1714 | 232400 | 322011 | 690 |
| 23→1→1→1 | 366 | 70 | 39732 | 1844832 | 729861 | 100100 | 95469 | 16852 | 1320 |

## Parity and capacity proofs

For a unique odd primitive a, the exact even graph has all three even edges and the true residue of the $2a$ loop. The odd residue copy is obtained by adding precisely one a to these even labels. If $D_H,\mu_H$ are the even maximum and mean, then $W=3(a-45)/2+4D_H-5\mu_H$. The lex-minimum representatives form a downset. Summed over four axes, integer fibre endpoints give
$$
23(4D_H-5\mu_H)=\sum_{i,x}(D_H-w(\operatorname{end}_i(x))).
$$
The unique highest word x* has degree ≤22. Thus it is the endpoint for at most 22+4 roles; at least 66 roles have positive deficit, at least 2 because all labels are distinct and even. This gives the bonus $132/23$. With $a\ge53$ in rank 4 one gets $W\ge18$. The result also covers single-odd rank-2/3 subbranches, but the disjoint partition uses the analytic result only at rank 4. With multiple odd letters a fixed-translate equality is false: there is an exact strictly positive three-chart real family where the naive rank-last margin overstates W by 352.

When cheapest gcd is 23, its exponent in a canonical word is at most one and has mean at most one half. Sum the endpoint deficit over the three costly axes. Every endpoint y of weight w occurs at most $3+\lfloor w/A_2\rfloor$ times; charge by the actual distinct integer deficit C−w. For $L=3+\lfloor C/A_2\rfloor$, summing 138 distinct slots with maximum multiplicity L per deficit gives lower packed deficit $G(L,138)=Lq(q-1)/2+rq$ with $138=Lq+r$. Thus
$$
W\ge C/4-5A_1/8-135/2 +5G(L,138)/184.
$$
The order-23 projected quotient needs at least four costly letters in some residue, so $C\ge4A_2$; physically also $C\ge366$. Exact seven-row arithmetic on $\lfloor C/A_2\rfloor=4,5,6,\ge7$ and on $A_1=69$ or $A_1\ge115$ gives lower $2091/184>11$, hence W≥12. The proof uses true lift carries and does not require the two paired labels to be exactly a cheap price apart. Independent literal membership checks the capacity identity and exact parity compression. The auxiliary notes also extend this order-two method to every even m≥56, outside the scope of this theorem.

## Replay

Place these four frozen files beside `wilf-m46-e5-projective-theorem-20261211.mjs` and run it with Node. It verifies each digest and independently checks the exact nonoverlapping partition, compact physical minima, supplementary price check, and two analytic ledgers.

- `wilf-m46-e5-chain-and-compact-inventory-20261211.mjs` SHA-256 `4c0d278c51ba9f147496298a90b2e1afb88b2d8ebc4f07a1ad6790e0005e83f9`
- `wilf-m46-e5-price-chains-20261211.mjs` SHA-256 `d66de3a2c145697cc8816be20e76dc2b6cf7476c3c973099434b1dbbd3408316`
- `wilf-m46-e5-single-odd-discrete-fibre-bonus-20261211.mjs` SHA-256 `d23003a90dc6a8494fdf82bf885d3eed497fd245152ce4b39ed918d68dc0b55c`
- `wilf-order-two-cheapest-endpoint-capacity-20261211.mjs` SHA-256 `c1b44f16a2d450b4828e49b2a574f88e9e3da7ef4d3d0dd405951e0aeaf3fecf`

Combined runner SHA-256 `e5aba1db76f8e7e3cd66c6ec7266ad37e342df97072f361c2580a3c7ba50c33c`.

Run `python3 check_role_partition.py` to enumerate the five normalized chains independently.
