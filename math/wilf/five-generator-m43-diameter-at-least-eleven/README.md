# Higher weighted-diameter exclusion for five generators at multiplicity 43

Let $S$ be a numerical semigroup of multiplicity $43$ and embedding dimension $5$, with exactly one minimal generator $43+a$ in $(43,86)$. Give its residue cost $1$ and each of the other three nonzero minimal-generator residues cost $2$. Suppose the resulting maximum shortest-path cost from zero on $\mathbb Z/43\mathbb Z$ is at least $11$. Under these conditions,
$$
W=5(c-g)-c\ge0,\qquad W/c\ge 12180/42440.
$$
This is a finite exclusion for the stated shape, not a claim about all semigroups of multiplicity $43$ or other weighted diameters. The ratio threshold is not claimed to be the minimum.

## Support count and finite bounds

Distinct minimal generators other than 43 have distinct nonzero residues: the larger of equal-residue generators differs from the smaller by a positive multiple of 43. Normalizing by multiplication by $a^{-1}$ puts the distinguished residue at 1 and retains every edge cost. Enumerating the $\binom{41}{3}=10{,}660$ remaining unordered triples gives 950 weighted-diameter-at-least-eleven classes. For each $a=1,\ldots,42$, lift the normalized residues $p_i$ to their physical residues $r_i=ap_i\bmod43$. This gives 39,900 marked physical supports, or 239,400 if the three heavy slots are individually ordered. Actual costs are recomputed after lifting; they are not treated as invariant under unit multiplication.

The heavy generators are $43h_i+r_i$, where $h_i\ge2$. Since $p_i(43+a)$ is an available value in the same residue, minimality requires $43h_i+r_i<p_i(43+a)$. Thus
$$
2\le h_i\le \left\lfloor\frac{p_i(43+a)-r_i-1}{43}\right\rfloor.
$$
This is a minimality bound, not a cutoff derived from either objective. It applies equally to both passes. It can include redundant tuples, which are not counted as distinct semigroups. Equal heavy heights at the lower limit give a minimal tuple whenever all three upper bounds reach that limit, so the nonempty-box support count is the realizable-support count.

## Exact pruning

Dijkstra with actual generator values gives the Apéry labels $w_r$ for residues modulo 43. Set $H=\max_r w_r$ and $S_1=\sum_r w_r$. Then $c=H-42$, $g=S_1/43-21$, and $43W=172H-5S_1-2709$. Each actual edge weight is increasing in the corresponding height, so at the lower and upper corners of a height box one has $H\ge H_L$ and $S_1\le S_U$ throughout.

For $p/q=0/1$ or $609/2122$, if
$$
(172q-43p)H_L-5qS_U-2709q+1806p\ge0
$$
then $qW-pc\ge0$ on the box. Use the two certificates separately (no negative-objective cutoff is reused for the record search). A nonpruned box is bisected along a longest height axis; an isolated tuple is checked for minimality by omitting each heavy generator and recomputing its shortest residue label. The box-volume ledger checks that no coefficient triple was lost. There is no $|3A|$ filter or assumed bound on the conductor.

## Replay

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror verify.cc -o verify
./verify 1 42 2    # all three heavy heights at least two
```

The complete higher-diameter replay has 30,072 realizable marked supports and 817,839,954 capped triples, not distinct semigroups. The negative and strict normalized ledgers respectively use 14,859,738 and 22,766,328 Dijkstra boxes; both prune the full cap volume with zero surviving true cases. A separate bitset support enumeration and cyclic Apéry/clipped-sum branch search agree. The two companion certificates cover exact diameters [nine](../five-generator-m43-diameter-nine/) and [ten](../five-generator-m43-diameter-ten/). Combined, the three disjoint checks cover 7,743,706,234 capped triples for the stated one-first-layer shape with weighted diameter at least nine. They make no assertion for smaller auxiliary diameters or different first-layer patterns.

