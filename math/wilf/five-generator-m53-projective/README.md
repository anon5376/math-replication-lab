# Positive Wilf margin at multiplicity 53 and embedding dimension 5

**Theorem.** Every genuine numerical semigroup of multiplicity 53 and embedding dimension 5 has Wilf margin $W=5n-c\ge20$. This is an exact all-conductor result. Separately, a strict normalized record $W/c<609/2122$ would require $C=\max\operatorname{Ap}(S,53)\le863$; no lower-conductor normalized claim is made here.

## Exact virtual floor

The four non-multiplicity primitives $A_1<A_2<A_3<A_4$ have distinct nonzero residues. Normalize the residue of the cheapest one to 1 by its inverse unit modulo 53 and divide all physical costs by $A_1$. This changes labels and scale, not the actual costs through unit substitution. Virtual distances are exactly the physical Apéry values divided by $A_1$, up to relabeling. The price at any normalized residue $r$ is strictly below $r$ for a genuine axis, since otherwise $r$ copies of $A_1$ plus a nonnegative multiple of 53 would decompose it.

Two exact continuous price covers establish $\rho=4-5S/(53C)\ge9/25$. In the near cone use prices $(1,s,x,y)$ with $1\le s\le3/2$, $x,y\ge s$. Any high price above its cheap-pair replacement cost at $s=3/2$ can be lowered to that cap without changing distances. At each true $s$ that replacement already exists at no greater cost. In the wide cone all three other prices exceed $3/2$ and are capped by their normalized residues. The near cone includes equality at $3/2$. Support counts are $51\binom{50}{2}=62{,}475$ for the oriented cheapest/second-cheapest near choices and $\binom{51}{3}=20{,}825$ for the wide choices.

At any interval box, let $D_l$ be the lower-corner maximum and $v_r$ the upper-corner labels. The exact continuous lower bound is $4823D-125\sum_r\min(v_r,D)$ for $D\ge D_l$. Its convex minimum is at $D_l$ or an upper order statistic where the slope becomes nonnegative; ties of labels cause no difficulty. Box corners are evaluated by exact cyclic min-addition. For each omitted axis, an alternate word at its upper-corner other costs bounds all actual omitted labels in the box from above. A true primitive has its virtual price strictly below this word's cost, because otherwise the actual integer difference is a nonnegative multiple of 53. Entire incompatible boxes are excluded and upper endpoints may be shrunk before dyadic subdivision. Every split retains both closed halves, and the full continuum is covered.

| Cone | Supports | Boxes | Corner evaluations | Mass leaves | Strict-primitive leaves |
|---|---:|---:|---:|---:|---:|
| Near | 62,475 | 4,170,981 | 4,266,539 | 2,092,654 | 24,074 |
| Wide | 20,825 | 6,191,557 | 5,567,950 | 2,942,585 | 163,606 |

There is no unresolved mesh or qualifying virtual obstruction. The replay asserts the complete support partition and every per-mark binary tree identity.

## Strong physical maximum and Wilf conclusion

A second independent exact calculation on **all 20,825 cheapest-marked unweighted supports** compares residue BFS with cyclic bitset first-arrival, testing all **1,103,725** residue labels. No support has unweighted auxiliary diameter below 5; the 6,200 diameter-5 supports attain that minimum. Every actual edge costs at least $A_1$, so $C\ge5 A_1\ge270$. The stronger count is verified separately from the weighted continuum covers; it is not inferred from the best observed weighted sample.

Since $c=C-52$ and $g=S/53-26$, the physical Wilf margin is $W=\rho C-78$. It is at least $(9/25)270-78=96/5$, hence at least 20 by integrality. No claim is made that 20 is attained.

For the separate normalized objective, $2122W-609c\ge(3873 C-3346200)/25$, which is nonnegative for $C\ge864$. The remaining strict-ratio question at lower conductor has not been inferred from the Wilf sign.

## Exact replays

Run the combined JavaScript to reproduce both price covers and its BFS/bitset unweighted audit. The independent C++ verifier evaluates every price corner by Dijkstra, using simultaneous omitted-axis caps, and rechecks the unweighted diameter floor on every wide support.

```sh
sha256sum -c SHA256SUMS
node wilf-m53-e5-projective-theorem-20261211.mjs
g++ -O3 -std=c++17 -Wall -Wextra -Werror independent.cc -o independent
./independent
```

