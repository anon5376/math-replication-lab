# Positive Wilf margin at multiplicity 43 and embedding dimension 5

**Theorem.** Every numerical semigroup of multiplicity $43$ and embedding dimension $5$ has Wilf margin $W=5n-c\ge9$, where $c$ is the conductor and $n=|S\cap[0,c)|$. Also $W/c<609/2122$ is impossible if $C=\max\operatorname{Ap}(S,43)\ge451$.

## 1. Actual generators and their projective graph

Write the minimal generating set as $43,A_1,A_2,A_3,A_4$ with $A_1<A_2<A_3<A_4$. The residues of the four $A_i$ are nonzero and pairwise distinct; otherwise a purported primitive is a larger number in the same residue and is generated using copies of 43. In particular $A_1$ has a unit residue modulo 43. Relabel residues by the unit inverse of $A_1\bmod43$, so the residue of the cheapest non-multiplicity generator is now $1$. Independently divide **all four actual costs** by the positive integer $A_1$. Relabeling does not substitute a unit-rotated integer for any generator's cost. An exact shortest path with these projected weights has distance $w_r/A_1$, where $w_r$ is the corresponding physical Apéry value.

Each nonnegative path word has its actual cost obtained by multiplying the virtual cost by $A_1$. Congruence of physical values modulo 43 is equivalent to congruence of the relabeled residues. If an alternate word omitting $A_i$ has its residue and virtual cost at most $A_i/A_1$, then its physical cost is an integer at most $A_i$; the difference is a nonnegative multiple of 43. This gives an actual decomposition, **including at equality**. Thus every genuine direction has its $i$th price strictly less than the least such omitted-axis word. In particular, at normalized residue $r_i$, the price is below $r_i$, the price of $r_i$ copies of $A_1$.

## 2. Exact continuous ratio certificate

For a virtual graph, let $D$ be the maximum of its 43 distances $f_r$ and $T=\sum_r f_r$. The two covers below prove $4-5T/(43D)\ge2/5$. The minimum can be checked in exact integer arithmetic on each price box, despite the continuum of real prices. Let $D_l$ be the maximum at the lower corner and $v_r$ the distances at the upper corner. Distances are nondecreasing in each edge price. For every actual point in the box, $D\ge D_l$ and
$
T\le\sum_r\min(v_r,D).
$
Thus it is sufficient that the convex piecewise-linear function $774D-25\sum_r\min(v_r,D)$ be nonnegative over $D\ge D_l$. Its minimum is evaluated at $D_l$ if the slope there is already nonnegative, or at the first upper-label order statistic where its slope reaches nonnegative. Repeated upper labels or equal-cost shortest words require no distinctness assumption: the computed distances are minimum values, and tied breakpoints are allowed. At every corner the cyclic min-addition formula evaluates the exact residue distances; it need not choose a unique shortest word.

**Near cone ($A_2/A_1\le3/2$).** The graph prices are $(1,s,x,y)$ with $1\le s\le3/2$ and $x,y\ge s$. For either of the last two residues, let $U$ be the cost of a shortest word using just the cheap pair at $s=3/2$. Clamping a high price to $U$ if it is larger leaves all distances unchanged: at the actual $s$ a cheap word is already available at cost at most $U$. The clamped $U$ is at least $s$, since these residues need at least two cheap steps. This gives a finite price box intersected with $x,y\ge s$. All 31,980 cheapest/second-cheapest oriented residue choices are tested. The cone includes $s=3/2$ and all ties in virtual prices.

**Wide cone ($A_2/A_1>3/2$).** Every expensive price lies between $3/2$ and its own normalized residue. There are $\binom{41}{3}=10{,}660$ choices of the other three normalized residues, assigning independent prices in their residue order. At the upper corner of a box compute a least word for one expensive residue omitting its own axis. Throughout the box any genuine price must be strictly below that upper-corner word cost: the very same word at smaller other prices has cost no larger. One may exclude the entire box when the lower price is already at least the upper omitted cost, and otherwise tighten its upper price to that cost. Sequential tightening preserves each invariant. The tightened upper endpoint may remain in the closed box; this is conservative on the equality boundary.

Both covers split boxes at exact dyadic prices, with scale 256, and check the continuous inequalities above, not just a grid of samples. Every split uses both closed halves. The standalone replayer checks the full support partition, absence of unresolved boxes and binary-tree coverage for each normalized cheap residue.

| Cone | Supports | Visited boxes | Exact corner evaluations | Mass-bound leaves | Strict-primitivity leaves |
|---|---:|---:|---:|---:|---:|
| Near | 31,980 | 2,434,522 | 2,386,200 | 1,233,251 | 0 |
| Wide | 10,660 | 3,005,804 | 2,708,708 | 1,439,410 | 68,822 |

## 3. Return to the physical Wilf margin

Because the distances scale uniformly, the ratio bound gives $4-5\sum_r w_r/(43C)\ge2/5$ in physical costs. The maximum actually satisfies $C\ge4A_1+4$. If $C\le4A_1+3$, an Apéry word has length at most four (since $A_1\ge44$). There are $\binom{7}{4}=35$ possible words as exponent vectors of length at most three. The strictly increasing generator weights have additional costs at least $0,1,2,3$ beyond $A_1$. A length-four word of cost at most $4A_1+3$ therefore has at most seven possible exponent vectors, given by the partitions of $0,1,2,3$ into at most four parts chosen from $1,2,3$ (and the necessary zero entries). The 42 vectors cannot reach all 43 residues. An Apéry word cannot include the multiplicity itself, since removing it produces a smaller member in the same residue.

Now $c=C-42$ and $g=\sum_r w_r/43-21$. Thus $W=4c-5g\ge(2/5)C-63\ge9$, since $A_1\ge44$. This proves $W\ge9$, without any restriction on height, conductor, or number of first-layer generators. It does not claim sharpness, other embedding dimensions, or Wilf outside multiplicity 43.

For the separate benchmark, $2122W-609c\ge(1199C-540540)/5$, so no strict improvement is possible for $C\ge451$. This theorem does **not** by itself exclude a strict record among remaining one-first-layer weighted D7/D8 cases with $C\le450$. Those cases cannot be counterexamples to Wilf.

## Replay and exact source hashes

Run the combined file with Node.js; no external packages, files, or services are needed. The cones can also be replayed separately. The SHA-256 values below are for the complete UTF-8 source files, including final newlines.

- [wilf-m43-e5-near-cover-20261211.mjs](wilf-m43-e5-near-cover-20261211.mjs): `d1b24b33853c0ae0ce8483ec2c708ab6bec10a7bf45586036426b7232df31716`
- [wilf-m43-e5-wide-cover-20261211.mjs](wilf-m43-e5-wide-cover-20261211.mjs): `7b2719fa8e2eb855487c8da54b741facfaa44b89cf8c740bac071c34af88beb7`
- [wilf-m43-e5-combined-replay-20261211.mjs](wilf-m43-e5-combined-replay-20261211.mjs): `9ecc33587f7afa750a48a03567c37f812abf27b579bb19f347f95047855344c1`

## Independent shortest-path replay

The separate C++ verifier computes every corner by ordinary Dijkstra rather than by cyclic min-addition. Its wide-box omission caps are evaluated simultaneously at the old upper corner. It reproduces the near and wide support totals and all four terminal counts above, with no empty or unresolved boxes.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror independent.cc -o independent
./independent
```

