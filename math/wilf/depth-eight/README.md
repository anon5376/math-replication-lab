# Exact checks of Wilf’s inequality with five generators, and a replication at multiplicity 19

There are **45,493,113** numerical semigroups with five minimal generators and depth exactly eight. Two different enumerations count them; none violates Wilf’s inequality. This note also gives exact certificates for five generators at multiplicities 19 through 30 **without bounding the conductor**. Combining the check at multiplicity 19 with a six-generator calculation and known theorems gives a different verification of the multiplicity-19 theorem of [Kliem and Stump, §6](https://doi.org/10.1007/s00454-021-00344-x). Their theorem predates this calculation. No priority is claimed for these restricted results.

Let a numerical semigroup be a cofinite additive submonoid of the nonnegative integers. Write $`m`$ for its least positive element, $`e`$ for the number of minimal generators, $`c`$ for its least conductor, $`n=|S\cap[0,c)|`$, and $`g=c-n`$ for its genus. The Wilf number is $`W=en-c`$; the conjecture asks whether $`W\ge0`$. Define depth by $`q=\lceil c/m\rceil`$. The three conclusions here are:

| Covered family | What establishes it |
|---|---|
| $`e=5`$, $`q\le8`$, all $`m`$ | Published $`c\le3m`$ and $`m\le18`$ results, plus complete integer searches at depths 4–8. The depth-eight census itself includes every possible $`m`$. |
| $`e=5`$, $`m\le30`$, all $`c`$ | Published $`m\le18`$ result; for $`19\le m\le30`$, the first row and two real-box exclusions for $`c>8m`$. |
| $`m=19`$, all $`e,c`$ | A replication: classical $`e\le3`$, a formalized $`e=4`$ theorem, the second row for $`e=5`$, the explicit $`e=6`$ calculation below, and the known $`m\le3e`$ theorem for $`e\ge7`$. |

These are overlapping families, not a verification at all embedding dimensions for $`20\le m\le30`$, nor one at every multiplicity for five generators. Nothing here proves the unrestricted conjecture.

## 1. The bounded-depth integer enumeration

Put $`H=c+m-1`$. For each residue $`r`$ modulo $`m`$, let $`w_r`$ be the least member of $`S`$ in that residue, with $`w_0=0`$. Then $`H=\max_r w_r`$. Each $`w_r`$ is a sum of the four non-$`m`$ generators, since a positive copy of $`m`$ could be removed. A non-$`m`$ generator is itself such a minimum: otherwise it is decomposable. At $`c\le qm`$, all those sums have weight $`\le (q+1)m-1`$. Since each non-$`m`$ generator is greater than $`m`$, each sum uses at most $`q`$ terms. There are at most $`\binom{q+4}{4}`$ exponent vectors, including zero; distinct residues require distinct vectors. Thus
$$5\le m\le {q+4\choose4}.$$
The lower bound follows because two distinct non-$`m`$ minimal generators cannot share a residue, and none has residue zero. This proves finite completeness, rather than assuming an experimental cutoff on $`m`$.

Both programs enumerate generators in increasing order; a proposed generator already represented by smaller ones is not primitive. Conversely, a later larger generator cannot make an earlier smaller one redundant. The upper weight bound is $`B=(q+1)m-1`$. To have $`c\le qm`$ it is necessary and sufficient that **all** integers in $`[qm,B]`$ be represented, since adding $`m`$ then covers every larger integer.

* **Apéry checker.** For the first three non-$`m`$ generators, compute the cheapest representative in each residue through $`B`$. For a proposed fourth generator $`a\equiv s\pmod m`$, every missing top integer $`qm+r`$ must satisfy $`ka+w^{\mathrm{old}}_{r-ks}\le qm+r`$ for some $`k\ge1`$ (residue indices taken modulo $`m`$). The difference is a nonnegative multiple of $`m`$, so this is also sufficient for that integer. Taking upper caps on $`a`$ over all holes does not lose a completion. If there are no holes, all remaining primitive candidates within the weight cap are considered. Word-count prunes count all monomials or all pairs (old minimum, number of new terms); overcounting can only weaken a prune. Complete the minima by adding $`a`$ along each residue cycle. In any cycle, start at the least old value: a path entering it after a whole wrap cannot improve it. One sweep gives the minimum over all nonnegative copies of $`a`$. Evaluate $`c`$ and $`g=\sum_r(w_r-r)/m`$.
* **Membership checker.** Independently maintain the Boolean table of representable integers through $`B`$. If the current prefix misses a top integer $`t`$, a last generator must divide $`t-b`$ for some old represented $`b<t`$, because $`t=b+ka`$ for an integer $`k\ge1`$. Generate all such candidates and remove duplicates. If there is no missing top integer, try every primitive candidate unless the prefix already has conductor at most $`(q-1)m`$, in which case adjoining generators cannot increase it. A separate bound on the number of candidate residue representatives prunes prefixes only if fewer than $`m`$ are possible. Test the whole top interval, then count all gaps and take the largest. The driver requires that no Wilf-score pruning occurred. Only $`(q-1)m<c\le qm`$ is counted.

The minimum in each row below is among the semigroups actually counted in that row:

| $`q`$ | multiplicities enumerated | semigroups of exact depth | minimum $`W`$ |
|---:|---:|---:|---:|
| 4 | 19–70 | 14,128 | 25 |
| 5 | 19–126 | 226,209 | 37 |
| 6 | 19–210 | 1,762,132 | 40 |
| 7 | 19–330 | 9,871,095 | 45 |
| 8 | 5–18 | 578,906 | 0 |
| 8 | 19–35 | 5,966,939 | 55 |
| 8 | 36–70 | 21,552,512 | 112 |
| 8 | 71–120 | 14,851,557 | 235 |
| 8 | 121–200 | 2,537,749 | 462 |
| 8 | 201–300 | 5,450 | 912 |
| 8 | 301–495 | 0 | none |

At depth eight the largest attained multiplicity is 254. The overall zero occurs for $`\langle5,41,42,43,44\rangle`$ ($`c=40,n=8`$). For $`m\ge19`$ the unique minimizer is $`\langle19,51,52,54,75\rangle`$ ($`c=140,n=39,g=101,W=55`$). These are minima for the stated bands, not minima for all conductors.

## 2. How the finite box computations cover every remaining conductor

The genus identity above gives
$$W=(e-1)H-\frac e m\sum_r w_r-\frac{(e-2)(m-1)}2.$$
A counterexample would have integer $`W\le-1`$. Thus, with $`K=(e-2)(m-1)-2>0`$ in the cases used here,
$$2e\sum_r w_r\ \ge\ 2m(e-1)H-mK.\tag{1}$$

Let $`g_i`$ be the non-$`m`$ minimal generators, $`r_i=g_i\bmod m`$. Their distinct nonzero residues generate $`\mathbb Z/m\mathbb Z`$. Give each directed edge $`x\to x+r_i`$ weight $`g_i`$. A path is a sum of generators, so the shortest-path distance from zero to residue $`r`$ is precisely $`w_r`$. Multiplication of all residues by a unit permutes the graph; the relaxed metric and its sums are invariant when edge weights are carried along. This is **not** an assertion that an integer semigroup with fixed generator values survives this relabeling.

For $`c>q_0m`$, integrality gives $`H\ge(q_0+1)m`$. Normalize $`a_i=g_i/H`$ and $`d_r=w_r/H`$. Then $`0<a_i\le1`$, $`\max_r d_r=1`$, and $`1/H\le\min_i a_i/(m+1)`$. Dividing (1) by $`H`$ and using these two upper bounds on $`1/H`$ gives two **necessary** inequalities:
$$
  2e(q_0+1)\sum_r d_r\ge 2m(e-1)(q_0+1)-K,
\qquad
  2e(m+1)\sum_r d_r +mK\min_i a_i\ge2m(e-1)(m+1).\tag{2}
$$

The first checker covers the whole closed unit cube of costs. Every shortest-path distance, the maximum, the sum and the minimum cost are nondecreasing in each edge cost. On a closed box, compute distances at its lower and upper corners. Discard the box if its lower diameter exceeds one, its upper diameter is less than one, or an inequality in (2) **strictly fails** even at the upper corner. Otherwise bisect a longest side and certify both closed children. An unresolved smallest box is never declared successful. All comparisons use scaled integers; cuts are proofs about entire boxes, not values sampled at grid points. Since every actual height gives a point of the cube, success covers unbounded $`H`$.

The second checker uses $`G=\max_i g_i`$, $`b_i=g_i/G`$, $`h=H/G`$, and $`s=\sum_r w_r/G`$. Each actual semigroup lies on a unit face with some $`b_j=1`$. The shortest distance to its primitive residue $`r_j`$ must equal one, so $`h\ge1`$. The first inequality in (2) becomes $`2e(q_0+1)s\ge[2m(e-1)(q_0+1)-K]h`$; the second becomes $`2e(m+1)s+mK\min b_i\ge2m(e-1)(m+1)h`$. Test these with upper left sides and the lower bound $`\max(1,h_{\mathrm{low}})`$ on the right. Reject also if the upper corner’s distance to $`r_j`$ is less than one. This checker uses Dijkstra’s algorithm instead of residue-cycle sweeps, and trisects on each face instead of bisecting the cube. Both share the proved necessary conditions (1)–(2); their independence is computational, not two independent derivations of the inequalities.

At $`e=5,q_0=8`$, the following counts include every generating four-element support. With dyadic denominator $`2^{11}`$ and ternary denominator $`3^7`$, neither checker leaves an unresolved box on any orbit.

| $`m`$ | labeled supports | unit orbits | dyadic nodes | ternary face nodes |
|---:|---:|---:|---:|---:|
| 19 | 3,060 | 172 | 4,872,868 | 1,685,935 |
| 20 | 3,750 | 503 | 8,721,173 | 3,868,679 |
| 21 | 4,830 | 422 | 10,128,146 | 3,892,613 |
| 22 | 5,775 | 581 | 16,349,127 | 6,142,769 |
| 23 | 7,315 | 335 | 13,534,937 | 4,837,346 |
| 24 | 8,490 | 1,165 | 28,968,129 | 11,747,845 |
| 25 | 10,625 | 535 | 18,638,027 | 9,020,569 |
| 26 | 12,155 | 1,019 | 42,529,565 | 16,736,603 |
| 27 | 14,880 | 836 | 46,462,472 | 17,273,219 |
| 28 | 16,835 | 1,466 | 73,921,266 | 25,257,521 |
| 29 | 20,475 | 735 | 79,317,697 | 23,105,433 |
| 30 | 22,620 | 2,902 | 144,217,122 | 42,901,528 |

## 3. Six generators at multiplicity 19: one orbit needs integers

There are $`\binom{18}{5}=8,568`$ labeled supports in 476 unit orbits. At $`q_0=3`$, both checkers exclude exactly 475 orbits. The remaining one has lexicographically first support $`R=(1,3,12,14,15)`$ (zero-based orbit 447), with 18 distinct unit images. **Unresolved does not mean violating.** The dyadic and ternary passes visit 125,054,321 and 65,427,047 nodes respectively, using denominators $`2^{10}`$ and $`3^7`$. Re-running only this orbit at $`q_0=18`$ excludes it for all $`c>18m`$, with 185,871 dyadic and 46,256 ternary nodes ($`2^{11},3^7`$).

For $`3m<c\le18m`$, now enumerate **all 18 labeled supports**, not just the orbit representative. A primitive in residue $`r_i`$ has form $`19k_i+r_i`$ with $`1\le k_i\le18`$, since it is $`>19`$ and at most $`c+18`$. These bounds give $`18\cdot18^5=34,012,224`$ candidate assignments. Different primitive assignments give different semigroups by uniqueness of the minimal generating set. A Boolean membership checker tests the conductor and all five generators’ irreducibility. A second checker visits all assignments in reverse residue order, computes the Apéry set by cyclic minima and independently tests whether each proposed generator can be written using another generator. They agree on **1,170,987** distinct semigroups in the band, with least $`W=12`$ at $`\langle19,40,41,45,46,48\rangle`$ ($`c=78,n=15,g=63`$). The published $`c\le3m`$ theorem supplies the remaining shallow conductors. This reconstructs $`m=19,e=6`$ independently of the Kunz-face calculation of Kliem and Stump.

## Prior results and overlap

* [Bruns, García-Sánchez, O’Neill and Wilburne, *Wilf’s conjecture in fixed multiplicity*](https://arxiv.org/abs/1903.04342) proved $`m\le18`$ without bounds on $`e`$ or $`c`$. [Kliem and Stump](https://arxiv.org/abs/1905.01945) proved $`m=19`$ by a Kunz-cone face enumeration. The multiplicity-19 assertion in this note is an alternative check, not an extension of their theorem.
* For $`e\le3`$, see [Fröberg, Gottlieb and Häggkvist, *On numerical semigroups*](https://doi.org/10.1007/BF02573091), and the explicit [Dobbs–Matthews, Corollary 2.6](https://personal.math.vt.edu/gmatthews/wilf.pdf). For $`e=4`$ we use [Luke Friedrichs’s formal proof, pinned source](https://github.com/LckyLke/wilf-four/tree/0566191b81ccbfe851b21a0706d9224ff54cf76f). Its proof library was rebuilt against its pinned Lean 4.36.0/mathlib dependencies, and its numerical-semigroup theorem was type-checked separately. The transitive axioms reported were `propext`, `Classical.choice`, and `Quot.sound`. That is a replay of Friedrichs’s proof, not a separate proof of the four-generator case. The external Lean build is not needed to run the C++ checkers.
* [Eliahou, *Wilf’s conjecture and Macaulay’s theorem*](https://ems.press/journals/jems/articles/15545) proves $`c\le3m`$, and [Eliahou, *A graph-theoretic approach to Wilf’s conjecture*](https://arxiv.org/abs/1909.03699) proves $`m\le3e`$, both at arbitrary multiplicity.
* [Kaplan, Theorem 24](https://www.math.uci.edu/~nckaplan/research_files/kaplancountingsemigroups.pdf) proves $`2g<3m`$ or $`c-1<2m`$. [Delgado, Eliahou and Fromentin](https://arxiv.org/abs/2310.07742) verify $`g\le100`$, and $`g\le120`$ under $`m\mid c`$; [Li’s fixed-depth counts](https://arxiv.org/abs/2208.14587) are asymptotic counts rather than a Wilf bound at fixed embedding dimension. These parameter ranges overlap ours without covering all our examples: $`\langle25,76,79,82,83\rangle`$ has $`e=5,c=225,n=57,g=168`$, outside those genus/shallow-conductor bounds and beyond $`m=19`$. This comparison concerns the stated hypotheses, not a claim that this individual example was previously open. We do not use a conjectured conductor cutoff or claim an exhaustive priority survey.

## Reproduction

Use Python 3.8+ and a C++17 compiler compatible with GCC or Clang. Run from the extracted directory, offline:

```sh
python3 reproduce.py --quick
python3 reproduce.py --full --jobs 2
```

The quick check compiles all six source files (the two box programs at both dimensions), checks the listed minima directly, reconstructs the support lists, runs a bounded census at $`m=5`$, and checks the exceptional orbit both above and below $`18m`$. It **does not** recalculate the full census or all box trees. The full command does. Use `--finite` or `--boxes` to rerun just one part. Each executable also works on its own. For example:

```sh
c++ -std=c++17 -O3 src/finite_membership.cpp -o finite
./finite 8 19 35
c++ -std=c++17 -O3 -DE=6 src/box_generator.cpp -o faces
./faces 19 18 7 447 448
```

The interval in the second command to a box checker is a half-open range of orbit IDs; use `0 100000` for all. The compact manifest `results.json` contains the expected counts, node totals, minima and source hashes. In addition to comparing those values, the driver independently reconstructs all unit orbits and checks that each successful binary tree or ternary face forest has the required leaf count. The hashes detect file changes; they are not substitutes for rerunning the computations.
