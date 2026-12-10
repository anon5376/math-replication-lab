# Five generators with a two-generator quotient by five

**Theorem.** If a numerical semigroup $`S`$ has five minimal generators and $`T=S/5=\{x\in\mathbb N:5x\in S\}`$ has two minimal generators, then $`S`$ satisfies Wilf’s inequality. The conductor and actual multiplicity of $`S`$ are unrestricted. This does not settle all five-generator semigroups.

Write $`T=\langle M,v\rangle`$ with $`v>M`$ and $`\gcd(M,v)=1`$, and $`F=Mv-M-v`$. Use the [coset identities, staircase area bound and cyclic cap](QUOTIENT_BY_FOUR.md#coset-identities-and-rectangle-bounds) with $`d=5`$. For clarity, the finite steps below certify enclosing parameter regions using exact integer comparisons. They do not sample $`v`$ or enumerate an arbitrarily truncated semigroup list.

## Easy branches

If $`M\le6`$ then $`m\le5M\le30`$, covered by the [earlier exact verification](https://github.com/anon5376/math-replication-lab/blob/f5147bfb2276f362ff344c1032f9d9a0673ff37f/math/wilf/depth-eight/README.md). For any outsider $`b\in S`$ not divisible by 5, we have $`b\in T`$ and $`5T+b\mathbb N\subseteq S`$. Its five classes are $`kb+5T`$, $`0\le k<5`$, with total genus $`5(F+1)/2+2(b-1)`$. Since $`c\ge5F+1`$, it follows that $`W\ge(3/2)c-10b`$. If $`5\nmid m`$, use $`b=m`$ and the already verified range $`c\le8m`$ below which this criterion might not suffice. If $`5M`$ or $`5v`$ is decomposable, no proper factorization can have a summand divisible by 5: that would split it in $`5T`$, contradicting primitivity in $`T`$. Its least atom $`b`$ is then an outsider with $`b\le5v/2`$. The bound $`c\ge5(M-1)v-5M+1`$ makes $`(3/2)c-25v>0`$ for $`M\ge7`$ and $`v>M`$. Hence it remains to consider $`m=5M`$ with both $`5M,5v`$ primitive and exactly three outsiders.

## Analytic large quotient multiplicity

Write $`K_i`$ for start counts in the four nonzero classes, $`q_i=1-1/K_i`$ and $`s_i=t_i/(Mv)`$. Removing every zero-sum subword of outsiders leaves a word of length at most four: a longer word has repeated prefix residues modulo 5. Enumerate words with no nonempty zero-sum subword; the resulting bounds on $`K_i`$ are in the table below. From the rectangle and cyclic cap bounds,
```math
 \frac{t_i-\delta_i}{Mv}\le H(q_i,s_i):=s_i-\frac{s_i^2}{2q_i},\qquad
 0\le s_i\le q_i .
```
The individual maximum is $`q_i/2`$. If $`s_i+s_j\le q_k\le q_i+q_j`$, weighted Cauchy bounds their combined contribution by $`H(q_i+q_j,q_k)`$. If $`2s_i\le q_k`$, the bound on class $`i`$ is $`H(q_i,\min(q_i,q_k/2))`$.

| Outsider classes up to unit multiplication | Start counts | Constraint used | Upper bound on the sum (rounded up) |
|---|---|---|---|
| 1,1,1 | 3,6,10,15 | $`s_i\le i q_4/4`$ | 1.422945 |
| 1,1,2 | 3,4,7,9 | $`s_1+s_2\le q_3`$ | 1.470856 |
| 1,1,3 | 3,6,5,8 | $`s_1+s_3\le q_4`$ | 1.468159 |
| 1,1,4 | 3,4,5,6 | $`2s_1\le q_2`$ or $`2s_4\le q_3`$ | 1.461198 |
| 1,2,3 | 3,4,4,5 | $`s_1+s_3\le q_4`$ or $`2s_2\le q_4`$ | 1.401667 |

These are the five orbits of three-element multisets of nonzero residues. For the equal-class case $`\alpha_i=i a`$, where $`a`$ is the least outsider. For patterns 112 and 113 the missing-class minimum is respectively $`\alpha_1+\alpha_2`$ or $`\alpha_1+\alpha_3`$. For 112, with least class-1 atom $`x`$ and class-2 atom $`z`$, the first three minima are $`\min(x,3z),\min(z,2x),\min(3x,x+z,4z)`$; for 113 use $`\min(x,2z),\min(z,3x),\min(4x,x+z,3z)`$ for classes 1,3,4. For 114 the least class-1 and class-4 atoms $`x,z`$ satisfy either $`2x\le3z`$, so $`\alpha_2=2\alpha_1`$, or $`2x>3z`$, so $`\alpha_3=2\alpha_4`$. For 123, each zero-sum-free word in class 4 splits into classes 1+3 or 2+2, giving $`\alpha_4=\min(\alpha_1+\alpha_3,2\alpha_2)`$. Subtracting the common nonnegative $`Y`$ and taking positive parts preserves the stated inequalities.

The coset identity bounds $`W`$ below by $`(15/2)F+3/2-5\sum_i(t_i-\delta_i)`$. The worst upper sum is less than $`1.47086`$, giving
```math
 W>0.1457 Mv-(15/2)(M+v)+3/2>0\qquad(M\ge103,\ v>M).
```
For equal classes, the sharper first-row sum gives positivity already for $`M\ge39`$.

## Equal outsider class, $`7\le M\le38`$

Write the atoms as $`a,a+5u,a+5w`$. Neither $`u`$ nor $`w`$ belongs to $`T`$. There exist distinct residue indices $`d_1,d_2\in[1,M-1]`$ with $`u\equiv d_1v,\ w\equiv d_2v\pmod M`$; if the indices agreed, one atom would differ from another by a multiple of $`5M`$. Exchange the labels to make $`d_1<d_2`$, and use continuous normalized variables $`z_1=u/v\in[0,d_1]`$ and $`z_2=w/v\in[0,d_2]`$. In class $`ka`$, the starts are $`p u+q w`$ for $`p+q\le k`$. At row $`j`$ the rectangle height multiplied by $`M/v`$ is the maximum of $`(r-pz_1-qz_2)_+`$ over those starts with $`j<M-r`$ and $`r=(p d_1+q d_2)\bmod M`$. Both $`\tau_k/v`$ and $`\delta_k/v`$ are nonincreasing in $`z_1,z_2`$.

Let $`A=a/v`$ and $`Y'=Y/v`$. Using $`Y'\ge k A-5\tau_k/v`$ at indices $`0\le i\le2<j\le4`$ and interpolating to index $`5/2`$ gives
```math
 4Y'-10A\ge -\frac{10}{j-i}\bigl[(2j-5)\tau_i/v+(5-2i)\tau_j/v\bigr].
```
The exact identity for $`W/v`$ has the additional terms $`(15/2)(M-1)-(15M-3)/(2v)+5\sum_k\delta_k/v`$. In each closed box use the lower corner to upper-bound the $`\tau`$ terms, the upper corner to lower-bound the $`\delta`$ terms, and $`v\ge M+1`$. The verifier bisects the box only when all six lower bounds fail. It certifies 8,416 phase pairs using 92,788 boxes, depth at most eight, with no unresolved point; the bisection grid does not restrict the actual parameters.

## Mixed classes, $`7\le M\le102`$

Normalize weights by $`D=5v`$ and put $`h=(c+m-1)/D`$, $`A_i=a_i/D`$ for the three outsider atoms. The quotient-zero Apéry rows are $`0,1,\ldots,M-1`$. In each other class the $`M`$ rows are minima over the zero-sum-free anchor words, followed by steps of weight one. A fixed priority order on anchors for ties ensures each active anchor owns a consecutive prefix of its forward run: a better or earlier representation of a missing prefix would extend to contradict the chosen representation. Let $`\Delta`$ be the sum of the deficits from $`h`$ over these four classes. The Apéry genus formula gives
```math
 W/D=\Delta/M-(M-1)/2-3(5M-1)/(10v).
```
If $`W<0`$ then $`\Delta<R:=M[(M-1)/2+3(5M-1)/(10(M+1))]`$. If $`b=\min A_i`$, some class without an individual atom forces $`h\ge2b`$. Translating all pure rows by the cheapest atom gives $`\Delta/M\ge h-b-(M-1)/2`$. Consequently $`h<2M+1`$, and all atom weights lie in $`[0,2M+1]`$.

The first checker stage encloses the four real variables by closed boxes. In units of its integer denominator $`Q`$, an anchor with interval $`[a,b]`$ can own at most $`C=\min(M,\lfloor(h_1-a)/Q\rfloor+1)`$ rows if the upper height is $`h_1`$. If the total capacities are inadequate, the class is impossible. For an allowed run length $`\ell`$ its deficit is bounded below by
```math
 Q\left[\ell(C-1)-\ell(\ell-1)/2\right]-
       \ell\bigl[(h_1-h_0)+(b-a)\bigr].
```
Use the largest error per row and fill smallest capacities first: this leaves the largest unused capacities, maximizing the sum of their convex triangular numbers and hence minimizing the first term. The cheapest translated pure run also gives a classwise lower bound. On narrow boxes the verifier tightens these via exact knapsack over the lengths, using the stronger per-anchor lower bound $`\ell\max((\ell-1)Q,h_0-b)-Q\ell(\ell-1)/2`$. It closes any box for which the four lower deficits reach $`QR`$, or for which the height or capacities are infeasible. This leaves 94 boxes after 1,945,646 nodes in 384 pattern strata.

In the second stage restore actual modular phases. Write the three atom residues as $`a_i=\lambda R_i+5n_i`$ for the formal pattern $`R_i`$ and a unit $`\lambda\bmod5`$. For an anchor word $`p`$ in formal residue $`r`$, put $`k=(p\cdot R-r)/5`$. The phase along the $`v`$-step ordering in its quotient class is $`(p\cdot n+\lambda k)/v\bmod M`$, interpreting division as inversion modulo $`M`$. Rotating the origin in each class by $`r n_1/v`$ puts the phase in the form $`s p_2+t p_3+u k\bmod M`$. Thus iterating over all $`M^3`$ triples $`(s,t,u)`$ covers every actual orientation and phase, and may safely include unrealizable ones. At each box corner compute all row minima by two forward sweeps around the phase cycle. Each row is coordinatewise nondecreasing in atom weights. Corner minima give lower/upper actual heights, and, if those meet the prescribed height interval, each row contributes at least the positive part of the resulting lower height minus its upper weight. All 33,256 box/phase checks pass on the original widths. This closes the last range without imposing any upper bound on $`v`$.

Both certificate stages and the equal-class checker are in [verify_quotient_five.js](verify_quotient_five.js).
