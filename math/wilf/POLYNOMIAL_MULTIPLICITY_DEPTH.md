# Bounded conductor ratios in fixed polynomial multiplicity bands

**Theorem.** Fix $`R\ge3`$. If a sequence of numerical semigroups has $`W<0`$, $`e\to\infty`$, $`e^{R-1}=o(m)`$ and $`m=O(e^R)`$, then $`c/m=O(1)`$ along that sequence. This is a necessary condition on hypothetical counterexamples, not a numerical cutoff on $`c/m`$, a bound uniform in $`R`$, or a proof of general Wilf.

Use the notation and fixed-rank concentration theorem of [the quartic strip and fixed-rank bands](QUARTIC_MULTIPLICITY_STRIP.md). In particular there are $`m-o(m)`$ squarefree degree-$`R`$ Apéry words with $`k=0`$, and $`\sum_x\lambda_x k_x=O_R(m)`$. Call these words good. Their distinct weights occupy all but $`o(m)`$ entries of $`[H-m+1,H]`$. Put $`d=e-1`$.

## The fraction of occupied tuples is bounded away from one

Pass to a subsequence with $`m/e^R\to\beta`$. By the fixed-rank theorem, $`\beta>0`$. Let $`G\subseteq[d]^R`$ be the ordered tuples of good words, under uniform product measure, and $`\alpha=\lim\Pr(G)=R!\beta`$. Define $`\varphi(t)=d^{-1}\sum_j\exp(it a_j/m)`$. The unconditional characteristic function of the ordered sum is $`\varphi(t)^R`$. Conditional on $`G`$, it is the characteristic function of the nearly full interval of length $`m`$, so its modulus tends to $`2/\pi`$ at $`t=\pi`$ and to zero at $`t=2\pi`$. The rotating starting phase is irrelevant. The complement has probability $`1-\alpha+o(1)`$; thus
```math
 \limsup|\varphi(2\pi)|^R\le1-\alpha,\qquad
 \liminf|\varphi(\pi)|^R\ge2\alpha/\pi-(1-\alpha).
```
Rotate the one-axis phases at $`t=\pi`$ so their mean is real and use the squared cosine inequality $`(\mathbb E\cos\theta)^2\le\mathbb E\cos^2\theta`$. It gives $`|\varphi(\pi)|^2\le(1+|\varphi(2\pi)|)/2`$. Consequently
```math
 (1+2/\pi)\alpha-1
 \le \left[\frac{1+(1-\alpha)^{1/R}}2\right]^{R/2}.
```
The left side increases strictly and the right side decreases strictly on $`[0,1]`$. At $`\alpha=1`$ the inequality fails, since $`2/\pi>2^{-R/2}`$. In particular $`0<\alpha<1`$; the unique equality root also gives a strict quantitative upper bound on $`\beta`$ when divided by $`R!`$.

## Unbounded depth forces full occupation

Suppose $`Q=H/m\to\infty`$ on a subsequence, and pass further so that $`m/e^R\to\beta`$. From each good word $`y`$, delete an axis of largest generator weight to obtain a parent $`x`$. Its removed weight is greater than $`(H-m)/R`$, so $`k_x\ge\lfloor(Q-1)/R\rfloor`$. A parent has at most $`d`$ children, giving a set of at least $`(m-o(m))/d`$ such parents with uniformly divergent $`k_x`$.

For any degree-$`(R-1)`$ word $`x\in D`$ let $`M(x)`$ count missing successors and $`U(x)`$ count present successors that are not good. We have $`M(x)\le\lambda_x`$. On the set just constructed, the mark budget implies $`\sum M(x)=o(m)`$. Over all degree-$`(R-1)`$ parents, $`\sum U(x)=o(m)`$ because there are $`o(m)`$ nongood degree-$`R`$ children, each with at most $`R`$ parents. Thus one of the constructed parents $`x_*`$ has $`M(x_*)+U(x_*)=o(d)`$.

Set $`A=H-w(x_*)`$. Every axis giving a good completion has weight in $`[A-m+1,A]`$. Call the axes in this interval typical; all but $`o(d)`$ axes are typical. Since $`G`$ has positive limiting probability and $`R`$ is fixed, there is a good tuple with only typical axes. Its total weight is in $`[H-m+1,H]`$, so $`|A-H/R|\le m`$. Each degree-$`(R-1)`$ parent made only of typical axes then has $`k_x\ge Q/R-R`$. Applying the mark bound again gives $`\sum M(x)=o(m)`$ over all typical parents. The same $`o(m)`$ bound on $`\sum U(x)`$ holds without restriction.

Condition on all but one coordinate of an ordered tuple. If the resulting parent is not in $`D`$ the conditional probability $`f`$ of membership in $`G`$ is zero. For a parent in $`D`$ it is $`1-(M(x)+U(x))/d`$, including parents with repeated axes. Thus on typical parents $`f(1-f)\le(M(x)+U(x))/d`$. Each parent has at most $`(R-1)!`$ orderings, giving mean conditional variance $`o(m)/d^R+o(1)=o(1)`$, with the second term covering nontypical axes. This holds for each coordinate. Product variance tensorization (the Efron–Stein inequality) bounds $`\operatorname{Var}(1_G)`$ by the sum of these conditional variances, hence by $`o(1)`$. This contradicts $`\operatorname{Var}(1_G)\to\alpha(1-\alpha)>0`$. An unbounded depth sequence would admit such a subsequence, proving the theorem.

## Corollary for polynomial multiplicity

For each fixed integer $`K\ge3`$ there are constants $`E_K,C_K`$ such that every counterexample with $`e\ge E_K`$ and $`m\le e^K`$ has $`c\le C_Km`$. Otherwise choose a counterexample sequence with both $`e\to\infty`$ and $`c/m\to\infty`$. The [earlier cubic theorem](https://github.com/anon5376/math-replication-lab/blob/412ba84e7240eab309cae041b04ad3ff96765bd3/math/wilf/STRONGER_CUBIC_BOUND.md) gives $`m/e^2\to\infty`$. Pass to a subsequence on which each ratio $`m/e^j`$, for $`j=3,\ldots,K`$, converges in the extended nonnegative reals. The first index $`R`$ with finite limit exists since $`m/e^K\le1`$. Then $`e^{R-1}=o(m)`$ and $`m=O(e^R)`$, contrary to the theorem. No value of $`C_K`$ or $`E_K`$ is asserted.
