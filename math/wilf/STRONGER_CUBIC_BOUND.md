# A stronger cubic range for Wilf's inequality

**Theorem.** Let $`S`$ be a numerical semigroup with embedding dimension $`e`$, multiplicity $`m`$, conductor $`c`$, and $`n=|S\cap[0,c)|`$. Suppose that $`e\ge 524\,288`$ and

```math
m\le \binom{(6e-1)/7}{3},
```

where the binomial coefficient uses its polynomial definition for real upper arguments. Then $`en\ge c`$. The leading coefficient of the multiplicity cutoff is $`36/343`$. The proof is analytic and imposes no additional condition on $`c`$ or on the generators.

The [earlier cubic bound](CUBIC_MULTIPLICITY_BOUND.md) covers a smaller multiplicity range but starts at a lower embedding dimension. Both theorems are partial results on Wilf's conjecture.

## Notation and the two carry bounds

Use the Apéry words $`D`$, endpoint weights $`\lambda_x`$, levels $`h_p`$, and heights $`k_x,u_x`$ defined in [the earlier proof](CUBIC_MULTIPLICITY_BOUND.md#apéry-words-and-the-carry-estimate). In particular $`d=e-1`$, $`H=c+m-1=qm+r`$, $`\ell=m-r-1`$, and $`H-w(x)=mk_x+u_x`$ with $`0\le u_x<m`$. Write $`W=en-c`$. The earlier proof gives

```math
W=\ell+\sum_x\lambda_x k_x+\sum_{|y|\ge2}\eta_y,\qquad
-\eta_y\le\left\lfloor\frac{(|y|-1)(m-1-u_y)+\ell}{m}\right\rfloor.
```

In particular the total cost after using the reserve $`\ell`$ is at most $`\sum_{p\ge3}(p-2)h_p`$.

We also have the sharper bound

```math
W\ge\sum_x\lambda_x k_x-\frac m2-\sum_{p\ge4}(p-3)h_p.
```

To see this, replace $`|y|-1`$ by $`2`$ in the floor, allowing an error of at most $`(|y|-3)_+`$. The floored terms with coefficient $`2`$ are nonnegative, so we can sum over all $`m`$ residues, including those corresponding to words of degree zero or one. If $`g=\gcd(2,m)`$, then

```math
\sum_{t=0}^{m-1}\left\lfloor\frac{2t+\ell}{m}\right\rfloor
=\frac{m-1+g-1}{2}+g\left\lfloor\frac{\ell}{g}\right\rfloor
\le\frac m2+\ell.
```

Indeed, the remainders $`2t+\ell\bmod m`$ run through the residues congruent to $`\ell\bmod g`$, each $`g`$ times. This calculation uses only the one global reserve $`\ell`$.

For a nonempty layer $`p\ge2`$, let $`b_{p-1}`$ count the degree-$`(p-1)`$ words with a child. One height unit at every such parent supplies exactly $`(d+p-1)b_{p-1}-ph_p`$ endpoint marks, by counting the incoming occurrences at each child with multiplicity. The condensed Macaulay inequality gives, on writing $`h_p=\binom{v+p-1}{p}`$,

```math
b_{p-1}\ge\frac{p h_p}{v+p-1},\qquad m\ge\binom{v+p}{p}.
```

This applies to the homogeneous monomial quotient for the divisor closure of the chosen ordinary degree-$`p`$ layer, not to a weighted semigroup grading. See [Eliahou, Theorem 5.10](https://arxiv.org/abs/1703.01761).

## Covering the high layers

Let $`s=\lceil\log_2m\rceil`$, $`K=\max_{x\in D}|x|`$, and $`F(t)=\sum_{|x|\ge t}|x|`$. Suppose $`e\ge128s^2`$ and $`K\ge e/2`$. Every Apéry word has at most $`s`$ occupied coordinates: its divisor box contains at least $`2^{|\mathrm{supp}(x)|}`$ points. Also $`K<m`$ by the chain of successive divisors of a largest word.

Choose $`P\in[\lceil e/8\rceil,\lfloor e/4\rfloor]`$ with $`F(P-2s-1)\le2F(P)`$. For thresholds spaced by $`2s+1`$ starting at $`\lceil e/8\rceil`$, the ratios $`F(P-2s-1)/F(P)`$ telescope, with product at most $`mK\le m^2`$. There are at least $`e/[16(2s+1)]\ge e/(48s)\ge2s`$ thresholds, so at least one ratio is at most two. Their denominators are positive as $`K\ge e/2`$.

For each $`y`$ of degree $`p\ge P`$, choose a largest coordinate, breaking ties deterministically, and remove $`L_p=\lceil8sp/e\rceil+2`$ copies in that coordinate to obtain $`\phi(y)=x`$. Here $`L_p\le32sp/e\le p/(4s)`$, so the chosen coordinate remains positive. The map $`p\mapsto p-L_p`$ is nondecreasing and increases strictly after two steps, so each image has at most two possible original degrees and at most $`s`$ choices for the removed axis. Each preimage of degree $`p`$ guarantees $`k_x-1\ge8sp/e`$. Thus, after reserving one height unit per live word for the low layers, the images supply at least

```math
\frac4e\sum_{|y|\ge P}|y|\lambda_{\phi(y)}
```

endpoint marks. For a given image, this inequality follows by summing over at most $`2s`$ preimages.

Each image starts with $`d`$ potential missing directions; subtract one for each successful successor. A successor $`z`$ has at most $`s`$ possible predecessor directions, and each predecessor has at most $`2s`$ preimages. Every such preimage has degree $`p\le 2|z|`$, and $`|z|\ge P-2s-1`$, since $`P-L_P+1\ge P-2s-1`$ and $`p-L_p`$ is nondecreasing. Thus the total weighted loss is at most $`4s^2F(P-2s-1)`$, giving

```math
\sum_{|y|\ge P}|y|\lambda_{\phi(y)}
\ge(d-8s^2)F(P)\ge(e/2)F(P).
```

The high words can therefore use at least $`2F(P)`$ marks in excess of all first marks.

## Completing the proof

Under the theorem's hypotheses, $`m<e^3`$ and $`e\ge128(3\log_2e+1)^2`$: the latter holds at $`e=2^{19}`$, and $`e/(3\log_2e+1)^2`$ is increasing thereafter. Thus the support-based estimate applies whenever $`K\ge e/2`$.

First suppose $`m\le e^3/15`$. For $`p=3`$, if the first marks on the parents did not cover $`(p-2)h_p`$, the shadow inequality would give $`v>(3d-2)/4`$, and hence $`m>\binom{(3e+7)/4}{3}>e^3/15`$. For $`4\le p<e/2+1`$, an analogous failure would imply $`v>(e+1-p)/2>e/4`$ and thus $`m>\binom{e/4+4}{4}>e^4/6144\ge e^3`$. In fact the condition for failure in either case is $`v>pd/(2p-2)-(p-2)/2`$, obtained by substituting the Macaulay lower bound into $`(d+p-1)b_{p-1}<(2p-2)h_p`$. If $`K<e/2`$ this settles all layers; otherwise reserve the first marks below $`P`$ and use the high-word estimate above $`P-1`$. The first carry bound proves $`W\ge0`$.

Now suppose $`m\ge e^3/15`$. Use the sharper averaged carry bound. For the cubic layer, write $`h_3=\binom{t}{3}`$ if it is nonempty. Since $`h_3\le m\le\binom{(6e-1)/7}{3}`$, its first marks contribute at least

```math
(e+1)b_2-3h_3\ge\left(\frac{3(e+1)}{t}-3\right)h_3
\ge\left(\frac12+\frac4e\right)h_3.
```

For $`4\le p\le e/2`$, the parameter $`v`$ satisfies $`v\le(24m)^{1/4}\le e/4`$, using $`m<e^3`$ and $`e\ge6144`$. Therefore $`d+p-1\ge2(v+p-1)`$, and the first marks supply at least $`ph_p`$, leaving at least $`3h_p`$ after the cost $`(p-3)h_p`$. For high layers $`p\ge P`$, if needed, use the $`2F(P)`$ excess marks from the shift; they also leave at least three marks per word after paying their cost. These two allocations use distinct height units, even when a shifted image is a low-degree parent.

The number of words of degrees zero, one and two is $`U\le\binom{e+1}{2}`$. Altogether

```math
W\ge\left(\frac12+\frac4e\right)(m-U)-\frac m2
\ge\frac4{15}e^2-\left(\frac12+\frac4e\right)\frac{e(e+1)}2\ge0.
```

The last inequality holds for $`e\ge140`$, completing the proof. The argument makes no claim of priority or external refereeing.
