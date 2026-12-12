# Wilf's inequality in a cubic multiplicity range

**Theorem.** Let $`S`$ be a numerical semigroup of multiplicity $`m`$, embedding dimension $`e`$, and conductor $`c`$. Put $`n=|S\cap[0,c)|`$. If $`e\ge 16\,384`$ and $`m\le e^3/16\,384`$, then $`en\ge c`$.

This is a partial result on Wilf's conjecture. It puts no additional restriction on the conductor, the second generator, or the residues of the generators. The proof is analytic and does not use exhaustive search.

## Apéry words and the carry estimate

Write $`d=e-1`$, and let $`a_1,\ldots,a_d`$ be the minimal generators other than $`m`$. Choose the lexicographically least factorization of each Apéry element using those generators. The resulting set $`D\subset\mathbb N^d`$ has $`m`$ members and is closed under taking coordinatewise smaller vectors. Indeed, if a divisor word of a chosen vector were not Apéry, adding the other factors would contradict the Apéry property of the chosen vector. A lexicographic improvement for the divisor would also improve the chosen vector.

Write $`w(x)=\sum_i a_i x_i`$, $`H=c+m-1=qm+r`$ with $`0\le r<m`$, and $`\ell=m-r-1`$. For $`x\in D`$ define $`k_x,u_x`$ by $`H-w(x)=mk_x+u_x`$, $`0\le u_x<m`$. Since $`H`$ is the largest Apéry element, all $`k_x`$ are nonnegative. The values $`u_x`$ run through the residues once. In each residue, $`k_x`$ counts the semigroup elements strictly below $`c`$, so $`n=\sum_{x\in D}k_x`$. Define

```math
\lambda_x=\sum_{i:\,x+\mathbf e_i\notin D}(x_i+1),
\qquad
h_p=\bigl|\{x\in D:|x|=p\}\bigr|.
```

For $`y\in D`$ of degree $`p=|y|\ge2`$, sum the $`p`$ parent deficits, counting $`y_i`$ copies of $`y-\mathbf e_i`$. This gives

```math
\sum_{i:\,y_i>0}y_i k_{y-\mathbf e_i}
=q+(p-1)k_y+\eta_y,\qquad
\eta_y=\frac{r+(p-1)u_y-\sum_{i:\,y_i>0}y_i u_{y-\mathbf e_i}}m.
```

In the sum of these identities over all composite words, a parent $`x\ne0`$ is used $`d+|x|-\lambda_x`$ times, while $`0`$ is not used. Using $`k_0=q`$ and $`c=qm-\ell`$ yields

```math
en-c=\ell+\sum_{x\in D}\lambda_xk_x+\sum_{|y|\ge2}\eta_y.
```

Bounding each parent residue by $`m-1`$ gives

```math
-\eta_y\le\left\lfloor\frac{(p-1)(m-1-u_y)+\ell}{m}\right\rfloor
\le p-2+\mathbf1_{u_y<\ell}.
```

There are at most $`\ell`$ exceptional residues. Consequently it suffices to cover all layer costs $`(p-2)h_p`$, $`p\ge3`$, with $`\sum_x\lambda_x k_x`$.

## One mark per parent handles the low layers

Let $`b_{p-1}`$ be the number of degree-$`(p-1)`$ words with a child. These parents each have $`k_x\ge1`$, since an added generator exceeds $`m`$. Their total $`\lambda_x`$ is

```math
(d+p-1)b_{p-1}-p h_p
```

by counting the $`p`$ possible deletions with multiplicity at each child. Thus one mark per such parent covers layer $`p`$ if $`(d+p-1)b_{p-1}\ge(2p-2)h_p`$.

For $`3\le p<e/2+1`$, that inequality cannot fail here. To see this, write $`h_p=\binom{s+p-1}{p}`$ with $`s\ge1`$. Apply the condensed Macaulay theorem ([Eliahou, Theorem 5.10](https://arxiv.org/pdf/1703.01761)) to the ordinary graded monomial quotient whose standard monomials are the divisors of the degree-$`p`$ words. Its degree-$`(p-1)`$ dimension is $`b_{p-1}`$. The theorem gives

```math
b_{p-1}\ge\frac{p h_p}{s+p-1},
\qquad
m\ge\sum_{j=0}^{p}\binom{s+j-1}{j}=\binom{s+p}{p}.
```

Failure of the layer inequality would give $`s>pd/(2p-2)-(p-2)/2\ge(e+1-p)/2>e/4`$, hence $`m>e^3/384`$, a contradiction. Different layers use different parent degrees, so all these single-mark allocations are compatible.

## Divisor boxes in a hypothetical counterexample

Suppose $`en<c`$. Set $`A=e/16\,384`$, so $`A\ge1`$ and $`m\le Ae^2`$. Let $`K=\max_{x\in D}|x|`$. If $`K<e/2`$, the low-layer estimates already close the proof, so assume $`K\ge e/2`$.

For any $`x\in D`$, pair each $`y\le x`$ with $`x-y`$. The two real deficits add to $`2H-w(x)\ge H`$, so the two corresponding floors add to at least $`q-1`$. Therefore

```math
n\ge\frac{q-1}{2}\prod_i(x_i+1).
```

Here $`q\ge K`$. If $`K\ge 2m/e+1`$, applying the estimate to a degree-$`K`$ word gives $`en\ge(m+e)(q-1)\ge mq\ge c`$. Thus $`K<2Ae+1`$. Since $`en<c\le mq`$ and $`q\ge2`$, the box of every word has fewer than $`4Ae`$ points.

If $`p=|x|\ge e/16`$ and no coordinate exceeds $`p/2`$, separate its coordinates into two groups with sums at least $`p/4`$ (stop the first group when its sum first reaches $`p/4`$). The box then has at least $`(p/4+1)^2>e^2/4096\ge4Ae`$ points, impossible. Thus $`x`$ has a unique dominant coordinate exceeding $`p/2`$. The product of the other coordinate lengths is at least one plus their sum, so the box bound implies that the sum of the other coordinates is less than $`128A`$.

## Shifting the high words

Let $`F(t)=\sum_{x\in D,\,|x|\ge t}|x|`$. We can choose an integer $`P\in[\lceil e/8\rceil,\lfloor e/4\rfloor]`$ with $`F(P-3)\le2F(P)`$. In fact, take thresholds spaced by three from $`\lceil e/8\rceil`$. Their ratios $`F(P-3)/F(P)`$ telescope, their product is at most $`mK\le3e^5`$, and there are at least $`e/32`$ thresholds. The denominators are positive since $`K\ge e/2`$. The inequality $`e/32\ge\log_2(3e^5)`$ holds at $`e=16\,384`$ and the difference increases thereafter. Not all the ratios can exceed two.

For $`y\in D`$ of degree $`p\ge P`$ with dominant coordinate $`i`$, put

```math
L_p=\lceil 8p/e\rceil+2,\qquad f(p)=p-L_p,\qquad \phi(y)=y-L_p\mathbf e_i.
```

We have $`L_p\le p/4`$. The old transverse degree is less than $`128A=e/128\le p/16`$, so the dominant coordinate persists through the shift, even after adding one unit in a transverse direction. The function $`f`$ is nondecreasing and satisfies $`f(p+2)>f(p)`$. Thus an image $`x=\phi(y)`$ admits at most two preimages: the degree of a preimage has at most two possibilities, and the dominant coordinate is determined by $`x`$.

For every such preimage, $`k_x\ge L_p`$: the original $`y`$ shows that at least $`L_p a_i`$ weight remains above $`x`$ and below $`H`$. After setting aside one mark per live parent for the low layers, the high-word images therefore supply at least

```math
\frac4e\sum_{|y|\ge P}|y|\,\lambda_{\phi(y)}
```

marks. Indeed $`k_x-1\ge8p/e`$ for each of its at most two preimages.

To bound this weighted sum, ignore the dominant direction and count one unit of $`\lambda_{\phi(y)}`$ per missing transverse successor. A successful transverse successor $`z=\phi(y)+\mathbf e_j`$ has the same dominant direction, degree $`|z|=f(p)+1\ge p/2`$, and $`|z|\ge f(P)+1\ge P-3`$. As $`P-3\ge e/16`$, it has fewer than $`128A`$ occupied transverse coordinates, each giving at most one parent and hence at most two preimages $`y`$. Each has $`p\le2|z|`$. In total the loss charged to a fixed $`z`$ is at most $`512A|z|`$. It follows that

```math
\sum_{|y|\ge P}|y|\,\lambda_{\phi(y)}
\ge(d-1)F(P)-512A F(P-3)
\ge(d-1-1024A)F(P)
\ge(e/2)F(P).
```

The remaining high-word marks are therefore at least $`2F(P)`$, more than the high-layer costs $`\sum_{p\ge P}(p-2)h_p\le F(P)`$. The lower layers used at most one reserved mark per parent. This covers the whole carry estimate and contradicts $`en<c`$, proving the theorem.

## References and scope

- Shalom Eliahou, [*Wilf's conjecture and Macaulay's theorem*](https://doi.org/10.4171/JEMS/807), especially the condensed Macaulay inequality (Theorem 5.10 in the [preprint](https://arxiv.org/abs/1703.01761)).
- Shalom Eliahou, [*A graph-theoretic approach to Wilf's conjecture*](https://arxiv.org/abs/1909.03699), gives the earlier $`m\le3e`$ sufficient condition.
- Dario Spirito, [*Wilf's conjecture for numerical semigroups with large second generator*](https://arxiv.org/abs/1710.09245), gives quadratic multiplicity bounds under a hypothesis on the second generator.

The constant here is sufficient, not asserted optimal. The proof has been checked independently within the project; this is not an external refereeing or priority claim.
