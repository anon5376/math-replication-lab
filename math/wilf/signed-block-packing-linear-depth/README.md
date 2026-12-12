# Signed block packing at linear depth

For a numerical semigroup $S$, let $m,e,c$ be its multiplicity, embedding dimension, and conductor, and let $n=|S\cap[0,c)|$. Write the nonmultiplicity generators as $a_1,\ldots,a_d$, where $d=e-1$. For each residue modulo $m$, choose a factorization of its least semigroup element by an additive lexicographic tie rule. The resulting canonical Apéry section $D$ has one word for each residue. Let
$$
 Q=c/m,\qquad \mu=\frac1m\sum_{x\in D}|x|,\qquad
 B=\max\!\left(1,\frac{\max_i a_i-\min_i a_i}{m}\right).
$$

**Theorem.** If $\mu\ge100$, $e\ge20$, and
$$
 Q\ge\max\{10^5 B\mu,\ 100e\},
$$
then $en\ge c$. There is no restriction on the ratio $\mu/e$.

**Finite-certificate companion.** The same conclusion holds if $\mu\ge1280$, $e\ge10$, and $Q\ge\max\{10^6B\mu,\ 100e\}$. This version uses the one-variable interval certificate below. The first theorem is analytic.

## 1. Integer marks and a marked rank comparison

Write $H=c+m-1$, $w(x)=\sum_i a_ix_i$, $K=\max_D|x|$, and $\gamma_i=a_i/m$. Let
$$
 t_x=\left\lfloor(H-w(x))/m\right\rfloor,\qquad
 f_x=(H-w(x))/m-t_x .
$$
All $t_x$ are nonnegative integers. The fractional parts $f_x$ run over $0,1/m,\ldots,(m-1)/m$ because $D$ contains one word per residue. Also $n=m\mathbb E_D t_X$ by counting the elements below $c$ in each residue. If a subword of $x\in D$ were noncanonical, replacing it by a better word in its residue would improve $x$ in weight or additive tie order. Thus $D$ is hereditary.

Define $\lambda(x)=\sum_{i:x+e_i\notin D}(1+x_i)$ and $\Psi=\mathbb E_D[\lambda(X)t_X]$. Here $e_i$ is the $i$-th coordinate vector. Reindexing the accepted parent-to-child incidences gives
$$
 \Psi=d\,\mathbb E_D t_X-
       \mathbb E_D\sum_i X_i(t_{X-e_i}-t_X).
$$
Terms with zero multiplicity are omitted. Since $t_{x-e_i}-t_x=\lfloor f_x+\gamma_i\rfloor$ and $\gamma_i-\lfloor f_x+\gamma_i\rfloor=f_{x-e_i}-f_x$, this is, with $W=en-c$ and $\bar f=(m-1)/(2m)$,
$$
 \Psi=W/m-\bar f+\mathbb E_D\sum_i X_i(f_{X-e_i}-f_X)
      =W/m+(d-1)\bar f-\mathbb E_D[\lambda(X)f_X].
 \tag{1}
$$
For the second equality, the sum of accepted incidence weights from a parent $x$ is $d+|x|-\lambda(x)$. Thus $W<0$ implies both $\Psi<\mu$ and $\Psi/d<1/2$.

Let $L=\lfloor\min_i\gamma_i\rfloor$. We use a marked comparison when $L>0$. At rank $r\ge1$, let $p_r=\Pr_D(|X|=r)$ and $\Psi_{r-1}=\mathbb E_D[\lambda(X)t_X\,1_{|X|=r-1}]$. On the full rank-$r$ composition layer, delete a uniform occurrence, then insert a label chosen by drawing from one fixed copy per label and the $r-1$ surviving occurrences. The off-diagonal probability between distinct counts with common predecessor $y$ is $(1+y_i)(1+y_j)/[r(d+r-1)]$, so the kernel $P$ is symmetric. Its reflection $P_D$, which stays put when a move would leave the true rank, is also symmetric and stationary for the uniform true rank.

For adjacent full-layer words align the ordered occurrences with one mismatch. The same deletion erases it with probability $1/r$; otherwise a shared reinsertion can add one mismatch with probability at most $1/(d+r-1)$. Hence the expected next swap distance is at most $\rho=1-d/[r(d+r-1)]$. By paths, a test $f$ of swap-Lipschitz constant $C$ has $\operatorname{Lip}(P^j f)\le C\rho^j$. The centered potential $g=\sum_{j\ge0}(P^j f-\mathbb E_{\mathrm{comp},r}f)$ thus has Lipschitz constant at most $Cr(d+r-1)/d$. The expected test difference equals $\mathbb E_{D_r}[(P_D-P)g]$. In the rejection probability, the accepted-deletion weights at a true predecessor total at most $d+r-1$; the failed-insertion weight is $\lambda(y)$. Every such predecessor has $t_y\ge L$ since an actual generator was just deleted. Therefore the rejection probability is at most $\Psi_{r-1}/(p_r rL)$, giving
$$
 p_r|\mathbb E_{D_r}f-\mathbb E_{\mathrm{comp},r}f|
 \le C(1+(r-1)/d)\Psi_{r-1}/L .
 \tag{2}
$$
Rank zero contributes zero. Summing (2) uses disjoint predecessor ranks and costs at most $C A$, where $A=(1+K/d)\Psi/L$. The comparison uses the **actual rank probabilities** $p_r$; no approximation to the rank law is needed.

## 2. Signed block occupancy

Choose positive integers $k_i$ on a subset of directions, partitioned into classes $G$. In each class suppose the physical block costs $b_i=k_i\gamma_i$ differ by at most $\eta$, and set $t_0=\lfloor\min_i\gamma_i-\eta\rfloor>0$. Define
$$
 S_G=\mathbb E_D\,\#\{i\in G:k_i\le X_i<2k_i\}.
$$
Then
$$
 \boxed{\quad \frac12\sum_G(S_G^2-S_G)\le\frac{d\Psi}{t_0}.\quad}
 \tag{3}
$$
Indeed a feature $(x,i)$ gives the signed word $x-2k_i e_i$, whose only negative coordinate is $i$. The residue of a signed word is still its integer weight modulo $m$. For two distinct features $(x,i),(x',j)$ in the same class with the same signed residue, $i\ne j$ by uniqueness of the true representative. The crossed heads are
$$
 x-k_i e_i+k_j e_j,\qquad x'-k_j e_j+k_i e_i .
$$
They have the same residue but are distinct: at coordinate $i$ the first is $<k_i$ and the second is $\ge k_i$. Thus at least one is missing from $D$.

Choose one missing orientation, and follow its proposed move by deleting the $k_i$ occurrences of $i$ from the true $x$ and then adding copies of $j$ until the first failure. Its true parent is $y=x-k_i e_i+s e_j$ with $0\le s<k_j$. Since $w(x)\le H$,
$$
 (H-w(y))/m\ge b_i-b_j+(k_j-s)\gamma_j\ge \min_i\gamma_i-\eta .
$$
Hence $t_y\ge t_0$. Given $y,j,i,s$ the original word $x$ is recovered, and its partner must be the unique true representative of residue $w(x)-2k_i a_i+2k_j a_j\bmod m$. This makes the charge injective. For fixed blocked $(y,j)$ and removed axis $i\ne j$, at most $1+y_j$ insertion counts $s$ are possible. Summing the at most $d(1+y_j)$ charges over true blocked edges with $t_y\ge t_0$ gives at most $dm\Psi/t_0$ collisions. Within each class, Cauchy over the $m$ residue bins gives at least $m(S_G^2-S_G)/2$ collisions. This proves (3), even if both crossed heads are absent.

For singleton features ($k_i=1$), take all axes together and $t_0=L$ without a span penalty: the failed birth comes directly after one actual deletion, so its parent costs at least $L$. For any constant $k_i=k$, the general bound can also be used with $\eta=kB$.

## 3. Analytic linear-depth proof

Suppose $W<0$, and put $\theta=\mu/e$ and $h=1+\theta$. The average weight is greater than $Q(1-1/e)$ in units $m$, by $n/m<Q/e$ and the exact grid. Consequently
$$
 \min_i\gamma_i\ge(1-1/e)Q/\mu-B,\quad
 L\ge.949 Q/\mu,\quad K\le1.053\mu,\quad 1+K/d\le1.109h .
 \tag{4}
$$
For the last bounds use $e\ge20$ and $Q/\mu\ge10^5B$. Also $\gamma_{\max}<1.001L$ and $|\alpha/\gamma_i-1|<.001$ for $\alpha=d^{-1}\sum_i\gamma_i$.

**Small aspect.** The full rank-$r$ expected singleton count is $d(d-1)r/[(d+r-1)(d+r-2)]$ for $r\ge1$. The singleton count has swap-Lipschitz constant 2, so (2) and (4) give
$$
 S\ge\frac{d(d-1)\mu}{(d+K)^2}-2A>.77\mu/h^2-2A .
$$
For $\theta\le1$ this is $>.19\mu$, hence $S-1>.18\mu$ since $\mu\ge100$. Equation (3) for singletons and $\Psi<\mu$ would give $L\mu/d<2/(.19\cdot.18)$, contrary to $Q\ge100e$ and (4). For $1\le\theta\le4$, the same comparison gives $S>.123d$: use $\theta/(1+\theta)^2\ge4/25$ and $2A/d<1.109h/L$. Then $S-1>.070d$ because $d\ge19$. The singleton bound and $\Psi/d<.5$ contradict $L\ge94900 B$.

**Intermediate aspect.** For $4\le\theta\le32$ take one class and $k=\lfloor.75\theta\rfloor$, so $.5\theta\le k\le.75\theta$, and $t_0>.999L$ from (4). The true rank mass at ranks $r\ge.8\mu$ exceeds $.79$ by $\mathbb E r=\mu$ and $K\le1.053\mu$. At such a comparison rank, the exact marginal at integer $t\le r$ is
$$
 \Pr(X_i=t)=\frac{d-1}{d+r-t-1}
              \prod_{j=0}^{t-1}\frac{r-j}{d+r-1-j}.
 \tag{5}
$$
For $k\le t<2k$, its prefactor exceeds $.854/h$ and the product is at least $\exp[-t/(.70\theta)]$: each backward ratio is at least $1-1/(.9+.725\theta)$ and $\log(1-u)\ge-u/(1-u)$. Summing the decreasing exponential from $k$ to $2k-1$ dominates its integral from $k$ to $2k$. With $x=k/(.70\theta)$, $5/7\le x\le15/14$ and $e^{-x}(1-e^{-x})>.342\cdot.51$. Thus the full-comparison feature frequency is greater than $.79(.854)(.70)(.342)(.51)(4/5)$. The feature count has swap-Lipschitz constant 2; subtracting $2A/d$ gives $S>.064d$. Since $S-1>.011d$, (3) and $\Psi/d<.5$ contradict $t_0>.999L$.

**Large aspect.** For $\theta\ge32$, vary a common normalized target $M$ over $[.7\theta\alpha,.7\theta\alpha+L]$, and set $k_i=\lfloor M/\gamma_i\rfloor$. The remainder $M-k_i\gamma_i$ is periodic with period $\gamma_i\ge L$. In any interval of length $L$, the measure on which this remainder exceeds $.98L$ is at most $\gamma_i-.98L<.021L$. Thus some $M$ has more than $.979 d$ axes with remainders at most $.98L$. Retain those axes as **one** class. Their normalized block weights differ by at most $.98L$, so $t_0\ge\lfloor.02L\rfloor>.019L$. Their sizes satisfy $.668\theta<k_i<.732\theta$. This choice permits arbitrarily long blocks while pricing the first failed prefix by a fixed fraction of $L$.

Use on each retained axis a trapezoid test: zero outside $[k_i,2k_i]$ and at its endpoints, one on $[1.05k_i,1.95k_i]$, linear in between. It is bounded by the feature indicator and its sum is swap-Lipschitz with constant at most $40/\min_i k_i$. The true rank mass at $r\ge.85\mu$ exceeds $.738$. At those comparison ranks, the prefactor in (5) exceeds $.854/h$ and its product is at least $\exp[-t/(.773675\theta)]$ for $t\le2k_i$: use denominator at least $e(.9+.7768\theta)$ and the same logarithm bound. Divide the plateau into three disjoint intervals with upper endpoints $1.35k_i,1.65k_i,1.95k_i$. Each contains at least $.25k_i$ integers; their respective exponential lower bounds are $.278,.209,.157$. The average comparison test on the retained axes is thus greater than
$$
 d(.979)(.738)(.854)(.25)(.644)(.668)(32/33).
$$
The comparison error is less than $34.25d/L$ by (2). This gives $S>.0635d$, so $S-1>.0108d$. Equation (3) would force $t_0<1/(.0635\cdot.0108)$, contrary to $t_0>.019 L\ge .019(94900)$. This completes the analytic theorem.

## 4. Finite-certificate companion at $e\ge10$

If $\mu\ge1280$ and $\theta<64$, then $e>20$ and the analytic theorem applies at the stronger assumed depth. Assume $\theta\ge64$, $e\ge10$, $Q\ge10^6B\mu$, and again suppose $W<0$. The endpoint and comparison estimates now give $K\le1.112\mu$, $L\ge.899Q/\mu$, $1+K/d\le1.236h$, and $\gamma_{\max}<1.001L$. The same averaging of $M$ retains at least $.979d$ axes in one class with block sizes $.683\theta< k_i<.717\theta$ and $t_0>.019L$.

Write $s=r/\mu$. If $s>.293$, the plateau of the trapezoid contains all terms needed for the integral from $.77\theta$ to $1.33\theta$ of a decreasing exponential lower bound in (5). More precisely, its first integer is at most $.77\theta$, and one plus its last integer is at least $1.33\theta$. By $\log(1+u)\le u$ each product in (5) is at least $\exp[-t/(\theta(s-.144))]$ in that plateau: use $r-t\ge e\theta(s-.144)$ and $d-1\le e$. The prefactor is at least $.8/[\theta(s+.016)]$. Integrating gives the lower bound
$$
 G(s)=.8\,\frac{s-.144}{s+.016}
       \left(\exp\frac{-.77}{s-.144}-\exp\frac{-1.33}{s-.144}\right).
$$
The finite inequality
$$
 G(s)\ge .165(s-.293),\qquad .293\le s\le1.112
 \tag{6}
$$
is certified by the 819 rational intervals of length $.001$ in the verifier. On each interval $[a,b]$ the denominator is bounded at $b$, and its numerator, proportional to $\int_{.77}^{1.33}e^{-t/(s-.144)}\,dt$, is bounded below at $a$. Exponentials are enclosed by scaled integer Taylor sums and positive geometric tail bounds. For $s<.293$ the affine lower bound is negative and nonnegativity suffices. Averaging (6) uses the actual rank mean $s$ equal to 1. The retained class has comparison expectation at least $.979d\cdot.165(1-.293)$ and the error from (2) is at most $36.8d/L$. Thus $S>.114d$ and $S-1>.0028d$ for $d\ge9$. Inequality (3) would give $t_0<1/(.114\cdot.0028)$, whereas $t_0>.019L\ge.019(899000)$. This proves the companion statement.

## Exact replay

Run the bundled standalone verifier with Node.js.

```sh
sha256sum -c SHA256SUMS
node check_signed_blocks.js
```

The verifier checks the interval bounds, the finite arithmetic, and the paid collision identities on genuine sections. It is not a finite enumeration proof of the analytic theorem.


[Small-embedding appendix](small-embedding.md): a separate stronger-depth criterion for every $e\ge4$, with its own exact replay.
