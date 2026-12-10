# Physical fibre Gibbs transport and a broader four-generator criterion

**Theorem.** Suppose $e=4$, and for the three nonmultiplicity generators set $G=\min_i(a_i/m)$, $H=c+m-1$. Then Wilf holds if
$$
 G\ge10^5,\qquad \max_i a_i\le1.10\min_i a_i,\qquad H\ge10^8\max_i a_i .
$$
This is conditional and does not prove all four-generator cases. Its spread allowance is a relative 10 percent, instead of requiring that $Q$ dominate the absolute physical span by the much larger factor in the earlier linear criterion.

## 1. Exact fibre-head slack under negative Wilf

In any genuine canonical section $D$ (additive tie, hence hereditary), keep all but coordinate $i$ fixed. A nonempty fibre is $x_i=0,\ldots,b_i(x_{-i})$; let $T_i(x)$ be its head with $x_i=b_i(x_{-i})$. Write $\gamma_i=a_i/m$, $H_0=H/m$, $A_i(x)=H_0-w(T_i(x))/m\ge0$, and use the exact integer/fractional coheight $H_0-w(x)/m=t_x+f_x$. By uniformity on each true fibre, the mean headroom in its $i$-coordinate equals the mean exponent, giving exactly
$$
 \mathbb E[A_i(X)] = \mathbb E[t_X+f_X]-\gamma_i\mathbb E X_i .
$$
Summing over $i$ and using $\bar f=(m-1)/(2m)$, $n=m\mathbb E t_X$, $\mathbb Ew/m=Q+\bar f-\mathbb E t_X$, one obtains
$$
 \boxed{\quad \sum_i \mathbb E_D A_i(X)=W/m+(d-1)\bar f.\quad}
 \tag{1}
$$
Thus $W<0$ implies mean head slack averaged over labels is less than $1/2$. This is a real physical slack of a real fibre endpoint; no independent fibre law is substituted.

## 2. A weighted-simplex comparison without rank concentration

Represent a true word by its active physical coordinates $u_i=\gamma_i x_i$ and slack $u_0=H_0-\sum_i u_i$. On the continuous simplex with total $H_0$, choose a uniform active label $i$ and redistribute the pair $(u_i,u_0)$ by a uniform proportion $U\in[0,1]$. Its stationary law is uniform simplex volume, since each pair conditional on the other coordinates is uniform on the corresponding line segment. On actual $D$ use the exact Gibbs update that resamples $x_i$ uniformly in its current true fibre, stationary for uniform $D$.

Couple two continuous states using the same $i,U$. If their difference vector is $\delta$ with sum zero and squared Euclidean norm $\|\delta\|^2$, for a chosen $i$ the new squared discrepancy in the pair has expectation $2(\delta_i+\delta_0)^2/3$. Summing over $i$ gives
$$
 \mathbb E\|\delta'\|^2-\|\delta\|^2
 =-\frac1{3d}\sum_{i=1}^d\delta_i^2-\frac{d+4}{3d}\delta_0^2
 \le-\frac1{3d}\|\delta\|^2 .
$$
Therefore the Euclidean Lipschitz contraction in one step is at most $\sqrt{1-1/(3d)}\le1-1/(6d)$. The centered Poisson potential for a test of normalized physical coordinates (divide by $H_0$) has Lipschitz constant at most $6d$ times its original Lipschitz constant in those coordinates.

From the **same** initial actual word, couple one true fibre update with one continuous pair split, setting $x_i'=\lfloor (b_i+1)U\rfloor$ on the actual side. On the continuous side the active physical coordinate becomes $U(b_i\gamma_i+A_i)$. Their absolute difference is at most $\gamma_i+A_i$, with an opposite difference on the slack coordinate and no difference elsewhere. By stationarity of the actual fibre update and the Poisson identity against the continuous update, for every Euclidean Lipschitz test $\phi$ on the normalized physical simplex,
$$
 \left|\mathbb E_D\phi-\mathbb E_{\rm simplex}\phi\right|
 \le 6d\sqrt2\,\operatorname{Lip}(\phi)\,
      \frac{\alpha+1/2}{H_0}\qquad(W<0),
 \tag{2}
$$
where $\alpha=d^{-1}\sum_i\gamma_i$. This comparison needs no small physical-span or nearly uniform ranked-support assumption. Its usefulness requires the generators to be small relative to $H$ and sufficiently many actual fibre endpoints close by (the latter is automatic in the negative-W hypothesis through (1)).

## 3. Four-generator exit by six equal-physical removal types

Apply the signed packing of fixed removal types (one type per negative support) from the [small-embedding appendix](../signed-block-packing-linear-depth/small-embedding.md). Use the three singleton and three pair supports, with common target $M_*=.27H_0$. Vary $M$ over $[M_*,M_*+L]$, $L=\lfloor G\rfloor$. For a singleton floor $M/\gamma_i$. For a pair fix its first coordinate by flooring $M_*/(2\gamma_i)$, then floor the remaining available weight on the second. Each total remainder is periodic in $M$ with period the last generator, and the period is at most $1.101L$ from the 10 percent hypothesis and $G\ge10^5$. Its bad measure above $.94L$ over an interval of length $L$ is therefore less than $.161L$. With six actions there is an $M$ avoiding all bad sets, since $6(.161)<1$. The exact paid first-failure prefix has coheight at least $t_0=\lfloor.06L\rfloor>.059L$.

Define a trapezoid in each normalized active physical coordinate, supported between the removal's physical fraction $b_i/H_0$ and twice that fraction, with plateau $[1.005 b_i/H_0,1.995 b_i/H_0]$. Multiply within a removal's support and sum the six products. The size condition $\max a_i/H\le10^{-8}$ puts singleton fractions in $[.2698,.2702]$ and each pair fraction in $[.1348,.1352]$ (far inside these intervals). Uniform continuous simplex translation gives joint tail $(1-\sum t_i)^3$ for lower thresholds $t_i$; therefore singleton plateau probability is at least $.7283^3-.4620^3$, and pair plateau probability at least $.7280^3-2(.5958)^3+.4604^3$ by inclusion–exclusion. Even with these conservative decimal bounds the sum exceeds $1.0443$.

Each coordinate appears in three terms, so the coordinate Lipschitz constant of the test in normalized physical units is less than $4452$, and Euclidean Lipschitz constant less than $7712$. Equation (2) costs less than $18\sqrt2(7712)(1.000005)10^{-8}<.002$. Hence the true feature count satisfies $S>1.04$. By literal charged first-prefix packing,
$$
 \tfrac12 S(S-1)\le 6^2\Psi/t_0<54/t_0,
$$
with $\Psi/d<.5$ from the original exact integer reindexing. This is impossible since $t_0>.059L\ge5900$. No probabilistic assumption on missing cross heads is used.

The same physical comparison (2) is available outside four generators. What remains open is how to obtain a sufficiently large jointly aligned signed feature family when actual generator weight ratios are far apart, or when the absolute minimum block coheight is small.

## Exact replay

`node check_physical_fibre_gibbs.js`
