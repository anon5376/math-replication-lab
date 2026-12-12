# Conductor versus largest generator and a general fixed-embedding finite reduction

**Theorem.** Let $S$ have embedding dimension $e\ge5$, largest minimal generator $a_{\max}$, and $H=c+m-1$. Put $d=e-1$. Then
$$
 H\ge10^7 d^2 a_{\max}
$$
suffices for Wilf. The [separate four-generator theorem](../four-generator-finite-multiplicity/aspect-free.md) gives $H\ge10^8 a_{\max}$, again without generator aspect restrictions.

**Consequence.** Any Wilf counterexample of fixed embedding dimension $e\ge5$ has
$$
 m\le\binom{4\cdot10^7 e(e-1)^3(e-2)+e-2}{e-1}.
$$
For $e=4$ see the sharper bound in the [four-generator head-remainder note](../four-generator-finite-multiplicity/finite-multiplicity.md). These are explicit finite multiplicity reductions, not enumerations and not an unconditional general proof.

## 1. Deep signed singletons in the weighted simplex

Suppose $W<0$. Write $D$ for the genuine additive-lex Apéry section, $H_0=H/m$, $\gamma_i=a_i/m$, $\alpha=d^{-1}\sum_i\gamma_i$, and $\Psi$ for the true integer mark; $\Psi/d<.5$ by [exact reindexing](../signed-block-packing-linear-depth/README.md). Let $\delta=a_{\max}/H=\max_i\gamma_i/H_0$. The [physical fibre Gibbs comparison](../four-generator-finite-multiplicity/physical-fibre.md) gives
$$
 |\mathbb E_D f-\mathbb E_{\rm simplex}f|
 \le6d\sqrt2\,\operatorname{Lip}(f)(\alpha+.5)/H_0
 \le 9d\sqrt2\,\delta\,\operatorname{Lip}(f),
$$
where $f$ is a Euclidean Lipschitz function of normalized physical coordinates (including one slack coordinate), and the entire simplex is the normalized continuous comparison. The last bound uses $\max_i\gamma_i>1$.

On each axis take one positive integer removal $k_i=\lfloor .68H_0/(d\gamma_i)\rfloor$, with normalized physical removal fraction $\beta_i=k_i\gamma_i/H_0\in[.68/d-\delta,.68/d]$. These are positive under the displayed depth. Count a feature only when $k_i\le x_i<2k_i$ and $Y_0=(H-w(x))/H\ge\varepsilon=1/(1000d)$. To lower its count, use a trapezoid on $Y_i$ with base $[\beta_i,2\beta_i]$, plateau $[1.01\beta_i,1.99\beta_i]$, then multiply the sum by a slack ramp, zero up to $\varepsilon$ and one from $2\varepsilon$ upward.

On the continuous simplex the probability of an axis plateau is at least
$$
 (1-.687/d)^d-(1-1.35/d)^d,
$$
because the lower cutoff is below $.687/d$ and the upper above $1.35/d$. This exceeds $.27$ at $d=4,5$. At $d\ge6$, use $\log(1-x)\ge-x-x^2/[2(1-x)]$ with $.687/d$ to lower the first term by $e^{-.732}>.48$, and upper the second by $e^{-1.35}<.26$. Thus the plateau mass exceeds $.22$ uniformly for $d\ge5$. The slack ramp loses at most $d\Pr(Y_0<2\varepsilon)\le2d^2\varepsilon=.002d$.

Each trapezoid has coordinate Lipschitz constant at most $150d$. Including the slack ramp, the Euclidean constant is below $150d^{3/2}+1000d^2\le1100d^2$. The physical comparison error is then less than $.001401d$ when $\delta\le1/(10^7d^2)$. Thus the true feature expectation $S$ exceeds $.26d$ at $d=4$, and $.216d$ for $d\ge5$.

Two signed features $x-2k_ie_i$ of the same residue have different negative axes and distinct crossed heads at the same residue. One crossed head must be missing. Delete the chosen source block at its true source, then insert the partner block until first failure. The source is deep, and the two entire physical blocks differ by at most $\gamma_{\max}$. Thus the exact integer coheight of the blocked true parent satisfies
$$
 t_y\ge \left\lfloor\varepsilon H_0-\gamma_{\max}\right\rfloor\ge10^4d-1 .
$$
The actual singleton-block charge injects into the tuple (true blocked parent, missing label $j$, removed label $i$, insertion count $s\le y_j$). Hence $\tfrac12 S(S-1)\le d\Psi/(10^4d-1)<d^2/[2(10^4d-1)]$. At $d=4$ its left side exceeds $.26(.01)d^2/2$, and for $d\ge5$ it exceeds $.216(.016)d^2/2$. Both contradict the stated paid upper.

## 2. General true-fibre remainder comparability

Suppose $W<0$. For true $i$-fibre head slack $A_i$ and real coheight $U=(H-w(X))/m$, exact reflection gives $\mathbb E U\ge H_0/e$ and $\sum_i \mathbb E A_i<(e-2)/2$, so the true mean physical $i$-fibre length exceeds $2H_0/e-(e-2)$. Every such length is at most $H_0$.

Let $\Gamma=\max_i\gamma_i\ge4e(e-1)(e-2)$ and let $j$ realize it. Then $H_0\ge\Gamma\ge2e(e-2)$, since all minimal nonmultiplicity generators lie in the true Apéry section. For any different active direction $i$, the true mass in $i$-fibres with length at least $H_0/e$ is greater than $1/[2(e-1)]$ by the preceding mean and maximum. Along each such fibre the arithmetic remainder modulo $\Gamma$ of $H_0-\sum_{\ell\ne j}\gamma_\ell X_\ell$ is at most $A_j$, and is a decreasing arithmetic progression before reduction. Add a uniform shift in $[0,\gamma_i]$ to each progression point; this forms one interval of length at least $H_0/e$. Its continuous remainder mean is at least $\Gamma/(2e)$, by the short-interval minimum or full periods. Reduction can only subtract from the increasing unreduced ramp, so the discrete mean is at least the continuous one minus $\gamma_i/2$.

If $\gamma_i\le\Gamma/(2e)$, this shows $\mathbb E_D A_j>\Gamma/[8e(e-1)]\ge(e-2)/2$, contradicting the strict true head slack sum. Thus whenever $\Gamma$ reaches the displayed normalized threshold, all generators are strictly greater than $\Gamma/(2e)$.

## 3. Count remaining true words

In a counterexample, Section 1 gives $H<10^7d^2a_{\max}$. Each actual rank is at most $H_0/G$ with $G=\min_i\gamma_i>1$. If $\Gamma$ is above the threshold of Section 2, $H_0/G<10^7d^2(2e)$. If it is below that threshold, $H_0/G<10^7d^2(4e(e-1)(e-2))$. Therefore in either case the maximum actual degree is an integer less than $4\cdot10^7e(e-1)^3(e-2)$. Counting the full word cap in $d$ variables gives the claimed upper bound on $m=|D|$. This conclusion does not by itself bound generator heights for fixed $m$, and no search over those multiplicities is claimed.

## Exact replay

`node check_general_deep_signed_packing.js` checks the arithmetic and probability margins. The linked proofs provide the actual collision and fibre identities.


## From a multiplicity bound to an explicit finite search

The [bounded witness theorem](fixed-multiplicity-height.md) gives an explicit generator bound for at least one counterexample at any fixed $(m,e)$ where a counterexample exists. Together these results reduce each fixed embedding dimension `e >= 4` to a finite search. That search has not been performed, and the embedding dimension is not bounded uniformly.

The [direct quadratic height bound](quadratic-height.md) additionally bounds every counterexample, not just one witness. In particular any four-generator counterexample has largest generator below $12m^2$, and below $6m^2$ when $m\ge10$.
