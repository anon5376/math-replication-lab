# An explicit finite multiplicity reduction for four-generator Wilf

**Claim.** Any numerical semigroup of embedding dimension four that violates Wilf has
$$
 m\le \binom{3,500,000,002}{3}
 =7,145,833,339,458,333,334,500,000,000.
$$
In particular the four-generator negative-W range has bounded multiplicity, although this bound is far too large for straightforward enumeration.

## 1. A genuine arithmetic remainder of each true head

Write $H_0=(c+m-1)/m$, $\gamma_i=a_i/m$, and $D$ for the genuine additive-lex Apéry section. One has $\gamma_i\le H_0$ because every minimal nonmultiplicity generator occurs in its Apéry section: subtracting $m$ could not leave an element of the semigroup without violating minimality. If $b_i$ is the head exponent in the true $i$-fibre, let $A_i=H_0-w(\mathrm{head}_i)/m$ be its nonnegative physical slack. With $U=H_0-w(X)/m$ and $W=en-c$, exact fibre reflection gives
$$
 \gamma_i\mathbb E X_i=\mathbb E U-\mathbb E A_i,\qquad
 \sum_i\mathbb E A_i=e\mathbb E U-H_0=W/m+(e-2)(m-1)/(2m).
$$
At $e=4$ and $W<0$, therefore $\mathbb E U\ge H_0/4$ and $\sum_i\mathbb E A_i<1$. In particular along any chosen $i$,
$$
 \mathbb E[\gamma_i b_i]=2\gamma_i\mathbb E X_i>H_0/2-2
$$
because the actual conditional word is uniform on $x_i=0,\ldots,b_i$. All fibre lengths obey $\gamma_i b_i\le H_0$.

For a different direction $j$ write $\Gamma=\gamma_j$. At an actual word $x$, the arithmetic remainder
$$
 R_j(x)=\big(H_0-\sum_{\ell\ne j}\gamma_\ell x_\ell\big)\bmod\Gamma
 \quad\in[0,\Gamma)
$$
is at most $A_j(x)$: a true $j$-fibre head is installed an integral number of $\Gamma$-steps below the available physical budget, and has nonnegative slack. Along the true $i$-fibre, these remainders follow a descending progression with step $\eta=\gamma_i$.

To lower-bound the progression mean, add a uniform shift in $[0,\eta]$ to each pre-remainder point. The intervals tile a single interval of length $(b_i+1)\eta$ with uniform distribution. For the periodic remainder ramp $r(v)=v\bmod\Gamma$, $r(v+s)\le r(v)+s$ for $s\ge0$. Thus the discrete mean is at least the continuous interval mean minus $\eta/2$, without any cost for wrap count. If an interval's length $L'\le\Gamma$, its mean remainder is at least $L'/2$ (it maps to a subset of length $L'$ on the period, whose least integral is the interval starting at zero). If $L'\ge\Gamma$, the complete periods alone give mean at least $\Gamma/4$.

## 2. True comparability at any large normalized generator

Suppose $\Gamma\ge35$ and $\eta\le\Gamma/35$. Since $H_0\ge\Gamma$, the fraction of true mass in $i$-fibres of length at least $(17/64)H_0$ is greater than
$$
 \frac{(1/2-17/64)-2/H_0}{1-17/64}\ \ge\ \frac{397}{1645}.
$$
This follows only from the true mean fibre length and its upper bound $H_0$. On each of those fibres the continuous interval in Section 1 has length at least $(17/64)\Gamma$; its mean remainder is therefore at least $17\Gamma/128$ in either length regime. Subtracting $\eta/2$, the discrete mean is at least
$$
 \frac{17\Gamma}{128}-\frac{\Gamma}{70}
 \ge \frac{531}{128}.
$$
Consequently $\mathbb E A_j\ge \mathbb E R_j>397\cdot531/(1645\cdot128)>1$, contradicting the strict actual head budget. Thus when the maximum normalized generator is at least 35, every normalized generator is **strictly greater** than one thirty-fifth of that maximum. The argument is an actual fibre remainder estimate; a formal weighted comparison simplex alone need not satisfy the same statement.

## 3. Consequence for multiplicity

The [aspect-free deep-source signed packing theorem](aspect-free.md) already proves Wilf when $H\ge10^8 a_{\max}$. If $W<0$, then $H_0<10^8\max_i\gamma_i$. Let $G=\min_i\gamma_i>1$ and $K=\max_{x\in D}|x|$; every true word has degree at most $H_0/G$. If $\max_i\gamma_i\ge35$, Section 2 gives $K<35\cdot10^8$. If $\max_i\gamma_i<35$, the same bound follows from $G>1$. Thus $K\le3,499,999,999$, and a genuine section of $m$ distinct $d=3$-coordinate words satisfies
$$
 m=|D|\le \binom{K+3}{3}\le\binom{3,500,000,002}{3}.
$$
This does not settle any of the remaining cases by itself. It bounds multiplicity, not all possible conductors or nonmultiplicity generators absent a separate fixed-$m$ search argument.

## Exact replay

`node check_head_remainder.js`
