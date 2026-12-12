# Small embedding dimensions by multiaxis signed packing

**Theorem.** Let $S$ have multiplicity $m$, embedding dimension $e$, conductor $c$, and genuine additive-lex Apéry section $D$. Write $Q=c/m$, $\mu=\mathbb E_D|X|$, and $B=\max(1,\operatorname{span}(a_i)/m)$ for the nonmultiplicity generator weights. Then
$$
 \mu\ge10^4,\qquad e\ge4,\qquad Q\ge\max(10^7B\mu,100e)
$$
suffice for Wilf. In particular this is a restricted linear-depth criterion at fixed $e=4$ and $e=5$, not an unconditional result in those embedding dimensions. The analytic linear signed-block theorem already covers $e\ge20$ at weaker constants. This appendix handles $4\le e\le19$.

## 1. One comparison cap without a support or rank-density premise

Use the original integer rounding identities and marked rank heat bath in [Signed block packing at linear depth](README.md). In particular, if $W<0$, then $\Psi<\mu$ and $\Psi/d<.5$ for the true mark $\Psi=\mathbb E_D[\lambda(X)t_X]$, with $d=e-1$. Put $K=\max_D|X|$, $\gamma_i=a_i/m$, $G=\min_i\gamma_i$, $L=\lfloor G\rfloor$, $\alpha=d^{-1}\sum_i\gamma_i$. The true endpoint relations give
$$
 G\ge(1-1/e)Q/\mu-B,\qquad L\ge.749Q/\mu,\qquad K\le1.336\mu,
 \qquad |\alpha/\gamma_i-1|<10^{-6},\quad \gamma_i<1.000001L.
$$
Indeed $\mathbb E_D w/m>Q(1-1/e)$ and the generator span is at most $B$ in units $m$; also $KG\le H/m<Q+1$.

Let $p_r$ be the actual rank probabilities and $C_r=\binom{d+r-1}{r}$. Weighted outgoing incidence at rank $r$ gives the exact normalized deficit
$$
 \epsilon_r=p_r-\frac{r+1}{d+r}p_{r+1}
 =\frac{\mathbb E_D[\lambda(X)1_{|X|=r}]}{d+r}\ge0 .
$$
Back substitution gives $p_r=\sum_{s\ge r}\epsilon_s C_r/C_s$. Thus the full-layer comparison law with actual rank weights is exactly a mixture of uniform caps of radii $s\le K$, with probabilities $c_s=(d+s)\epsilon_s/d$. In particular
$$
 \mu=\frac{d}{e}\sum_s c_s s,\qquad
 0\le\Delta_\mu=\frac d e K-\mu\le\frac{BK+1}{G}.
 \tag{1}
$$
The upper bound follows by combining $(G+B)\mu>Qd/e\ge(GK-1)d/e$ from the exact negative-W endpoint average. No actual cap fullness, small whole-word TV, or literal terminal slice is claimed.

Let $f$ be a real observable with coordinate Lipschitz constant at most $\ell$ in each label. Compare the actual rank mixture first to its full-layer comparison and then to the entire uniform cap of radius $K$. The actual heat bath costs at most $2\ell(1+K/d)\Psi/L$, because one swap changes two coordinates. For the second comparison, couple the uniform caps of radii $s$ and $K$ by the same Pólya birth path on $d+1$ labels, treating the extra coordinate as slack and keeping the first $d$ coordinates. Each of the $K-s$ additional occurrences falls in the active coordinates with probability $d/e$, so the cost summed with $c_s$ is at most $\ell\Delta_\mu$. Thus
$$
 \big|\mathbb E_D f-\mathbb E_{\operatorname{cap} K} f\big|
 \le 2\ell(1+K/d)\Psi/L+\ell\Delta_\mu.
 \tag{2}
$$
This estimate uses an exact rank-source identity and the actual marked Wasserstein comparison, not a relative support conclusion from the rank law.

## 2. Signed packing for removal vectors

Let $\mathcal V$ be a finite list of nonzero integer removal vectors, at most one for each support, whose weights $b(v)=w(v)/m$ lie in a common interval of width $\eta$. A feature $(x,v)$ is admitted if $x\in D$ and $v_i\le x_i<2v_i$ on each supported axis. Its signed word $x-2v$ uniquely specifies its removal type by its negative support, then specifies the true word. Let $S$ denote the mean number of features per true word. If $t_0=\lfloor G-\eta\rfloor>0$, then
$$
 \boxed{\quad \tfrac12 S(S-1)\le|\mathcal V|^2\Psi/t_0.\quad}
 \tag{3}
$$
Indeed two different signed features $(x,v),(x',v')$ of the same residue have different crossed heads $x-v+v'$ and $x'-v'+v$ in that same crossed residue. Choose one missing orientation. Remove the whole $v$ from the true word, then add $v'$ in a fixed ascending coordinate order until first failure. At its genuine parent $y$, the remaining uninserted part contains at least one generator. Thus $(H-w(y))/m\ge G-\eta$, since the two complete block weights differ by at most $\eta$. Given $y$, missing direction $j$, both removal types, and the number $s$ already inserted along $j$, the source word is recovered, and its partner is unique by genuine residue coverage. Earlier inserted coordinates are already fixed by the insertion order. Also $s\le y_j$ because the initial remaining factorization $x-v$ is nonnegative. Thus each fixed parent and missing direction is charged at most $|\mathcal V|^2(1+y_j)$ times. Jensen on the $m$ residue bins gives the stated lower collision count. For singleton-axis actions it is more efficient to use $d\Psi/t_0$ in place of $|\mathcal V|^2\Psi/t_0$ by the signed-block theorem.

One exact device keeps all the chosen costs in a single bin. Vary a common target $M$ over $[M_*,M_*+L]$. For each action, fix all but its last supported coordinate, and take the last coordinate by flooring the remaining available physical weight divided by its generator. If the coordinates stay positive, its remainder $M-b(v)$ is periodic with period $\gamma_j\ge L$ and is nonnegative. The bad set where the remainder exceeds $.995L$ has measure less than $.006L$ in that interval, since $\gamma_j<1.000001L$. A list of at most 19 actions admits a common $M$ at which all remainders are at most $.995L$, giving $t_0\ge\lfloor.005L\rfloor>.004L$.

For counting comparison features, the full cap $|x|\le K$ satisfies, for any threshold vector $u\ge0$ of sum $t$,
$$
 \Pr_{\operatorname{cap} K}(X_i\ge u_i\ \forall i)
 =\frac{\binom{d+K-t}{d}}{\binom{d+K}{d}}
 =\prod_{j=1}^{d}\left(1-\frac{t}{K+j}\right)
 \quad(0\le t\le K).
 \tag{4}
$$
This is literal word translation by $u$ in the full comparison cap.

## 3. Five through nineteen generators

Here $4\le d\le18$ and $K/d\ge\mu/d>500$. For each direction choose the singleton-axis removal $k_i e_i$ by flooring the common target $M$ divided by $\gamma_i$, with $M_*=.68(K/d)\alpha$. By the above device their block costs lie in one bin, and $.677 K/d<k_i<.683 K/d$.

Use trapezoids supported on $[k_i,2k_i]$, with endpoint values zero and plateau $[1.01k_i,1.99k_i]$. Their sum is at most the number of features. The first integer of that plateau is below $.692 K/d$; one plus its last integer is above $1.347 K/d$. Since $d/K<.002$, (4) bounds the full-cap plateau probability below by
$$
 (1-.692/d)^d-(1-1.344/d)^d.
$$
This is greater than $.273$ when $d=4$ and $.245$ when $5\le d\le18$, by the finite rational power checks below. The coordinate Lipschitz constant is at most $148d/K$. Equation (2), (1), and $G,L\ge.749Q/\mu$ give error per axis less than $.000041$: an upper bound is $148[(B+1/K)/G+(1+d/K)/L]$. Thus $S/d>.272$ at $d=4$, and $S/d>.244$ otherwise. In each case $S(S-1)/d^2$ exceeds $.005$. The singleton-axis block charge would give $t_0<200$ under $\Psi/d<.5$, contrary to $t_0>.004L$.

## 4. Four generators

Here $d=3$ and $K\ge4\mu/3\ge13333$. Use all three singleton supports and all three pair supports as the six removal types in (3). Set $M_*=.27K\alpha$. For a singleton, floor $M/\gamma_i$. For a pair $\{i,j\}$ with $i<j$, fix its first coordinate $\lfloor M_*/(2\gamma_i)\rfloor$; take the second coordinate by flooring the remaining weight divided by $\gamma_j$. The preceding remainder argument puts all six actions in one bin. Each singleton removal is between $.2698K$ and $.2702K$; each positive pair coordinate is between $.1348K$ and $.1352K$. These follow directly from the floor errors, the unit length $L$ in the target interval, and the ratios in Section 1.

For each positive action coordinate $v_i$, use a trapezoid on $[v_i,2v_i]$ with endpoint values zero and plateau $[1.005v_i,1.995v_i]$. Take its product over an action's support and sum over the six actions. For a singleton, the first integer of the plateau is below $.2717K$, and one plus the last is above $.5382K$. Formula (4) gives cap probability at least $.7283^3-.4620^3$. For a pair, inclusion–exclusion on the two plateau constraints gives cap probability at least
$$
 .7280^3-2(.5958)^3+.4604^3 .
$$
To see the constants, each lower threshold is at most $.1360K$ and at least $.135474K$. Each exclusion threshold is at least $.2689K$ and at most $.2698K$. In the negative terms their combined threshold divided by $K+3$ is at least $.4042$; the positive sums divided by $K$ are at most $.2720$ and $.5396$, respectively. This uses the exact joint tail (4), not independence among coordinates. The total full-cap test is therefore greater than $1.0443$.

Each coordinate appears in three action terms. The coordinate Lipschitz constant of the sum is at most $600/(.1348K)<4452/K$. Its actual error in (2) is below $.0012$: the two contributions are bounded by $4452(B+1/K)/G$ and $4452(1+d/K)/L$. Thus $S>1.04$. Equation (3) with six actions and $\Psi<1.5$ would imply
$$
 \tfrac12(1.04)(.04)<36(1.5)/t_0,
$$
whereas $t_0>.004L\ge29960$. This contradiction proves the four-generator case and completes the theorem.

## Exact replay

`node check_small_embedding_blocks.js` verifies the cap constants and genuine first-blocked-prefix collision identities.

