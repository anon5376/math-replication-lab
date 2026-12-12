# 1. Canonical Apéry words and rank reduction

Assume $47/10\le Q=c/m\le27/5$, $e\ge10^{150}$, and $en<c$.
Put $d=e-1$, $\eta=10^{-24}$, $\ell=10^{-10}$, $\delta=10^{-9}$,
and $\epsilon=10^{-7}$. All threshold exponents below use $e$, not $d$.

The Apéry set with respect to $m$ has one minimum element in each residue
class modulo $m$. Its largest element is $H=c+m-1$: this value is in $S$
and subtracting $m$ gives the last gap; every larger element can be
decreased by $m$ while staying in $S$. Factor each Apéry element using the
$d$ minimal generators other than $m$, choosing the lexicographically
least exponent vector among representations of that weight. A divisor
of an Apéry word is itself Apéry (otherwise the original weight could
be decreased by $m$), and replacing any divisor with an earlier
representation of its own weight would make the full word earlier. Thus
the canonical word family is a downset with $m$ distinct weights and
residues. All its degrees are at most six: each nonmultiplicity generator
costs strictly more than $m$ and $H<7m$. At and below $Q=5$, degree six is
impossible since $H\le6m-1$, but the upper counts below never require
a rank to be present.

A **top** has weight in $[c,H]$. A top of weight $w=c+um$ appears at a
point of the $m$-point grid $u=0,1/m,\ldots,(m-1)/m$. Deleting an axis
of cost $a_i$ leaves a genuine canonical parent of weight $w-a_i<c$.
The parent is **tall** when its next translate by $m$ is still below
$c$, equivalently $a_i/m-1>u$. All parent translates from different
canonical parents are disjoint. A word with a repeated axis becomes a
low word after deleting one occurrence of a repeated axis: for a top
this is the preceding parent observation, and for a low word it is
immediate. This can be inverted using only one of the at most six
axes in the retained parent's support. Hence the total of low and
nonsquarefree rows is at most $7n<38m/e$.

## First shadow and the finite seed
For a rank-$r$ squarefree top family $F$ of size $N$, put
$\rho=r!m/e^r$, $k=r\rho^{-1/r}$, $P=\partial F$, and $P_0=e|P|/m$.
There are $r!N$ ordered selected words; the support of each projection
deleting one coordinate has at most $(r-1)!|P|$ elements. For a uniformly
selected ordered word $X$, summing the chain rule for each coordinate
deletion shows $\sum_i H(X_{-i})\ge(r-1)H(X)$: each coordinate appears
$r-1$ times, each with no more conditioning than in the full ordered
chain. Thus
$$
 P_0\ge k(N/m)^{(r-1)/r},\qquad
 \frac{N}{m}\le b_r(m/e^r)^{1/(r-1)},
 \quad b_r^{r-1}=(Q/r)^r r!.
$$
We used $P_0\le en/m<Q$ for the second inequality. Also
$n\ge |P|\ge rN/d$ by incidence counting. When $N\ge(1-\eta)m$,
the first shadow gives $P_0\ge(1-\eta)k$, $k<6$,
$h=e|\{\text{tall parents}\}|/m\le Q-k+6\eta$, and
$\rho\le1/(1-\eta)$ by the ambient $e^r/r!$ word bound.
The arithmetic proof of the strict powers uses the declared
conductor endpoint $27/5$.

The seed is needed after concentration at $r=3,4,5$. Require respectively
$m>e^3/40$, $m>(2/243)e^4$, and $m>e^5/1000$ (proved in the actual
branches below). Put $L_0=\lceil n/e^{1/r}\rceil$ and let $T$ be the
$L_0$-th least Apéry weight. The shadow incidence gives $L_0>e^{r-2}$,
while $L_0<m/e<|P|$, using $n<Qm/e$ and the scale bounds. There are at
most $e^{r-2}$ words of degree at most $r-2$. All other words weigh
strictly more than $(r-1)m$, so $(r-1)m<T<c$. In particular the strict
bound for $r=4$ holds at the exact conductor multiple $Q=5$.

In each rank r (we need 3, 4, 5), let L_0=ceil(n/e^(1/r)). Write B for the first L_0 Apéry residues and A for the axis residues of cost strictly below c−T, with T the L_0-th Apéry weight. Then |B+A|≤n, using representatives of cost below c. The needed finite Petridis inequality has this short proof in the cyclic group: take a nonempty X⊂B minimizing α=|X+A|/|X|. For finite C={c_1,…,c_s}, let X_i be the labels x with x+c_i not in the previous translates of X. The new points contributed by X+A+c_i are at most |X+A|−|(X\X_i)+A|≤α|X_i|, because every x∈X\X_i is already represented in an earlier X-translate, and its A-translates were also added earlier. Sum to get |X+A+C|≤α|X+C|. Iterate C=(r−1)A; translate by one element of X to obtain |rA|≤α^r|X|≤n^r/L_0^(r−1). Empty A is immediate. The number of tops with a parent earlier than T is ≤d(L_0−1); both exceptions therefore total at most 2n e^(1−1/r), by plugging L_0 and d≤e. The initial top grid and largest-axis deletion prove T/m≤(r−1)(Q+ell)/r; the lower degree thresholds give T≥(r−1)m. Set t=min(T/m,(r−1)Q/r). The ordinary witness requires only parents of good tops at least t, some axis at least Q−t−ell, and each axis at most Q−t+u, all in normalized units.


**Conditional prefix phases.** For any r, independent ordered axes hit a genuine parent in the first r−1 coordinates with probability alpha and a genuine selected top with probability tau≤alpha. If s=E[Z^j], the failure of the parent event leaves the last phase independent, giving a rejected sum of absolute value at most (1−alpha)|s|; rejection inside the parent event adds at most alpha−tau. The accepted moment near U_j contributes ≤tau gamma. Thus |s^r−tau U_j|≤(1−alpha)|s|+alpha−tau+tau gamma; there is no independence of phases conditional on acceptance. This is all that is used here from the prior projected-phase lemma.

**Centered finite window.** On any true generator window of width z, let p be the fraction of axes in it, U=e^r/(r!m), and d_win the unconditional all-axis mean of x(1−x) in that window, x relative to its endpoints, omitting off-window axes. The selected probability in weight units m with all r axes inside is a submeasure of total mass sigma_B≥1−eta−U(1−p^r), dominated by Up^r times the sum law of the conditional iid window axes: each selected top contributes r! ordered labels and d^r≤e^r. Smoothing each weight in a centered cell of width 1/m yields density at most one. For any center its minimum centered second moment at mass sigma_B is sigma_B^3/12, attained by filling the centered length sigma_B interval (the inside-out exchange bound). Smoothing increases its second moment by sigma_B/(12m²). At the ambient mean the unsmoothed second moment is at most rUp^r z² Var(X); and Var(X)≤1/4−d_win/p. Together these are exactly the finite centered-window bound and robustness used in Quintic lines 327–332. They follow without the periodic moment lemma or a limit at moving atom endpoints.



## Finite strengthened lower-shadow inequality from entropy and grid phases

**Theorem.** For any $r\ge2$, let $F$ consist of $N>0$ distinct $r$-element subsets of the nonmultiplicity axes whose weight sums are all distinct in the same $m$-point interval $[c,c+m-1]$. Set $\epsilon=1-N/m$. There are no large-dimension or conductor-ratio assumptions. If $m\ge2$, then
$$
(r-1)!\,|\partial F|
\ \ge\ (r!N)^{(r-1)/r}
\exp\!\left(\frac{2}{r(r-1)}(\delta_r-\epsilon)_+^2\right),
$$
with $\delta_r=1/64$ valid at every $r\ge2$. One can take $\delta_4=1/18$ at rank four when $m>2$ (automatic for a numerical semigroup containing four distinct nonmultiplicity axes). For $\epsilon<\delta_r$ the inequality with this right side is strict. This is an actual finite strengthening of the first-shadow/Loomis–Whitney bound whenever selected ranks cover almost the whole consecutive grid. It does not apply to multi-rank families without the stated $N/m$ loss.

**Dependence-to-shadow estimate.** Choose one ordered tuple $X$ uniformly among all $A=r!N$ orders of the tops. Its coordinate marginals have the same law $\mu$ on the indices by exchangeability; generally this is *not* the uniform primitive-axis law. Every coordinate-deletion tuple has at most $B=(r-1)!|\partial F|$ values, and $H(X)=\log A$. Write
$$
\Gamma=\sum_iH(X_{-i})-(r-1)H(X)=H(X)-\sum_iH(X_i\mid X_{-i}).
$$
For each $i$, $\Gamma\ge I(X_i;X_{-i})$: condition on $X_i$ and use the chain rule to obtain $H(X_{-i}\mid X_i)\ge\sum_{j\ne i}H(X_j\mid X_{-j})$. The total correlation is therefore
$$
D_{\rm KL}(\mathcal L(X)\Vert\mu^{\otimes r})
=\sum_{i=2}^{r} I(X_i;X_{<i})
\le(r-1)\Gamma
\le(r-1)\log\big(B^r/A^{r-1}\big).
$$
Pinsker in nats bounds the TV distance by $\sqrt{(r-1)\log(B^r/A^{r-1})/2}$. This is a dependency estimate on actual selected **indices**, not an assertion of iid conditioned on success.

**Finite circle obstruction.** Map each index of weight $a$ to the phase $\exp(i\pi(a-(c+(m-1)/2)/r)/m)$ and multiply the coordinates. The ordered selected tuple maps to the uniform law on its $N$ selected grid points, at TV distance exactly $\epsilon$ from $G_m$, the uniform full centered semicircle grid. The iid marginals map to an $r$-fold iid product of phases. Write $D_{\rm TV}(\nu^{*r},G_m)=d$. The circle moments of $G_m$ satisfy $u_1=1/[m\sin(\pi/(2m))]\ge2/\pi$ and $u_2=0$ exactly. Rotate a single iid phase to make its mean real: it always has $|s_1|^2\le(1+|s_2|)/2$. Since bounded complex moments differ by at most $2d$,
$$
 (2/\pi-2d)_+^{2/r}\le(1+(2d)^{1/r})/2 .
$$
This is impossible for $d\le1/64$. Explicitly take $x=1/32$, $t=x^{1/r}\in[1/\sqrt{32},1)$. Since $2/\pi-x>7/11-1/32>3/5$ and $9/25>2^{-3/2}=x^{3/10}$, the required left side at $d=1/64$ strictly exceeds $t^{3/10}$. The concave $t^{3/10}-(1+t)/2$ is zero at one and positive at $t=1/\sqrt{32}$: there $t^{3/10}=2^{-3/4}>.59$, whereas $(1+t)/2<.59$. Therefore it is positive up to one. The numerical rational comparisons follow from $8(.59)^4<1$ and $32(.18)^2>1$. If $d$ decreases the impossibility persists.

**Better rank-four phase constant.** For $m>2$, $u_4=0$, $u_3=-1/[m\sin(3\pi/(2m))]$, so $|u_3|\ge2/(3\pi)$. If $d\le1/18$ all fourth-power moment disks have error $b=1/9$ around the true $u_j$. Both even single-axis moduli are at most $b^{1/4}<.5774$. In the first and third disk branches use the same two trigonometric witnesses as above, now with third angles $\pi/4,3\pi/4$ and shifts $\pm\pi/16$. For positive center radicand $a>b$, the projection upper expression $v(a)=(1-\cos(\pi/16))a^{1/4}-(a-b)^{1/4}$ decreases with $a$. Thus use lower full-grid radicands $a_1=2/\pi,a_3=2/(3\pi)$ *both* in the small positive center correction and in the negative inner-radius term. At those continuous radicands, $c_1<.894,c_3<.679,l_1>.8514,l_3>.5638$; also $\cos(\pi/16)>.9807$. The upper witness expectations are respectively below $-7.0159308$ and $-6.3630112$, impossible against the floors $-7,-6$. The powers use $333/106<\pi<355/113$; the lower cosine uses $1-x^2/2$. This proves $d>1/18$ in rank four.

TV decreases under a map. Its triangle inequality now gives $\delta_r<\epsilon+\sqrt{(r-1)\log(B^r/A^{r-1})/2}$, proving the theorem (use ordinary Loomis–Whitney if the positive part vanishes). In particular any rank-four limit with $N/m\to1$ pays at least $\exp(1/1944)$ times the old four-parent charge $4\rho^{-1/4}$.

## Rank six and rank five
For $m>e^4$ split at $m=e^{31/6}$, balancing $a-5=(6-a)/5=1/6$ at $a=31/6$.
- If $m>e^{31/6}$, ranks at most five have at most $e^5$ ambient words and hence share $<e^{-1/6}$. The total low/nonsquarefree share is $<38/e$. Since $e^{-1/6}\le10^{-25}$, the rank-six top family has share $>1-\eta$. Its actual first parents require $n\ge 6(1-\eta)m/(e-1)>Qm/e$, impossible.
- If $e^4<m\le e^{31/6}$, the rank-six top share is instead at most $4(m/e^6)^{1/5}\le4e^{-1/6}$. The at-most-four count is $<e^4/4$. The remaining quintic squarefree top share is $>7/10$, and exactly the first-shadow inequality forces $m>e^5/1000$. Thus at most $1038/e+4e^{-1/6}<\eta$ of all rows are outside the quintic squarefree top family. Its seed, true-prefix phases, entropy shadow and all-parent variance obstruction are the finite quintic proof developed below. The checker `numeric/02-rank-five-finite.py` uses $m_0=(10^{150})^5/1000$; every phase/scalar comparison and $10^{-9},10^{-7}$ allowance remains valid. Therefore $m\le e^4$ at this new cutoff as well.


For the proof of the quintic contradiction after this reduction, use the
notation $q=Q$, $D=Q-5$, $s=Q-k$, $U=1/\rho$,
$\theta=Q-t-1$, $z=\max(D/4,\theta)$, $w=z/D$.
The finite first-shadow strengthening above first gives $P_0>5$ and
$P_0>k$, so $D>0$. We compare to ideal counts and equations, and then
bound every difference of those equations from actual finite counts.

The first tall deletion is forced below $z$ up to the seed margin.
If there are at most $l$ tall deletions, the individual upper bound
forces $Q+u\le5+5u+l\theta$. Thus the successive extra
prefixes of lengths $Dh_l$, for $h_l=(1-lw)_+/4$, require
at least $l+1$ tall deletions. Those intervals all lie below $z$.
Let $F_0(x)=x^2/2-x^3/3$ and put
$$
 i=w+\sum_{l=1}^4h_l,\qquad
 j=w/6+w\sum_{l=1}^4 F_0(h_l/w).
$$
Their uniform offset integral and weighted integral are $I=Di$ and
$J=Dj$ respectively, with weight $(u/z)(1-u/z)$ in $[0,z]$.
The minimum of $i$ is $7/12$, at $w=1/3$, and $0\le J\le I/4$.

For the ideal calculations of the next three paragraphs, interpret
$P_0+h\le q$, $h\le s$, $\alpha\le\min(1,(31/30)\rho)$ and
exact semicircle moments for accepted words as the ideal equalities
and upper bounds whose finite perturbations are proved immediately
after the polynomial calculation. The label $g$ in those calculations
denotes the ideal normalized tall count. No limit theorem is being
invoked for a finite semigroup. In particular, the final use of the
polynomial is by a strict finite error bound.
**Conditioned phase: $\rho<.881$.** Write $s_j=\mathbb E Z^j$ for single-axis and $u_j$ for uniform semicircle moments. The first four independent axes form a genuine distinct parent with limiting probability $\alpha=\rho P_0/5\le\min(1,c_*\rho)$, where $c_*=31/30$. The fifth axis is still independent on failure of this parent event. Separating the two discarded events gives
$$
|s_j^5-\rho u_j|\le(1-\alpha)|s_j|+\alpha-\rho .
$$
Suppose $\rho\ge R=.881$. Unconditioned bounds give $|s_j|\le V_j$ for odd $j=1,3$, where $V_1=.926,V_3=.790$ and $|u_j|=2/(j\pi)$. Let $L=R(c_*-1), B=1-Rc_*$. The odd error radii are at most $L+BV_j$: on $[R,1/c_*]$ the expression $V_j+\rho(c_*-1-c_*V_j)$ decreases, and above $1/c_*$ the error is at most $1-\rho$, agreeing at the interface. For either even moment $j=2,4$, an $x=|s_j|\ge b_0=.6094$ likewise would satisfy $x^5\le L+Bx$, since $x>1-1/c_*$. This fails at $b_0$ and the difference increases afterward.

Each branch of $|y^5-a|\le b<a$ sits in its branch-center disk of radius $a^{1/5}-(a-b)^{1/5}$ (binomial series); rotate for negative $a$. Our odd center moduli have $c_1<.914,c_3<.734$. Their inner radii $(2\rho/(j\pi)-L-BV_j)^{1/5}$ exceed $.8518,.6132$ respectively. Rotate/conjugate so the first branch center is positive and the third has angle $\phi=\pi/5,3\pi/5$ or $\pi$. Use the pointwise public witnesses $P(x)=-12\cos x+8\cos(2x)-4\cos(3x)+\cos(4x)\ge-7$ and $T(x)=-7\cos x+2\cos(3x)-\cos(4x)\ge-6$. For the first branch shift $P$ by $\phi/4$; for the other branches shift $T$ by $(\phi-\pi)/4$. Since $\cos(\pi/20)>.9876$ and $\cos(\pi/10)>.9506$, upper bounds for the corresponding expectations are
$$
.0124(12\cdot .914+4\cdot .734)-12\cdot .8518-4\cdot .6132+9\cdot .6094=-7.0173904,
$$
$$
.0494(7\cdot .914+2\cdot .734)-7\cdot .8518-2\cdot .6132+.6094=-6.1910196.
$$
Both contradict their floors. Therefore $k>C=641/125=5.128$, since $R(C/5)^5<1$.

**Five-axis Jensen over actual tall parents.** Set $U=1/\rho=(k/5)^5$. Each tall parent of cost $w_B$ has a primitive window $[q-w_B,q-w_B+z]$ for early tops (use the actual conductor ratio in finite windows). Write $p_B$ for its primitive mass and $\delta_B$ for unnormalized expectation of $x(1-x)$, relative position $x\in[0,1]$. The selected all-inside mass in top units is at least $\sigma(p_B)=[1-U(1-p_B^5)]_+$ up to a uniform vanishing error, by subtracting the ambient words with any axis outside. Distinct all-inside top weights are dominated by $Up_B^5$ times the fivefold conditional iid sum law; each top has 120 orderings. Smoothing cells of width $1/m$, selected mass $\sigma$ at density at most one has centered second moment at least $\sigma^3/12$. Since $\operatorname{Var}X\le1/4-\delta_B/p_B$, this gives uniformly in the windows
$$
\delta_B\le\Delta(p_B)+o(1),\qquad \Delta(p)=p/4-\frac{\sigma(p)^3}{60 U p^4 z^2},\qquad \Delta(0)=0 .
$$
The mesh error vanishes and the division is harmless: on the active part $p$ stays bounded from zero since $k>C$, and $z\ge D/4>0$ at fixed $q$. Independence here is only ambient, never conditioned on selection. For $a=U-1,\ t'=Up^5$, the second derivative of the active $(Up^5-a)^3/p^4$ is $5p^{-6}(t'-a)(22t'^2+4at'+4a^2)\ge0$, and it joins zero at zero first derivative. Hence $\Delta$ is concave. Each parent can serve at most its window’s primitive mass (and weighted mass); averaging gives $\bar p\ge I/g\ge I/s$ and $J/g\le\bar\delta\le\Delta(\bar p)$.

Feasibility requires $p_0=Di/s\le1$. We have $s\le 2/5-16/125=34/125<7/25$, $z\le I\le s$, and
$$
p_0\ge(7/12)(25/17)=175/204>6/7,\quad p_0^5>23/50,\quad U\le(31/30)^5<6/5,\quad \sigma(p_0)>7/20 .
$$
The derivative of the active subtracted term in $\Delta$ is at least $11\sigma^2/(60z^2)>1/4$, since $11(7/20)^2>15(7/25)^2$. Thus $\Delta$ is decreasing on $[p_0,1]$, and $J/s\le\Delta(p_0)$. With $M=(Di/s)^5,\ \sigma=1-U(1-M)$ this says that every feasible sequence must satisfy
$$
\frac{\sigma^3}{U M}\ \le\ 15D^2w^2(1-4j/i). \tag{1}
$$

**Exact polynomial certificate, not grid sampling.** At fixed $D,w$, the left side of (1) increases with $k$ between $C$ and the actual $k$. Its logarithmic derivative has the sign of $2UqM+U(q-3s)-q\ge 2qM-3s>0$; here $s=q-k$ and the same preceding numerical bounds hold along that segment, except that $z\le s$ is not needed for this derivative. Reduce $k$ to $C$. Increasing $D$ to $2/5$ decreases $M=(Di/(D-16/125))^5$, hence the left side at fixed $U$, and increases the nonnegative right side. It suffices to contradict (1) with $U=(641/625)^5,M=(25i/17)^5$.

On a piece where $h_1,\ldots,h_N$ are active, put
$$
G=w^2(i-4j)=w^2i-\tfrac23w^3-\sum_{l=1}^N(2wh_l^2-\tfrac43h_l^3),\qquad
Q=i(1-U+UM)^3-\tfrac{12}{5}UMG.
$$
Equation (1) would force $Q\le0$. Substitute $w=A+(B-A)x$ on each piece, $0\le x\le1$. If ordinary coefficients of $Q$ are $q_j$, its degree-16 Bernstein coefficients are $\sum_{j=0}^k q_j\binom{k}{j}/\binom{16}{j}$. All 51 are strictly greater than $1/250$. Per-piece minima (decimals are for orientation): $[1/4,1/3]$, $N=3$, minimum .00498910622640647 at coefficient 16; $[1/3,1/2]$, $N=2$, same minimum at coefficient 0; $[1/2,1]$, $N=1$, minimum .03457240556189376 at coefficient 0. Nonnegative Bernstein weights sum to one, so $Q>1/250$, a contradiction. The finite comparison with this ideal polynomial is given below.


## Finite quintic comparison
**Finite seed and genuine first shadow.** For the following finite comparison use $\ell=10^{-10},u_0=10^{-9},\varepsilon=10^{-7}$. For the order statistic $D_0=\lceil n/e^{1/5}\rceil$, as in the audited finite prefix, $n\ge5N/d>2m/e$ and $m>e^5/1000$, so $D_0>e^3$ and $D_0<m/e<|\partial F|$. The threshold value is at least $4m$ and below $c$. The low-parent and cheap-axis exceptions have total fraction $<2Qe^{-1/5}<\eta$; the initial top segment of width $\ell$ supplies more than $D_0$ parents since $Qe^{-1/5}+e/m<\ell-2\eta$. Therefore $\ge(1-2\eta)m$ good tops have all parents at least $t$ and some axis at least $Q-t-\ell$, with $4\le t\le4Q/5$. Without using an a priori $Q>5$, the entropy strengthened finite shadow gives $P_0=e|\partial F|/m>5$ and $P_0>k=5\rho^{-1/5}$. Indeed $P_0\ge k(1-\eta)^{4/5}\exp(x)$, $x=(1/64-\eta)^2/10$, $\rho\le1/(1-\eta)$, and $(1-\eta)(1+x)>1$. Thus $Q>5$ and, with $D=Q-5$, $s=Q-k$, tall count $h\le s$ exactly.

**Five-axis finite errors.** Keep the same $w,i,j,I=Di,J=Dj,z$ as the rank-five theorem. The unweighted and $x(1-x)$ weighted tall demands are $h\bar p\ge I-u_0,\ h\bar d\ge J-u_0$: there are at most five prefix intervals, a mesh/exception loss $2\eta+3/m$ per prefix, and only the first can lose an additional $\ell$. This gives $P_0\le 5+5D/12+u_0$ and $k\le5+5D/12+u_0$.

The probability of an ordered true top is $\tau=120N/d^5$, $|\tau-\rho|<2\eta$; the genuine first-four parent event has $\alpha=(\rho/5)(e/d)^4 P_0\le c_*\rho+2u_0$, $c_*=31/30$. Thus the ideal conditioned and unconditioned Fourier disks accept an additive $\varepsilon$ slack in their radii, including in the split at $1/c_*$. More explicitly when $\rho\ge1/c_*$ also use the unconditional bound $1-\rho+O(\eta)$; when $\rho\le1/c_*$ use the genuine-parent bound. Both are within $\varepsilon$ of the ideal comparison at or past their interface. The unconditional individual root centers are bounded with $\rho\le1+2\eta$. The exact comparisons in `numeric/02-rank-five-finite.py` still give the same $R=.881$ and $k>C=5.128$; there is no assertion of a finite $\rho\le1$ without the correction.

Now $D>12(C-5-u_0)/5>.3$, so $I-u_0>.17$, $s>.17$, and $z\le s+u_0<.28$, $z\ge D/4>.07$. Put $p'=(I-u_0)/s\le1$, $p_0=I/s$, $M'=(p')^5$, $M=p_0^5$. Then $0\le p_0-p'<6u_0$, $M-M'<31u_0$, $M\le1+31u_0$. The earlier lower bounds persist: $p'\ge175/204-6u_0>6/7$, $M'>.46$, $U\le(1+D/12+u_0/5)^5<6/5$, $\sigma(M')>.35$. Hence the quintic concave envelope remains strictly decreasing through $p'\le p\le1$, since $11(.35)^2>15(.28)^2$. Each parent’s centered-cell error is at most $(3\eta+1/m^2)/(60(1/2)^4(.07)^2)<\nu=10^{-20}$, because the penalty can only be active at $p>1/2$. Finite Jensen and $J\ge z/6>u_0$ give
$$
\psi(M',U)\le60 z^2[1/4-(J-u_0)/(I-u_0)+\nu/p'],\qquad
\psi(M,U)=\frac{(1-U+UM)^3}{UM}.
$$
Replacing the weighted ratio by $J/I$ costs at most $6u_0$ inside the brackets, as $I-u_0>.17$. Throughout $M'$ to $M$, $\sigma<1.001$ and $0<\partial_M\psi<3\sigma^2/M<7$. Thus the ideal left side exceeds the ideal right side of rank-five (1) by at most $60(.28)^2(6u_0+2\nu)+7\cdot31u_0<3\varepsilon$. Decrease $k$ to $C$, increase $D$ to $2/5$ exactly as in the ideal monotonicity calculation above; the ideal gap decreases and $M$ never exceeds $1+31u_0$. But at that endpoint the already certified $Q_{\rm poly}>1/250$ gives a gap $Q_{\rm poly}/(iUM)>1/500>3\varepsilon$, since $i\le1$ and $UM<2$. Contradiction. This proves that a counterexample at these bounds must have $m\le e^4$.


## Low-degree carry and the remaining ranks

Once $m\le e^4$, the first-shadow prefactors satisfy
$b_2<15,\ b_3<6,\ b_4<5,\ b_5,b_6<4$.
The elementary ambient counts of all degrees at most $j$ are
$\binom{e+j-1}{j}\le e^j$ for the exponents used here. These and the
explicit $38m/e$ discard count give the concentration cases below;
they do not assume ranks vanish.

For the cubic range $e^{5/2}<m\le e^{7/2}$ the fraction outside its
squarefree tops is at most
$38/e+e^{-1/2}+5e^{-1/6}+4e^{-3/8}+4e^{-1/2}<\eta$.
For the quartic range $e^{7/2}<m\le e^4$ it is at most
$38/e+e^{-1/2}+4e^{-1/4}+4e^{-2/5}<\eta$. If the quartic
branch survives, its own shadow forces
$m>(2/243)e^4$ since $(4(1-\eta)/Q)^4>16/81$.
Rank one and two are treated explicitly next.

**Carry inequality.** Write $H_{\rm Ap}=Lm+r_0$, $0\le r_0<m$, $\ell_0=m-1-r_0$. For each canonical word $x$, write $H_{\rm Ap}-w(x)=m k_x+u_x$ with $0\le u_x<m$; then $k_x$ is precisely the number of its translates below conductor, so $n=\sum_x k_x$. Put $\lambda_x=\sum_{i:x+\mathbf e_i\notin\mathcal D}(x_i+1)$, where $\mathcal D$ is the canonical downset, and $h_j=|\{x\in\mathcal D:|x|=j\}|$. For $y$ of degree $j\ge2$, summing the deficits of its immediate parents with multiplicities $y_i$ gives
$
 \sum_i y_i k_{y-\mathbf e_i}
 =L+(j-1)k_y+\varepsilon_y,\qquad
 \varepsilon_y=\frac{r_0+(j-1)u_y-\sum_i y_i u_{y-\mathbf e_i}}m .
$
On summing, the left coefficient for a nonzero $x$ is $e-1+|x|-\lambda_x$; the right has $L$ repeated $m-e$ times and degree term $(|x|-1)k_x$ on degrees at least two. Canceling the degree terms and adding $k_0=L$ yields $en-c=\ell_0+\sum_{x\ne0}\lambda_xk_x+\sum_y\varepsilon_y$. Further,
$
 -\varepsilon_y
 \le\left\lfloor\frac{(j-1)(m-1-u_y)+\ell_0}{m}\right\rfloor
 \le j-2+\left\lfloor\frac{m-1-u_y+\ell_0}{m}\right\rfloor .
$
The $u_x$ are distinct residues, so the latter floors sum to at most $\ell_0$, giving the fully finite inequality
$
 W:=en-c\ \ge\ \sum_{x\ne0}\lambda_x k_x-\sum_{j\ge3}(j-2)h_j .
$
In this strip the last sum is at most four times the count of ranks at least three.

**Partition with no cubic multiplicity lower lemma.** Keep the discarded low/nonsquarefree count $<38m/e$ and the first-shadow share bound. The extra prefactors are $b_2<15,\ b_3<6$.

- If $m\le e^{3/2}$, ranks at least two have total squarefree-top fraction at most $34e^{-1/2}$: for each $2\le r\le6$ the exponent $(r-3/2)/(r-1)\ge1/2$, and the prefactors sum to less than $15+6+5+4+4=34$. Together with the zero row and exceptions this gives a rank-one family of size $\ge(1-\eta)m$. In particular $m\le(e-1)/(1-\eta)$. If a unit vector $x$ is low, then $k_x\ge1$ and $\lambda_x\ge e-2h_2$, since degree-two children have only $2h_2$ deletion occurrences in total. Carry gives $W\ge e-6\eta m>0$. If no unit is low, no word of degree at least two is possible (any of its one-axis divisors costs below $c$, since total weight is at most $H_{\rm Ap}$ and another axis exceeds $m$). Then carry gives $W\ge0$ directly.
- If $e^{3/2}<m\le e^{5/2}$, at most $e$ rows have degree at most one, while squarefree-top ranks $3,\ldots,6$ have share at most $19e^{-1/4}$. Thus a squarefree rank-two top family $F_2$ has $N\ge(1-\eta)m$. All its parents $\partial F_2$ are low units, with total $\lambda$ at least $e|\partial F_2|-2h_2$, by the same child count. Carry and the first shadow imply
$
 0>W/m \ \ge\ 2(1-\eta)\rho_2^{-1/2}-2-4\eta,\qquad \rho_2=2m/e^2.
$
Consequently $\rho_2>.999$ and its actual accepted ordered pair probability $\tau_2=2N/(e-1)^2>.99$. Center the top offsets at $1/2$, and use the first two semicircle moments $2/\pi,0$, within $3\eta$ for the true accepted law by deleting missing grid sites and rounding. For the law of one primitive phase $Z$, write $s_j=\mathbb EZ^j$. The positive rejected pair residual gives $|s_1|^2>\frac{99}{100}(7/11-3\eta)-\frac1{100}>.61$ and $|s_2|^2<.01+3\eta<.11^2$. Rotating $Z$ to put $\mathbb EZ$ on the real axis gives $|s_1|^2\le (1+|s_2|)/2<.555$, contradiction.
- If $e^{5/2}<m\le e^{7/2}$, the preceding high-rank shares are unchanged and the count of degrees at most two has fraction at most $e^{-1/2}$ instead of $15/e$. This again produces the untouched $(1-\eta)m$ cubic family. Its own ordinary first-shadow lower bound now implies $m>(e^3/40)$, since $\rho_3\ge[3(1-\eta)/(27/5)]^3>6/40$. The finite cubic checker used $m_0=e^3/15$ only as a lower envelope in its mesh/seed error checks: rerun those with $m_0=e^3/40$, no changes to the clipped or upper-linked interval inequalities. Its seed order exceeds $e$, since $L_0/e>(2/40)e^{2/3}>1$. Apply [the finite cubic proof](02-cubic.md).
- If $m>e^{7/2}$, the quartic family and ensuing proof apply [in Step 3](03-quartic.md).


## Arithmetic

Replay `numeric/01-rank-five-bernstein.py` through `numeric/04-unconditioned-cubic-phase.py` via the top-level checker. In the window domination argument, use any true $[c-w_B,c-w_B+zm]$ primitive window for a tall rank-four parent $B$, including parents with no good extensions; do not condition the selected law to be independent.
