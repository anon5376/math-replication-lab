# Canonical words, rank, and genuine phase measures

## 1. The actual Apéry words

Assume $en<c$, and write $Q=c/m$, $d=e-1$. By the [all-conductor multiplicity theorem](https://github.com/anon5376/math-replication-lab/blob/4d0d686f8750f7976e07ab513093a7f746a3b653/math/wilf/STRONGER_CUBIC_BOUND.md), we may assume $m>e^3/15$. Indeed its upper bound $\binom{(6e-1)/7}{3}$, with the real polynomial convention, exceeds $e^3/15$ for $e\ge10^{11}$. The comparison is checked in [02](certificates/02-canonical-rank-constants.py).

Fix an ordering of the $d$ minimal generators other than $m$. For each residue modulo $m$, take its least element of $S$ and a lexicographically least exponent vector representing it without $m$. This is one canonical word per Apéry residue. A divisor of a canonical word is canonical: replacing it by a word of lower actual weight, or by a lexicographically better word at the same weight, would improve the original after adding the same complementary exponents. In particular, distinct canonical words are distinct residues. The top grid is $\{c,c+1,\ldots,c+m-1\}$, with every residue once; only the Apéry representatives that actually belong to this grid are called top words.

Every word has degree at most five, since each generator costs at least $m$ and every Apéry value is below $c+m\le5.82m$. There are at most $n$ low Apéry words. From a nonsquarefree top word, delete one occurrence of a repeated generator. The resulting canonical parent is below $c$ and still contains that generator. For a given parent there are at most four choices of a repeated generator already in its support. Thus low and nonsquarefree words together account for at most $6n$. If $Q\le4$, degree five is absent and this crude count can be bounded by $20m/e$.

For $j=3,4,5$, let $N_j$ be the number of actual squarefree top words of degree $j$, and let $\partial F_j$ be their immediate shadow. Every parent is an actual low canonical word. The continuous Kruskal–Katona inequality, in the form
$$
|\partial F_j|\ \ge\ \frac{j}{(j!)^{1/j}}N_j^{(j-1)/j},
$$
follows from the usual real-binomial form: $j!\,N_j=x(x-1)\cdots(x-j+1)$ and $(j-1)!\binom{x}{j-1}$ omits the smallest factor, so the stated power inequality follows. We also have $d|\partial F_j|\ge jN_j$ by double counting one missing generator. Shadows belonging to different ranks are disjoint canonical words.

Write $\beta_j=N_j/m$, $\nu=en/m$. In particular,
$$
 \nu\ge\sum_j\frac{j}{(j!)^{1/j}}\beta_j^{(j-1)/j}\frac e{m^{1/j}},
 \qquad
 \frac e m|\partial F_j|\ge j\beta_j.
$$
Only shadows actually being charged are included in the sum.

## 2. Rank concentration

If $m>e^{9/2}$, squarefree degrees at most four have at most $e^4$ words. Thus $\beta_5\ge1-6Q/e-e^{-1/2}$ and the degree-five shadow alone costs at least $5\beta_5>Q$, a contradiction. We split the remaining range at $m=e^{7/2}$.

**Quartic scale** $e^{7/2}\le m\le e^{9/2}$. Degrees at most three cost at most $e^3/m\le e^{-1/2}$. The first shadow gives $\beta_5<4(m/e^5)^{1/4}\le4e^{-1/8}$. Hence $\beta_4>1-p$ with $p=.169$. The quartet shadow costs at least $4(1-p)$, and $N_4\le d^4/24$ gives $m\le e^4/[24(1-p)]$. Applying the rank-five shadow to the remaining low budget improves the bound to
$$
 \beta_5\le
 \left[\left(\frac{Q-4(1-p)}5\right)^5\frac{120}{24(1-p)}\right]^{1/4} e^{-1/4}.
$$
Repeating with the resulting total omission $p=.000624$ bounds the coefficient in brackets by .16. The true rank-four shadow also gives $m>.01 e^4$, so the nonquintic omission, including the lower-degree rows, is at most
$$
 \alpha\le(6Q+100)/e.
$$
If $\beta=N_5/m$, the actual quartic family has fraction $s=N_4/m=1-\alpha'-\beta$ with $\alpha'\le(6Q+100)/e$, and $1-s\le\eta=.0002847$. Here $\alpha'$ is the actual nonquintic omission; the same symbol $\alpha$ below may denote it. All of these constants are outward checks in [02](certificates/02-canonical-rank-constants.py). This family has not been thinned by a seed or a phase condition.

**Cubic scale** $e^3/15<m<e^{7/2}$. Squarefree grades at most two and the low/repeated words together cost $<44m/e$. The rough bound
$$
 1-N_3/m\le 44/e+4e^{-1/6}+4e^{-1/3}<.06
$$
uses the fourth- and fifth-degree shadows, with $e^{-1/3}$ larger than the needed $e^{-3/8}$ term. Consequently $m<e^3/5$, and the cubic shadow costs at least $3(1-.06)$. Recharging the actual quartic and quintic shadows against the remaining low budget gives respectively $.670e^{-1/3}$ and $.706e^{-1/2}$ as fractional upper bounds. The actual pre-seed omission is at most .000147. The separate $Q\le4$ pass has no quintics; the first pre-seed omission is at most .0000755 and the reload after the cubic phase exclusion is at most .0000466. The arithmetic and the distinct cubic closure appear in [07](certificates/07-cubic-regular-and-clipped.py), [08](certificates/08-cubic-preseed-phase.py), and [09](certificates/09-depth-initial-inputs.py). These estimates concern all possible $m$, not only an asymptotic relation between $m$ and $e$.

## 3. Law of an actual accepted event and its rejected prefix

Fix rank $j\in\{3,4\}$. Draw $j$ independent labels uniformly from the $d$ nonmultiplicity generators, with replacement. Let $F$ be the event that their unordered set is an actual squarefree top word; all $j!$ orders of each word are accepted. Thus $\rho=j!N/d^j$ is an actual probability. Let $E_0$ be the event that the first $j-1$ labels, in their given order, form a member of its genuine immediate shadow. Its probability is $\rho t$, with
$$
  t=\frac{d|\partial F|}{jN},\qquad
  \rho=\frac{j!N}{d^j}.
$$
This is a statement about actual words, not all tuples of sufficiently small cost. Distinctness is required in $F,E_0$; the independent baseline may have repeated labels.

Give a label of normalized real cost $v$ phase $\exp(i\pi(v-(Q+1/2)/j))$. Let $\mu$ be its baseline law. On an accepted word at offset $u$ the product phase is exactly $\exp(i\pi(u-1/2))$; its law is $W$. The pushforward $B_0$ of the first $j-1$ labels on $E_0^c$ is a positive submeasure of $\mu^{*(j-1)}$, of mass $1-\rho t$. On adding the independent last label, this entire event is rejected because acceptance implies $E_0$. It follows that
$$
 B_0*\mu \le \mu^{*j}-\rho W,
 \qquad C_0=\mu^{*j}-\rho W-B_0*\mu\ge0.
$$
Thus $C_0$ has mass $\rho(t-1)$; the measures need not be independent of one another. For a ceiling $t\le T$ with $\rho T<1$, trim $B_0$ by the factor $(1-\rho T)/(1-\rho t)$, set $B$ equal to the trimmed measure, $A=\mu^{*(j-1)}-B$, and $C=\mu^{*j}-\rho W-B*\mu$. These are genuine positive measures of masses $1-\rho T,\rho T,\rho(T-1)$ for $B,A,C$ respectively. The mass removed from $B_0*\mu$ is added to $C$. No ideal limiting law is being asserted positive in an exact decomposition.

The centered continuous semicircle has moments $U=(2/\pi,0,-2/(3\pi),0)$. The actual $m$-grid is uniform before removing actual unaccepted rows, so for $j\le4$ the modulus of the error in each relevant quartic harmonic is at most $2\eta+4\pi/m<.00057$. This is the Fourier error, not a height error. In the coarse and fine arguments we use the genuine common constraints
$$
 |\mu_l^j-\rho U_l|\le1-\rho+\mathrm{FEPS},\qquad
 |\mu_l^j-\rho U_l|\le \rho(T-1)+(1-\rho T)|\mu_l|+\mathrm{FEPS}.
$$
The latter inequality follows also when using a numerical ceiling without forming trimmed measures: its right side is increasing with $T$. Forming $A,B,C$ separately requires $\rho T<1$.

For cubic phase exclusion, write $r=6m/e^3$ and $r'=6m/d^3$, so $\rho=r's$. If $r\ge R=.914$, downweight the accepted event by $R/r'$. On the literal grid write $W=(U_m-M)/s$, with $M\ge0$ of mass $1-s$. Then
$$
 \mu^{*3}=R U_m-RM+J,\quad J\ge0,\quad |J|=1-Rs.
$$
Thus $|\mu_l^3-RU_l|\le1-R+2R\eta_{\rm pre}+\mathrm{mesh}$. The additional error is $<.00034$ in both cubic passes. This is the common starting point of [08](certificates/08-cubic-preseed-phase.py).

## 4. The stronger shadow factor from the same deleted law

The improvement needed below is
$$
 t>G_j\rho^{-1/j},\qquad G_3=7547/7500,\quad G_4=251/250.
$$
Here is the measure argument connected to [01](certificates/01-common-deletion-entropy.py). Let $P$ be uniform on the ordered accepted event, $\lambda$ its one-coordinate marginal, and $R_0=\lambda^{\otimes j}$. Set $\delta=\log(\rho t^j)$. Shearer's inequality applied to the $j$ coordinate shadows gives $\delta\ge0$. More precisely, dual total correlation $H(P)-\sum_i H(X_i\mid X_{-i})$ is at most $\delta$ by the shadow support size. It dominates $I(X_i;X_{-i})$ for each $i$, by the conditional entropy chain rule. Hence total correlation $D(P\|R_0)\le(j-1)\delta$.

For a fixed first label the accepted slice is contained in the true ordered shadow, so $d\lambda/d\mathrm{unif}\le t$. On $F$ this gives $dR_0/dP\le q_0=e^\delta$. Write $v=R_0(F)$. Relative entropy gives $v\ge e^{-(j-1)\delta}$. Projecting to the sum phase gives a positive identity
$$
 \lambda^{*j}=q_0 W-U_d+V_d,\qquad
 U_d\le q_0 W,\quad |U_d|=q_0-v,\quad V_d\ge0,\quad |V_d|=1-v .
$$
The deletion $U_d$ is the *same* in modes one and three.

If $\delta\le D$, let $L\ge e^D$ be the outward rational exponential bound. Pad the deletion by defining $U_L=U_d+(L-q_0)W$. This preserves an exact identity
$$
 \lambda^{*j}=LW-U_L+V_d,\qquad 0\le U_L\le LW,\qquad |U_L|=L-v.
$$
In particular $|U_L|\le b_0=L-L^{-(j-1)}$ and $|V_d|\le c_0=1-L^{-(j-1)}$. Use $w_1=2/\pi_{\rm hi}-.00060$, $w_3=2/(3\pi_{\rm hi})-.00060$. The first and second harmonic bounds follow from this padded identity and the mass caps. In a cell with $|\lambda_1|^2\le A_{\rm hi}$, the *same padded* $U_L$ satisfies
$$
 \Re(U_L)_1\ge\ell=Lw_1-c_0-A_{\rm hi}^{j/2}.
$$
If $\ell\ge b_0/2$, integrate the tangent to $4x^3-3x$ at $x=\ell/b_0$, with $x=\cos\theta$. The tangent is a global lower on $[-1,1]$ because $(x-u)^2(x+2u)\ge0$ when $u\ge1/2$. It gives $\Re(U_L)_3\ge4\ell^3/b_0^2-3\ell$; otherwise use $-b_0$. Thus the conditional lower on $-\Re(\lambda_3^j)$ uses the same actual deletion as the first mode.

For completeness rotate $\lambda_1=a\ge0$, and write $p=1-a^2,z=\lambda_2$. Positivity of the four-moment Toeplitz matrix puts $\lambda_3$ in the disk with center $a(2z-a^2-z^2)/p$ and radius $p-|z-a^2|^2/p$. Take the limiting rank-one case separately, or let $p\downarrow0$. The rational subcell test in [01](certificates/01-common-deletion-entropy.py) compares this disk to the conditional third lower radius under the first/second bounds. At $D=.0188$ for $j=3$ and $D=.016$ for $j=4$, all cells are contradictory. The error .00060 contains the actual cubic or quartic grid error. These exact restrictions imply the displayed $G_j$.

The proof continues with [the cubic case](proof-cubic.md) or [the quartic marks and shells](proof-quartic.md).
