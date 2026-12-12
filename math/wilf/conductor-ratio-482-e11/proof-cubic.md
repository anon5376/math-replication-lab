# Cubic scale and depth four

Use the actual cubic family and notation from [the rank chapter](proof-rank.md). Throughout this chapter $r=6m/e^3$ is a scale, not the ordered acceptance probability $\rho=6N/d^3$.

## 1. The cubic phase gate and the real height

The same-grid identity in the rank chapter gives the cubic disks at $R=.914$ with additional error .00034 if $r\ge R$. To see why these disks are incompatible with a positive primitive phase law, rotate by a cubic root of unity to center the first moment at the positive real root, then optionally conjugate. The third moment has one of the centers at arguments $\pi/3$ or $\pi$. For a disk of radius $B<C$ about a positive real power $C$, a branch of the $j$-th root lies within $C^{1/j}-(C-B)^{1/j}$ of its central root: apply the absolutely convergent binomial expansion and take the sum of the absolute coefficients, which is largest on the inward real radius. This also bounds its projection when the test direction differs from its central direction.

Use
$$
\begin{split}
 P(x)&=-12\cos x+8\cos(2x)-4\cos(3x)+\cos(4x)\ge-7,\\
 T(x)&=-7\cos x+2\cos(3x)-\cos(4x)\ge-6.
\end{split}
$$
Writing $y=\cos x$, their differences from $-7,-6$ are respectively $8y^2(y-1)^2$ and $(1-y)(8y^3-8y+5)$, nonnegative on $[-1,1]$. In the first third-root case use $P(x-\pi/12)$; its first and third test directions are each within $\pi/12$ of the corresponding center. In the second use $T(x)$. The exact root and projection bounds in [08](certificates/08-cubic-preseed-phase.py) make the resulting expectations strictly below $-7,-6$. Thus $r<.914$.

Let $s=N/m$, $k'=3G_3r^{-1/3}$, and $h=e|G|/m$, where $G$ is the set of actual cubic parents with a second translate below $c$. From the stronger shadow inequality the cubic shadow costs at least $s^{2/3}k'$ in units $e/m$. The ranks four and five shadows cost separately at least $4\beta_4+5\beta_5$. They do not share a rank with the cubic shadow. Each listed tall parent contributes an additional distinct low translate (even when residue classes are used for counting the parents).

For any $u<b=(Q-3)/2$, a cubic top has a tall deletion: if all three primitive excesses $y_i=v_i-1$ were at most $u$, then $\sum y_i=Q-3+u$ would force $u\ge b$. This baseline and the rough shadow bound give $k'<4$, since $Q-b=(Q+3)/2\le3.91$ and the pre-seed omission is below .000147. Therefore
$$
 \nu\ge sk'+h+4\beta_4+5\beta_5
 \quad\Longrightarrow\quad
 h\le Q-k'+4(44/e).
$$
Here $s^{2/3}\ge s$, and a degree-four or degree-five omission costs at least as much in its own low shadow as it removes from $sk'$. Set $S=Q-k'$; the remaining real jitter is less than $h_e=1.77\cdot10^{-9}$, and $k'>3.11065$. The shadow without any seed also forces $Q>3$ on a possible cubic failure.

## 2. Real seed and the regular conductor strip

Take the $L$-th actual Apéry value $T_0$, where $L=\lceil n e^{-1/3}\rceil$. The real cubic first shadow implies $L>e$ and $L\le n$, so $T_0\ge2m$ and $T_0<c$. At most $d(L-1)$ actual cubic top words have an earlier parent. If $A$ is the set of primitive residues of literal weight $<c-T_0$, addition to the first $L$ actual Apéry residues stays below $c$. The Plünnecke–Petridis inequality gives $|3A|\le n^3/L^2$, so at most that many actual tops are all-cheap. Each exception is $<Qe^{-1/3}m$. They are different events and need not be independent.

Use $\ell=.001187$ when $4\le Q\le4.82$. The first actual top interval of length $\ell$ contains a cubic all of whose parent pairs have weight at least $T_0$: the pre-seed omission and the earlier-parent exception together are smaller than that interval. Averaging its three pairs gives $T_0/m\le2(Q+\ell)/3$. Put $t_s=\min(T_0/m,2Q/3)$, $\theta=Q-t_s-1$, and call a primitive high if $y\ge\theta-\ell$; write $p$ for its baseline fraction. Every true cubic with a noncheap axis has a high axis. A deletion is tall exactly when its removed axis has $y>u$.

**Clipped case $\theta\ge1$.** Every high axis in $u<1-\ell$ is tall, regardless of earlier parents. The high *existence* baseline therefore gives
$$
 hp\ge1-\ell-d_H,\qquad d_H=\eta_{\rm pre}+Qe^{-1/3}+\mathrm{mesh}.
$$
For the aggregate high count use the whole pre-seed family. Independent triples have expectation $3p$; the rejected tuples remove at most $3(1-\rho)$. After dividing by $m$, retaining the separately omitted final strip, and using $\rho=6N/d^3$, this yields
$$
 r hp \ge 3p-3(1-r)-3r(\eta_{\rm pre}+\ell+\mathrm{mesh}).
$$
Indeed multiplying $3p-3$ by $(d/e)^3$ increases it, and the actual accepted term $3\rho$ converts to $3rs$. Inserting $h\le S+h_e$ into the two inequalities gives $3\le S(3-2r)+3d_1+(Q-3)d_2$, with the exact $d_1,d_2$ of [07](certificates/07-cubic-regular-and-clipped.py). In particular $S\ge1-d_1$ forces $r>.48$. Split $k'$ at $17/5$; for the first range use $r\ge (3/(17/5))^3$, and for the second use $S\le Q-17/5$. Both right sides are below three.

**Regular case.** Put $v=(t_s-2)/2$ and $w=t_s-(Q+1)/2$. The uncolored mandatory baselines are one tall for $u<b$, two for $u<v$, and three for $u<w$ when the actual pairs are at least the seed. The latter two follow first because two short axes would have total normalized weight below $t_s$, and then by adding the two containing pair inequalities for each axis. Hence $h\ge 3t_s/2-3-d_G-2d_U$, where $d_G$ is the pre-seed omission plus mesh and $d_U$ adds only the earlier-pair exception. Set $d_0=d_G+2d_U+h_e$, $z_c=Q-3-2S/3$, and ${\rm trim}=\ell+2d_0/3$. Every high occurrence is tall before $z_c-{\rm trim}$, and a tall high is compulsory before $b$ except for the no-high event bounded by $d_H$: before $\theta-\ell$ use the guaranteed high, afterward every tall is high.

Combine the baseline one with the first or second additional high counts. For independent labels the weighted exceptions for those additional counts have probabilities at most $3p(1-p)^2$ for one extra, and $2\cdot3p(1-p)^2+3p^2(1-p)$ for two extras, besides the presence exception already paid. Thus the necessary inequalities are
$$
 Sp\ge b-d_H-h_e,\qquad
 (p+2j/3)S+\frac3r p(1-p)(j-p)-(j+1/2)(Q-3)
 \ge -[(j+1)d_H+j\,{\rm trim}+h_e],\quad j=1,2.
$$
Here $(d/e)^3$ can only reduce the upper probabilities. The first inequality gives $p>.525$; the genuine cubic cost gives $r^{2/3}>.386$. The left side of the second is increasing in $r$ for $j=1$ there and for $j=2,p\ge.89$, since the scaled derivative is at least $(p+2j/3)r^{2/3}-3p(1-p)(j-p)$. Substitute $r=.914$ and $S\le Q-3.11065$. For $j=1$, the $Q$-slope changes sign at $p=5/6$; use $Q=4$ below and $Q=4.82$ above. For $j=2,p\ge.89$, use $Q=4$. The rational endpoint and tangent inequalities in [07](certificates/07-cubic-regular-and-clipped.py) give a contradiction in each case, with the distinct $j=1$ and $j=2$ finite payments. This closes the cubic scale through $4.82m$ for $Q\ge4$.

## 3. Depth at most four

The quartic possibility when $Q\le4$ is eliminated by the .95 gate described in [the quartic chapter](proof-quartic.md). For a cubic at $Q\le4$ the reload gives the stronger pre-seed omission .0000466. Repeat the order-statistic seed argument with $\ell=.000909$. Put $b=(Q-3)/2$, $v=t_s/2-1$, $\theta=2b-2v$, so $0\le v\le2b/3$. The high and upper colors mean $y\ge\theta-\ell$ and $y\ge v-\ell$, with baseline masses $p\le P$. Among triples with all pairs at least the seed, at least two axes are upper; independently, every triple with a noncheap axis has one high. Both colors yield tall deletions whenever $y>u$.

An earlier true pair has an extending axis of cost at least $Q-T_0/m$. By $T_0/m\le 2(Q+\ell)/3$, that axis lies in the high class. Thus the earlier-pair exception fraction is at most $p\gamma$, not the full $\gamma$, where $\gamma<4e^{-1/3}$. Let $\chi<4e^{-1/3}$ bound all-cheap, and include the pre-seed and grid omission in $d_G$. The losses for the two colors are
$$
 d_H=d_G+\chi,\qquad d_U=d_G+p\gamma,\qquad d_J=d_G+\chi+p\gamma.
$$
Use $d_J$ only for the sole joint extra window. The pre-seed height bound is the same absolute $h\le2b-.11065+h_e$. The high baseline forces $p>.561$ using $b\le1/2$. The uncolored tally requires $h\ge\max(2b-v,3v,3b/2)-\ell-d_H-2d_U$, from the three mandatory bands, and gives $r^{2/3}>.84$.

Let $w_0=\max(b,\theta)$ and $S_0=2b-.11065$. The high baseline on $u<w_0$ is either the guaranteed high or the fact that a tall deletion there is already high. Its excess charge on $u<\theta$ fails beyond the baseline only with exactly one high. The upper baseline on $u<b$, its second on $u<v$, and the extra upper on $u<v$ have the analogous property for two upper. On the common extra window the only pattern with neither extra is one high, one upper but not high, and one outside upper. With
$$
 C_H=3p(1-p)^2/r,\quad C_U=3P^2(1-P)/r,\quad
 C_J=6p(P-p)(1-P)/r,
$$
the necessary unperturbed left sides are $S_0p,\ S_0p+C_H,\ S_0P,\ S_0P+C_U,\ S_0(p+P)+C_J$ with targets $w_0,\ w_0+\theta,\ b+v,\ b+2v,\ w_0+b+2v$. The finite losses go with the actual intervals: a baseline below its own threshold uses no trim when the uncolored test already forces it; another coordinate pays $\ell$ per trimmed copy and the $d_H,d_U,d_J$ charge appropriate to the event. The actual $h_e$ is charged once multiplied by the coefficient $p,P$, or $p+P$, not as a generic color loss.

In detail the uncolored three forms pay $\ell+d_H+2d_U+h_e$; the two high baseline forms, then the two excess-high forms, pay
$$
 d_H+h_ep,\quad \ell+d_H+h_ep,\quad
 \ell+2d_H+h_ep,\quad 2\ell+2d_H+h_ep .
$$
The upper forms pay $\ell+2d_U+h_eP$ and $2\ell+3d_U+h_eP$. The two joint forms pay $2\ell+d_H+2d_U+d_J+h_e(p+P)$ and the same with $3\ell$. Replacing $r$ by .914 and the ideal remaining height by $S_0$ only relaxes these necessary conditions: differentiate in $r$ before the height replacement, using $r^{2/3}>.84>3(1-p)^2$, $3P(1-P)\le.75$, and $6p(P-p)(1-P)\le(3/2)p(1-p)^2$. The real seed and input gates are [09](certificates/09-depth-initial-inputs.py); [10](certificates/10-depth-linked-colors.py) bounds color polynomials in each $p,P$ box and eliminates the two remaining real height variables by exact Fourier–Motzkin. It finds no feasible box. This closes the cubic scale for $Q\le4$, without an external depth-four Wilf theorem.
