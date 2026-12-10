# Positive phase laws and closure of the conductor ranges

This chapter concludes the [actual rank reduction](proof-ranks-and-cubic.md) and [real quartic argument](proof-quartic-real.md). Use the measure implications in [the phase companion](../conductor-ratio-482-e11/proof-phases.md#1-coarse-and-fine-positive-law-tests), with the finite allowances listed here.

## 1. Actual acceptance, rejection, and common grid errors

Draw four independent primitive labels uniformly from the $d=e-1$ nonmultiplicity generators. Accept exactly the ordered permutations of actual squarefree quartic tops. Its probability is $\rho=24N_4/d^4$. If $F_0$ is the event of an actual ordered three-label shadow prefix, then its probability is $\rho t$. Give label excess $y$ phase $\exp(i\pi(y-(D+1/2)/4))$. Its law is $\mu$ and the actual accepted sum law $W$ is the law of $\exp(i\pi(u-1/2))$ on the selected real grid.

The phase pushforward $B_0$ of $F_0^c$ is a positive measure dominated by $\mu^{*3}$. Every completion of that event is rejected. Thus $B_0*\mu\le\mu^{*4}-\rho W$. If $t\le T$ and $\rho T<1$, trim $B_0$ to mass $1-\rho T$; call the result $B$. Then
$$
 A=\mu^{*3}-B\ge0,\qquad
 C=\mu^{*4}-\rho W-B*\mu\ge0
$$
have masses $\rho T$ and $\rho(T-1)$. No independent rejected-label law is assumed. In a coarse test at reference density $R\le\rho$ one can instead use the two actual positive measures $\mu$ and $\mu^{*4}-RW$; that operation does not manufacture a new rejected prefix.

The whole uniform semicircle reference has first four moments $(2/\pi,0,-2/(3\pi),0)$. In each group let $M$ be the positive real deleted subgrid law, of mass at most $\eta$. The retained law is $W=(U_m-M)/(1-|M|)$. For the first harmonic the phase of any omitted row is on the semicircle with nonnegative real part, so its displacement from $2/\pi$ has modulus at most $\sqrt{1+(2/\pi)^2}$. For the third use $1+2/(3\pi)$, and for both even harmonics use $1$. This gives the respective relative bounds with the verified discrete mesh. They are multiplied by at most $.875$ only after the independent terminal high-density cut. A relative forcing error, a quartic-power error, an actual omitted-top budget, and a real height error are not the same quantity.

The entropy proof is the [same deleted-law argument](../conductor-ratio-482-e11/proof-rank.md#4-the-stronger-shadow-factor-from-the-same-deleted-law). In its notation the genuine marginal product has signed identity $\lambda^{*4}=q_0W-U_d+V_d$. To use an outward exponential bound $L\ge q_0$, pad by $U_L=U_d+(L-q_0)W$, preserving the positive identity with coefficient $L$ and $U_L\le LW$. The first and conditional third use that same padded deletion. With $\delta=.016$ the exact signed tests give $t>G_4\rho^{-1/4}$, where $G_4=251/250$. The actual initial $\rho=.95$ first/even test gives a contradiction, so the true low budget supplies $\nu>4.06$ before the first forward calculation.

## 2. The independent coarse and fine phase gates

The approximate fourth-power relations here mean enclosing disks, not equalities with a limiting law. The actual positive-prefix decomposition gives
$$
 |\mu_l^4-\rho U_l|
 \le\rho(T-1)+(1-\rho T)|\mu_l|+\varepsilon_l
$$
at a proposed ceiling $T$ (and the corresponding unconditioned radius $1-\rho+\varepsilon_l$). The coarse verifiers compare exact lower expectations of two probes under their positive measures with disk upper expectations. They use common density monotonicity, not substitute the high reference density into the quartic height tally.

For the finer gate, at harmonic $l$ write $z_l=\mu_l$, $b_l=B_l$, and $c_l=C_l$. Then $A_l=z_l^3-b_l$ and $c_l=z_l^4-\rho W_l-b_l z_l$. Given the four probe coefficients $u_l,f_l,g_l,h_l$, their actual combined expectation is bounded above using any complex multiplier $M_l$ and a center $k_l$ for the enclosing $\rho W_l$ tube:
$$
\begin{split}
 &\Re\big(u_lz_l+f_lz_l^3+(h_l-M_l)z_l^4+M_lk_l\big)\\
 &\quad +(1-\rho T)|g_l-f_l-(h_l-M_l)z_l|
       +(\rho(T-1)+|\rho W_l-k_l|)|M_l|.
\end{split}
$$
This follows by substitution and the positive-mass cap on $c_l$. A proposed multiplier may be found numerically; the printed certificate then proves the rational inequality over the whole rectangle using range, residual and curvature bounds. The four separate lower probe minima come from their actual positive measures. The forcing term $\rho\Re\sum_l h_l W_l$ is bounded below using the **same** real omitted-grid set by bounding the whole deleted-score polynomial on the semicircle. It is not the sum of four independently chosen omitted-mode errors.

For the terminal ranges the first and third fourth powers have positive and negative real parts respectively. A fourth-root rotation chooses the principal first root without changing the accepted product; conjugation leaves two third-root quadrants, around $\pi/4$ and $3\pi/4$. The exact boxes cover both, with real and imaginary parts of the even modes bounded by $.6$. The coarse exclusion above $.875$ is made first; inside the remaining bands the four measures have strictly positive prescribed masses. The terminals before the last strip use $T=1.04930$; the last has its own stronger $T=1.04975$ and lower density $.8367$. These phase conclusions do not use a sharpened absolute real shelf that depends on them.

## 3. Closed ranges with their own budgets

The cubic and direct depth-four gates are in [the rank chapter](proof-ranks-and-cubic.md). The true quartic interval from $4$ to $4.18$ is also closed by the direct bound $t\le Q/(4(1-\alpha))<1.04930$. For the rest of the first group the weaker real bootstraps are checked over closed conductor subbands, followed by the independent wide $\rho<.883$ cut and terminal coarse/fine steps. The following real and phase allowances are used separately:

| Upper $Q$ | $\eta$ | Relative | Absolute odd/even below $.875$ | Weak real $t$ upper | Independent $T$ lower | Proven absolute $\nu$ for final forward shelf |
|---|---:|---:|---|---:|---:|---:|
| $4.60$ | $.001275$ | $.00155$ | $.001357/.001118$ | $1.07050$ | $1.04930$ | $4.47$ on $[4.48,4.60]$ |
| $4.61$ | $.001302$ | $.001582$ | $.001385/.001142$ | $1.07180$ | $1.04930$ | $4.585$ |
| $4.63$ | $.001355$ | $.00165$ | $.001444/.001188$ | $1.07430$ | $1.04930$ | $4.600$ |
| $4.64$ | $.001383$ | $.00168$ | $.001470/.001213$ | $1.07560$ | $1.04930$ | $4.618$ |
| $4.65$ | $.001410$ | $.001715$ | $.001501/.001237$ | $1.07710$ | $1.04975$ | $4.630$ |

The first real group uses only $\nu>4.06$ on $[4.18,4.48]$ (72 exact boxes); on $[4.48,4.60]$ its preliminary $\nu>4.39$ proves the separately stronger $4.47$ in 14 boxes, used for the final 246. The next groups' weaker pre-absolute $\nu$ bounds are respectively $4.45,4.45,4.47,4.48$. They follow from the wide independent density gate and weak actual real tall count. The corresponding final real chart counts are $76,1146,1380,1464$, with no missing seams. For the final group the independent terminal proof uses six density bands and both third orientations (48 tests, 162,450 exact internal polynomial rectangles). After that step the separate absolute real test has 36 boxes, then the terminal comparison uses all ten stated same-density bands. All these covers include their boundaries.

The real seed has $\lambda=.86$ in the first two quartic groups and $.90$ in the last three. Each group checks its own true rank concentration, actual omissions, and no-quintic low supports. None infers the intermediate quartic range from the cubic closure.

## Certificate inventory for the quartic covers

Each listed group has five exact standard-library replays. The scripts are standalone; their analytic dependency order is rank, signed entropy, wide gate, terminal phase gate, improved absolute real shelf and final real contradiction.

- $[4,4.60]$: [rank and real comparison](certificates/e5-05-460-rank-and-scalar.py), [signed entropy](certificates/e5-06-460-signed-entropy.py), [wide coarse](certificates/e5-07-460-wide-coarse.py), [terminal coarse](certificates/e5-08-460-terminal-coarse.py), [terminal four-law](certificates/e5-09-460-terminal-four-law.py).
- $[4.60,4.61]$: [rank and real comparison](certificates/e5-10-461-rank-and-scalar.py), [signed entropy](certificates/e5-11-461-signed-entropy.py), [wide coarse](certificates/e5-12-461-wide-coarse.py), [terminal coarse](certificates/e5-13-461-terminal-coarse.py), [terminal four-law](certificates/e5-14-461-terminal-four-law.py).
- $[4.61,4.63]$: [rank and real comparison](certificates/e5-15-463-rank-and-linked-scalar.py), [signed entropy](certificates/e5-16-463-signed-entropy.py), [wide coarse](certificates/e5-17-463-wide-coarse.py), [terminal coarse](certificates/e5-18-463-terminal-coarse.py), [terminal four-law](certificates/e5-19-463-terminal-four-law.py).
- $[4.63,4.64]$: [rank and real comparison](certificates/e5-20-464-rank-and-scalar.py), [signed entropy](certificates/e5-21-464-signed-entropy.py), [wide coarse](certificates/e5-22-464-wide-coarse.py), [terminal coarse](certificates/e5-23-464-terminal-coarse.py), [terminal four-law](certificates/e5-24-464-terminal-four-law.py).
- $[4.64,4.65]$: [rank and real comparison](certificates/e5-25-465-rank-and-trimmed-scalar.py), [signed entropy](certificates/e5-26-465-signed-entropy.py), [wide coarse](certificates/e5-27-465-wide-coarse.py), [terminal coarse](certificates/e5-28-465-terminal-coarse-104975.py), [terminal four-law](certificates/e5-29-465-terminal-four-law-104975.py).

The [four cubic/depth certificates](proof-ranks-and-cubic.md#2-the-cubic-family-at-the-present-cutoff) and these 25 quartic certificates give the 29 standalones for the [top-level replay](README.md#replay).
