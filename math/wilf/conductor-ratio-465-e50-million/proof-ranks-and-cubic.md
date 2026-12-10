# Actual ranks and cubic closure

This chapter supplies the reductions that precede the [real quartic argument](proof-quartic-real.md).

## 1. Canonical words and the exact rank split

Write $Q=c/m$, $\nu=en/m$ and $d=e-1$, and suppose $\nu<Q$. The [all-conductor polynomial binomial bound](https://github.com/anon5376/math-replication-lab/blob/4d0d686f8750f7976e07ab513093a7f746a3b653/math/wilf/STRONGER_CUBIC_BOUND.md) applies for $e\ge524{,}288$ and $m\le\binom{(6e-1)/7}{3}$. The latter exceeds $e^3/15$ here: after division by $e^3$, the three factors in the numerator are at least $6-15/(50{,}000{,}000)$, and their cube divided by $6\cdot7^3$ is greater than $1/15$. Hence assume $m>e^3/15$.

Use the [canonical-word construction](../conductor-ratio-482-e11/proof-rank.md#1-the-actual-apéry-words). Every divisor of a canonical Apéry word is canonical. Distinct canonical words have distinct residues. Tops are actual Apéry values in the $m$-point grid $[c,c+m)$, not all formal sums of that weight. At $Q\le4.82$ a top has degree at most five. Denote by $N_j$ the actual squarefree degree-$j$ top count, and by $\partial F_j$ the genuine immediate shadow. The shadows are low Apéry elements, disjoint across degrees; use $d|\partial F_j|\ge j N_j$ and the continuous Kruskal–Katona estimate from the same construction.

If $m>e^{9/2}$, squarefree degrees at most four contribute at most $e^4$ grid rows, and the low/repeated rows contribute at most $6n$. Thus $N_5/m\ge1-6Q/e-e^{-1/2}$, and its one shadow alone costs $5N_5/m>Q$. This is impossible even for $Q\le4.82$ at the present $e$. For the remaining ranks use:
- $e^3/15<m\le e^{7/2}$: an actual cubic family, treated below.
- $e^{7/2}<m\le e^{9/2}$: an actual quartic family, with a direct depth-four check at $Q\le4$ and the separate real quartic proof for $Q>4$.

For rank $j$, put $s=N_j/m$, $\rho=j!N_j/d^j$ and $t=d|\partial F_j|/(jN_j)$. Here $s$ is a grid fraction, $\rho$ is the actual ordered acceptance probability, and $t$ is the shadow ratio. In the cubic argument $r=6m/e^3$ instead denotes a scale, and $\rho=r(e/d)^3s$. These quantities are not identified.

## 2. The cubic family at the present cutoff

The actual cubic proof closes this multiplicity regime through $Q\le4.82$. Use the real three-label phase and clipped/regular construction in [the cubic companion](../conductor-ratio-482-e11/proof-cubic.md), with the following numerical and incidence replacements.

The initial omitted cubic fraction is below $.219260$. Then $N_3\le e^3/6$ gives $m/e^3<1/[6(1-.219260)]$. Charge the actual fourth and fifth shadows against the remaining low budget before forming the regular band. The outward bounds for these two omissions are convex powers $4/3$ and $5/4$ of $Q-3(1-.219260)$, so their secant between $4$ and $4.82$ is valid throughout. Signed common-grid entropy at the actual omission $.002605$ and parameter $.0188$ proves the stronger shadow factor $G_3=7547/7500$. The one common positive rejection-law probe excludes $r\ge.9125$ at its verified additional error $.0049$, in both cubic root orientations. Then the actual base height $k'=3G_3r^{-1/3}$ is greater than $3.11233$.

For the regular real strip construct the actual order seed using the full earlier count $\gamma$. After the high class of true primitive labels has been defined, each earlier actual pair can complete to a top only by one of its high labels: its complementary weight exceeds $c-T_0$, where the real seed obeys $T_0/m\le t_s+\ell$ in the companion notation. If the prior high mass is $p$, its later earlier-pair loss is therefore at most $p\gamma$, not $\gamma$; the all-cheap term retains its own genuine sumset count. The seed does not use $p$ before it is defined. The checked regular secant and clipped tangent close the band using these linked actual quantities. For both cubic seed constructions,
$$
 L=\lceil\lambda n e^{-1/3}\rceil
 <3(1-\eta)m/e\le|\partial F_3|.
$$
The inequality follows from $\nu<Q$, the checked numerical seed constants, and the true shadow. It gives $T_0<c$; the index also exceeds the maximum rank-one count, giving $T_0\ge2m$.

At $Q\le4$ no quintic top exists. The separate cubic reload has omitted fraction less than $.0005663$; the initial compulsory tall interval $u<(Q-3)/2$ forces $Q>3.21$ in a possible failure. In each real conductor subband use its one genuine seed, with $T_0<3m$ from the initial good-label occurrence and pair averaging, and at least $(1-.0001)L$ rank-two bases. Counting true low parents below $3m$ gives the literal shelf upper bound
$$
 \frac{e}{m}|S\cap[3m,c)|
 \le S_3=Q-3(4-Q)-\min(Q-3,1/2)+4d_G ,
$$
where $d_G$ is the verified omitted cubic fraction. Indeed all three true parents lie below $3m$ at $u<4-Q$. There is at least one until $u<\min(1,4.5-Q)$, since otherwise the three actual marks, each at most $Q-3$, contradict their sum $Q-2u$. Use at most $d$ extensions per parent, with the omitted grid term accounted on those incidences. Each rank-two seed base plus an original cheap label lies literally in $[3m,c)$, so the genuine all-cheap count fraction satisfies
$$
 \chi\le\min\left\{
 \frac{Qe^{-1/3}}{\lambda^2}, \frac{S_3^3e^{-1/3}}{\lambda^2(1-.0001)^2\nu^2}\right\}.
$$
With the independently certified rational base $k=3.11233$, use the actual lower bound $\nu\ge(1-d_G)k+(Q-3)/2-d_G$ before the sharper forward check. The linked-color test keeps the real upper cutoff and actual no-high and earlier events, and eliminates the entire remaining cubic band. In a probability-to-grid comparison the factor $(d/e)^3$ is at most one, so a true prior triple probability divided by $r$ is an upper bound in $m$ normalization.

Finally, for the intermediate multiplicity range when $Q\le4$, the actual no-quintic quartic omission is at most $20/e+e^{-1/2}$. Its acceptance density exceeds the direct first/even contradiction threshold in the same real-depth verifier. This closes the depth-four seam **also in the quartic multiplicity range**. It is not inferred from a cubic result.

The four exact cubic/depth replays are [actual cubic phase](certificates/e5-01-cubic-positive-phase.py), [signed cubic entropy](certificates/e5-02-cubic-signed-entropy.py), [regular, clipped, and quartic depth gate](certificates/e5-03-cubic-regular-and-clipped.py), and [literal cubic shelf and linked colors](certificates/e5-04-cubic-literal-3m-shelf.py).
