# Wilf's inequality through 4.725 times the multiplicity at embedding dimension 50,000,000

**Theorem.** A numerical semigroup with embedding dimension $e\ge50{,}000{,}000$, multiplicity $m$, and conductor $c\le189m/40$ satisfies $e|S\cap[0,c)|\ge c$.

The [previous 4.720 bound](addendum-4720.md) deals with $c\le118m/25$. The [rank split and cubic cases](proof-ranks-and-cubic.md) apply through $c/m\le4.82$. Only the genuine intermediate quartic case $e^{7/2}<m\le e^{9/2}$, $4.720\le Q=c/m\le4.725$, is new. In particular, its proof does not assume the cubic multiplicity bound.

## Finite rank and absolute estimate

Use the actual squarefree quartic top family $F$, its genuine three-shadow, and the [real shelf construction](proof-quartic-real.md). Put $d=e-1$, $D=Q-4$, $\rho=24|F|/d^4$, $t=d|\partial F|/(4|F|)$, $\nu=e|S\cap[0,c)|/m$, and retain the real seed $D/3\le z\le D$. The genuine omitted fraction is bounded by $\eta$ and the nonquintic allowance by $\alpha=(6Q+100)/50{,}000{,}000$.

The [rank arithmetic](certificates/q725-rank.py) starts from the raw omission $.001620$. The first actual fifth recharge and the same-grid ray comparison give $\eta\le.000353$ and $\rho<.884$, before using the inherited [signed entropy](certificates/e5-97-4700-signed-two-bin-entropy.py) and [terminal](certificates/e5-100-4700-bootstrap-terminal-fine.py) [checks](certificates/e5-103-4700-reloaded-terminal-fine.py). Independent exact rays handle both terminal comparisons on $\rho\ge.875$. The next reload obtains $1.05035<t<1.082767$, $\eta\le.000190$, and the unweighted $\nu>4.533$. The [absolute weighted check](certificates/q725-absolute.py) uses only these pre-feedback inputs and yields $\nu>4.687$. Only then repeat the fifth recharge:
$$
.7456<\rho<.881,\qquad 1.05035<t<1.080600,\qquad \eta\le.000170.
$$
The rung with omitted quintic fraction $\beta$ pays height $H_5\ge100\beta$ on that same fraction.

## Matched height and real payment

On $Q_l\le Q\le Q_h$ keep the same actual $\nu$ in the forward-plus-linked cost and the height. Under the counterexample hypothesis $\nu\le Q_h$. For actual even amplitude $x=|\mu_2|$ and a short return $0\le\delta\le.05$, the height slope in $\nu$ is $1+x-\delta\ge.95$. The selected real forward-plus-linked charge at $\nu$ is at most the charge at $Q_h$, plus $.72(Q_h-\nu)+32/10^{13}$. The uniform inverse-cube cap derivatives use $\nu>4.687$, shelf $S\le3.30$, and denominators above $1/27$ on the potentially active cumulative branches. The exact coefficient inequalities are in the [paired-core kernel](certificates/q725-low-core.py). The surplus absorbs the complete cost sensitivity, allowing the same endpoint $Q_h$ on both sides, with the displayed mesh debit. An absolute comparison that establishes a new lower $\nu$ does not use this substitution.

For the extra prefix choose $U\le.232<\min(D_l/3,z_l,5-Q_h)$ and retain the two cumulative earlier-or-missing capacities at $U/2,U$, with true row geometry. A live normalized hinge $[xL-k\delta]_+/(1+x)$ has slope at most $(1+4\delta)/(1+x)^2$. The total weighted length is at most $2U$. At $x\ge.532$ the bonus is therefore increasing and $.238$-Lipschitz. The quintic-paid height slope in $x$ is at least $4.720-4(1.080600)-100(.000170)=.380600$. Thus the same outward even amplitude can be used for both terms. No quintic row enters the extra prefix. A missing row has no earlier return: debit that possible extra return separately by $\alpha$ times its proved maximum, in addition to the baseline $6\alpha$.

## Physical signs and exact coverage

Use the same positive rejected B/C measures throughout the aligned Fourier comparisons. At a ceiling $T\ge t$ the failed-prefix mass is thinned to $1-\rho T$; its omitted product is transferred to the remaining rejection, of mass $\rho(T-1)$. The single common even deficit is $x d_B+d_C$. The physical parent share $P$ used in the positive phase tests is the same earlier population as in the real payment. For example, the exact diagonal $P+2\psi\ge1.180$ or $1.175$ applies only on its specified density, depth, phase and amplitude range; on the complementary side the same $P$ is upper bounded. Negative third-coordinate parent comparisons keep the actual physical labels. Pure Fourier comparisons may conjugate the whole law at once, but then cannot retain a one-sided physical unused-label charge.

The [replay manifest](certificates/q725-replay.json) gives the exact invocations, source hashes, and closed seams. The phase-free exterior covers $\rho\le.815$, $z\le.300$, the high exterior pieces, and $[.875,.881]$ for the full possible $z$. Separate checks cover $[.815,.856]\times[.300,.315]$ and $[.825,.856]\times[.375,.425]$. The low core covers $[.815,.875]\times[.315,.375]$. The right exterior meets it at both offset endpoints. Together these sets cover $.7456\le\rho\le.881$ and $D/3\le z\le D$, including boundary values. Every accepted interval comparison is rational. Floating-point centre proposals only affect the order or subdivision of tests.

This is a bound for the stated embedding dimensions and conductor interval, not a proof of the general Wilf conjecture.
