# Aspect-free signed removal packing for four generators

**Theorem.** Let $S$ have multiplicity $m$, embedding dimension $e=4$, conductor $c$, largest minimal generator $a_{\max}$, and $H=c+m-1$. If
$$
 H\ge10^8a_{\max},
$$
then $S$ satisfies Wilf. There is no maximum/minimum generator ratio condition and no hypothesis that the minimum normalized nonmultiplicity generator is large. This is a restricted four-generator theorem, not an unconditional proof at $e=4$.

Assume $W<0$, use $H_0=H/m$, $\gamma_i=a_i/m$, $d=3$, and let $D$ be the genuine additive-lex Apéry section. Use the [physical fibre Gibbs comparison](physical-fibre.md) with the normalized physical simplex $Y=(Y_1,Y_2,Y_3,Y_0)$, where $Y_i=\gamma_i x_i/H_0$ and $Y_0=1-\sum_{i=1}^3Y_i$ is physical slack. For any Euclidean Lipschitz test $f$,
$$
 |\mathbb E_D f-\mathbb E_{\rm simplex} f|
 \le 18\sqrt2\,\operatorname{Lip}(f)(\alpha+.5)/H_0,\qquad
 \alpha=\tfrac13\sum_i\gamma_i .
 \tag{1}
$$
It uses the exact fibre-head identity and true stationary fibre resampling. The original actual integer mark is still $\Psi<1.5$.

## 1. Directional alignment that needs no aspect bound

For a finite list of removal types $v$ (at most one per support), let its weight be $b(v)=w(v)/m$. In each insertion path place the heaviest supported occurrence last, and write $\Gamma(v)=\max_{i:v_i>0}\gamma_i$. A directed collision from a true feature $(x,v)$ to the other feature's removal type $v'$ fails at some true parent $y$ before the last insertion. The still uninserted part therefore includes $\Gamma(v')$, irrespective of which earlier insertion fails. Consequently
$$
 (H-w(y))/m \ge b(v)-b(v')+\Gamma(v').
 \tag{2}
$$
This is a **directional** constraint and does not require the difference of the two normalized block weights to be small compared with the cheapest generator.

In particular fix all but the heaviest supported coordinate of each type, and take that last coordinate by **ceiling** the remaining available target weight divided by its generator. The block has $b(v)\ge M$, and its overshoot $b(v)-M$ lies in $[0,\Gamma(v))$. Vary $M$ on an interval of length $L=\lfloor\min_i\gamma_i\rfloor$. For each type, the bad set where its overshoot exceeds $\Gamma(v)-\tau$ has measure at most $\tau$: the remainder period is $\Gamma(v)\ge L$, so reduction modulo that period is injective on the target window up to endpoints. With six types take $\tau=4L/25$, so their bad sets have total measure at most $24L/25<L$. At a common good target, (2) gives $t_y\ge\lfloor4L/25\rfloor$ for either missing orientation, with no bound on the block-weight spread or on the max/min generator ratio.

The marked charge remains exact under this insertion order. Given the true blocked prefix $y$, insertion direction $j$, the two removal types and the number $s$ already inserted in $j$, the source feature is recovered. The other feature is then recovered by its residue. Earlier inserted coordinates are determined by the fixed order, and $s\le y_j$. Of the six singleton/pair types, at most three contain any blocked label, and the source type differs from the target type. Hence the total charged count is at most $15m\Psi/t_0$, where $t_0$ is the common coheight lower. The usual Jensen count is at least $m S(S-1)/2$ for $S$ the actual feature expectation. With $L\ge7000$ this ceiling method already suffices at the theorem's conductor premise, using the same six-feature statistics as below but without a slack cutoff. The next argument needs neither this minimum height nor exact ceiling alignment.

## 2. Deep actual sources absorb all floor mismatches

Use six types, the three singleton and three pair supports. For a singleton, floor $.27 H_0/\gamma_i$; for a pair floor $.135 H_0/\gamma_i$ independently on both components. No attempt is made to equalize integer weights exactly. They are all positive by $H\ge10^8 a_{\max}$. All normalized total weights lie between $.27H_0-2\gamma_{\max}$ and $.27H_0$, where $\gamma_{\max}=a_{\max}/m$.

Count a feature only when its true source word satisfies $H-w(x)\ge H/2000$ and, on every supported coordinate, $v_i\le x_i<2v_i$. Its signed word $x-2v$ has negative support exactly that of $v$, so uniquely specifies the type and true word. Two different features colliding in residue still have distinct crossed heads at the same residue; at least one is missing. Delete the chosen source block from that deep true source, then insert the other block in any fixed coordinate order until a first failure. Its genuine charge has
$$
 t_y\ge t_0
 :=\left\lfloor \frac{H}{2000m}-2\frac{a_{\max}}m\right\rfloor
 \ge49998.
 \tag{3}
$$
Indeed the initial true source slack loses at most the difference of the two COMPLETE block weights even before counting any residual uninserted occurrences. The exact first-failure capacity from the previous multiaxis lemma is at most $36m\Psi/t_0$ (the factor 15 also works, but is not needed).

To lower the feature count, use the same trapezoid/product test from the physical fibre four-generator criterion: for each supported normalized coordinate, base $[\beta_i,2\beta_i]$, plateau $[1.005\beta_i,1.995\beta_i]$, endpoint values zero, where $\beta_i=v_i\gamma_i/H_0$. Sum the three singleton and three pair products. Singleton and pair fractions lie respectively within $[.2698,.2702]$ and $[.1348,.1352]$, since every physical floor error is at most $10^{-8}H_0$. Exact continuous simplex joint tails give lower probabilities
$$
 P_1\ge .7283^3-.4620^3,\qquad P_2\ge .7280^3-2(.5958)^3+.4604^3 .
$$
The full simplex test sum is greater than $1.0443$. To count only genuinely deep sources, multiply it by a ramp in $Y_0$ equal to zero up to $1/2000$, one from $1/1000$ upward, and linear between. On the comparison simplex $\Pr(Y_0<1/1000)=1-(1-.001)^3\le .003$, and the test sum is at most six. Therefore the new comparison expectation is greater than $1.0263$.

The Euclidean Lipschitz constant of the old test is at most 7712, and the slack ramp pays at most $6\cdot2000$, so the new test has constant at most 19712. Also $(\alpha+.5)/H_0\le1.5\,a_{\max}/H$, using $\gamma_{\max}\ge1$. Equation (1) thus gives error less than $.00754$. The actual test, bounded above by the number of admitted features, proves $S>1.018$. But the literal first-failure charge gives
$$
 \tfrac12S(S-1)\le36\Psi/t_0<54/49998,
$$
in contradiction to $S>1.018$. This proves the theorem.

## 3. Scope: a genuine continuous limitation when one removal quantum is large

The theorem needs every generator small relative to $H$, not a relation between the generators. The following **continuous weighted-simplex control**, not a genuine Apéry section, explains why a rough extension that uses only matched total removal weights and one type per support does not automatically cover a generator with size at least $.4H$.

For normalized matched total removal amount $\rho$ and support size $k$, the uniform three-dimensional simplex feature probability is the volume where each specified coordinate lies between its removal fraction and twice that fraction. If a $\ge.4H$ generator must be used in an action then $\rho\ge.4$. At $\rho\ge.4$ the best singleton probability is at most $.6^3-.2^3=.208$. For a pair the probability is
$$
 (1-\rho)^3-(1-\rho-u)_+^3-(1-\rho-v)_+^3+(1-2\rho)_+^3,
 \qquad u+v=\rho ,
$$
maximized at $u=v$ by convexity. Its maximum over $\rho\ge.4$ is $8/81$ (at $4/9$); for $\rho\ge.5$ it is decreasing. The triple probability is at most $\min(2\rho^3/9,(1-\rho)^3)<.055$, using the independent box volume and the total lower tail, and splitting at $5/8$. Thus even allowing all seven supports gives at most $3(.208)+3(8/81)+.055<1$. If the large generator is omitted from all actions, the remaining two singleton and one pair supports give at most $2(.30)+8/81<1$: the maximized singleton probability is below $.30$ over all $\rho$. These are actual simplex-volume bounds under the stated matched-total restriction. They do not rule out the directional ceiling scheme with unequal costs, or an actual discrete model when a generator has a large quantum. In particular they are not a numerical-semigroup counterexample.

## Exact replay

`node check_aspect_free_e4.js`
