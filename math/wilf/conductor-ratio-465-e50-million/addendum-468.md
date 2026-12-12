# Addendum: the 4.68m bound at the same embedding dimension

Together with the [4.675m extension](addendum-4675.md), this establishes the following for every multiplicity:
$$
 e\ge 50{,}000{,}000,\qquad c\le \frac{117}{25}m
 \quad\Longrightarrow\quad en\ge c .
$$
Only the true intermediate quartic case on the new closed interval $4.675\le Q=c/m\le4.68$ needs additional work. Below that seam use the [4.675m extension](addendum-4675.md); on the same new interval the [rank reductions and cubic comparisons](proof-ranks-and-cubic.md) still cover all other multiplicities. Here the actual quartic family, omitted grid, shifted shelves, strict plus later anchor, and matched-density comparison are exactly those in the [base](proof-quartic-real.md) and [4.675m extension](addendum-4675.md).

## 1. Independent inputs on the actual new strip

Retain the single order seed $\lambda=.69$, the actual quartic omission $\eta=.001490$, and the nonquintic bound $\alpha=(6\cdot4.68+100)/e$. Use relative odd error $.001811$, absolute odd/even errors $.001585/.001307$ on $\rho\ge .875$, and the true relative even $\eta/(1-\eta)+\mathrm{mesh}$ on the live low-density bands. The four distinct literal shelves give the weak $t<1.07755$ and $\rho>.753$. The wide coarse check gives $\rho<.883$ and permits the independent weak absolute floor $\nu>4.48$. The signed whole-grid entropy gives $G_4=251/250$. The terminal phase checks test all 72 actual harmonic/orientation rows, with strict margin above $.00006926$, and give $t>1.05005$. None of these phase premises use the strengthened real core result.

The independent absolute comparison gives $\nu>4.645$ over the whole new strip. The ordinary real density checks then close $\rho\notin[.834,.840]$ for all actual $z$, and the real marked exterior closes $z\notin[.329,.360]$ for all remaining densities. The core absolute comparison gives $\nu>4.670$ on the single closed box
$$
  [4.675,4.68]\times[.329,.360]\times[.834,.840]
  \quad\text{in }(Q,z,\rho).
$$
It uses only the previously known $\nu>4.645$ in its forward shelves. This sharper lower absolute floor is used only in the core.

## 2. True rejected profiles and the physical direction

Use the physical letter phase $X=\exp(i\pi(y-a))$ with $a=(D+1/2)/4$, $D=Q-4$, and $\mu_j=\mathbb E X^j$. The first raw disk gives $|\mu_1|>.77$ and an angular distance below $.09$ from a fourth-root axis. The real accepted excesses satisfy $\sum_i y_i=D+u$. At least two are at most $(D+u)/3$, and the largest lies in $[(D+u)/4,D+u]$; the other three are at most $(D+u)/2$. Thus the same accepted grid gives the lower real and lower sine projections that exclude the negative real and negative imaginary first roots. The upper sine projection follows from $\sin(\pi x)\le\pi x+(\pi a)^3/6$ for $x\ge-a$ and the accepted mean of $y-a$ being at most $\eta/[8(1-\eta)]$. For the lower sine projection, use the smaller value of the sine at the endpoints of the largest-letter interval; its two negative parts integrate to $4(\cos(\pi/8)-1)/\pi$ and at least $(\cos(.385\pi)-1)/\pi$. Each other sine is at least $-\sin(\pi a)$. Apply the same omitted-grid correction and rejected mass. This excludes the positive imaginary root as well; the verifier checks the outward constants. The first disk and $|\mu_2-\mu_1^2|\le1-|\mu_1|^2$ now give $\Re\mu_1>.784$, $|\Im\mu_1|<.069$, and $|\arg\mu_2|<.815$ if $|\mu_2|\ge.577$.

Let $S$ be the true prior set $y\le s_{2,\max}$ in a tested core box. It is contained in $y\le .117$. The true earlier Type-2 completion window at parent $v$ is $J_2(v)=[(D+2v)/3,v+s_2]$. If $\Pr(S)\ge .17$ and some such actual window has mass at least $.5225$, then $\arg\mu_2>0$. To prove this, fix the actual earlier parent and write $H=J_2(v)$. For the first twelve $v$ ranges, the product event $H^4$ is wholly rejected: $\sum_i y_i>D+1$. The event with exactly three $H$ and one $S$ is disjoint from it. Its genuine accepted offset interval gives a cap on its accepted mass. Thus both events furnish positive disjoint submeasures of the one actual rejected measure, of respective masses $.5225^4$ and at least the positive part of $4(.5225)^3(.17)$ less the actual accepted mass cap. Each submeasure's projected second harmonic lies in the disk obtained from its real arc and mass. Use the disk with only the first submeasure, and the disk with both submeasures, on the same $\mu_2^4$.

For each potentially surviving angle cell in $[-.815,0]$, a rational linear combination of the primitive second projection with the physical first real and sine projections has a valid upper over the actual two support windows and over the full circle. Taking the weighted upper at the two stated mass floors bounds $|\mu_2|$ strictly below $.577$. For $v\ge .385$ this last one-letter comparison alone excludes the **nonpositive-angle case**; no assertion about the positive-angle case there is needed.

## 3. Four exhaustive real cases

At real score center $\kappa=.125$, let $f(u)=1+\cos(2\pi(u-\kappa))$. Count the actual mandatory slots only at $u<z$. In the positive-direction case, a genuine ordinary tall parent $0<v\le z$ has ambient score $1+\Re(\mu_2 e^{2\pi i(a-v-\kappa)})$. Its phase loss against $1+|\mu_2|$, together with the contribution of the same excluded short prior when $v>.117$, is uniformly above $.014$. Indeed $y\in S$ cannot extend this parent to a counted top when $y<v$; charge at least $.17\inf_{[-v,0]} f$ if $v>.117$. The exact 360-bin comparison treats this actual window and the angular misalignment together. It yields the tall-capacity upper
$$
 (1+|\mu_2|-.014)\,sg+.014\gamma .
$$
The same $.014$ is not subtracted from any earlier parent, whose own unused capacity is already charged separately. At another center keep the ordinary bound.

Use the following actual exhaustive cases on the closed core, with $S$ as above.

| Case | True real comparison | Exact visited nodes |
|---|---|---:|
| $|\mu_2|\le.577$ | Take the better of the ordinary matched-density upper and the direct $1.577$ multiplier at the lower $t$ allowed by that true density band. | 885 |
| $|\mu_2|>.577$, $\Pr(S)<.17$ | Each Type-2 earlier parent retains three distinct labels in $S$. Hence its total normalized earlier-parent mass is at most $\min(\gamma,4(.17)^3/\rho_{\min})$. Retain the two mandatory slots, or use the independent ordinary three-slot comparison. | 35 |
| $|\mu_2|>.577$, $\Pr(S)\ge.17$, every actual $J_2(v)$ has mass $<.5225$ | Use the same two-slot comparison with the actual cap $.5225$ on each true completing prior, and its own unused-capacity credit. | 631 |
| $|\mu_2|>.577$, $\Pr(S)\ge.17$, some actual $J_2(v)$ has mass $\ge.5225$ | Use the physical direction and the ordinary-parent $.014$ loss just proved. | 205 |

In the small-short case, if $d$ is the primitive count and $\sigma=N_4/m$, then
$d\binom{d\Pr(S)}3/m\le 4\sigma\Pr(S)^3/\rho\le4\Pr(S)^3/\rho$, since $\rho=24N_4/d^4$. This is a count of the actual retained parents, not a separate relaxed moment. The two-slot candidates are proved as complete comparisons by dropping the third lower mandatory integral before charging their two slots. The previously verified full-slot candidate can be used instead. No Type-3 restriction is assumed in the two-slot candidates.

The true derivative comparison with the ordinary-parent credit uses the lower factor $1.5-.014$ on the shadow branch; the additive $.014\gamma$ is independent of live $t,\rho$. Each real verification routine covers its whole consecutive closed density bands and bisects only real $Q,z$ boxes with checked outward scores. Equality at the even cap, the short cap, the completing-prior cap, or a band seam is covered by the indicated weak inequalities and strictly positive final comparison. The smallest strict core margin exceeds $.0000012679$.

## 4. Added exact sources

In replay order: [50](certificates/e5-50-468-rank-and-absolute.py), [51](certificates/e5-51-468-signed-entropy.py), [52](certificates/e5-52-468-wide-coarse.py), [53](certificates/e5-53-468-terminal-coarse.py), [54](certificates/e5-54-468-terminal-four-law.py), [55](certificates/e5-55-468-density-exterior.py), [56](certificates/e5-56-468-marked-exterior.py), [57](certificates/e5-57-468-local-absolute.py), [58](certificates/e5-58-468-signed-parent-direction.py), [59](certificates/e5-59-468-four-core-cases.py).

```sh
for cert in certificates/e5-5[0-9]-468-*.py; do
    python3 -I -B "$cert" || exit 1
done
```

Additional source SHA-256, in the same order:

```text
b0a7c8fd85fdd2cb1892b9f1a119b44710f5857a498f9895529ecfde93858fdf  certificates/e5-50-468-rank-and-absolute.py
2b41c1b0e4f90183e7e4cf75801ca8cf67e16781727600e30673702b4a001892  certificates/e5-51-468-signed-entropy.py
a237b07214ca36ce472875ebd6af9a332ccdf69c9579004b57b3a2303e2e6418  certificates/e5-52-468-wide-coarse.py
8b443ce2174c48a5ea2ef5f5749b08632c3f038e83830dcca198e8b90358764a  certificates/e5-53-468-terminal-coarse.py
392ea24ce782e7f7f41dad5701180a2dff7f732ec6c4cac3bd4405347e43ee3b  certificates/e5-54-468-terminal-four-law.py
d1bfd715d84e44cb768ef6637b9af68d2323c5bb001653d55736f041f07dcde6  certificates/e5-55-468-density-exterior.py
a13d947fa6c5740a8b054438714937806ac6a2cf7d6d65c768501a2424e3d93d  certificates/e5-56-468-marked-exterior.py
7a44741e1ec9c11df1b602cd63b0828270fa8bbc825521f83a4ec4898ccb755e  certificates/e5-57-468-local-absolute.py
3f1b39dd714c753b2a83949a8841a6169a6d06fd7fa4a118774cb286727b42af  certificates/e5-58-468-signed-parent-direction.py
9eec7f0dd46a31386dff0b86578e5a15627ce2b58e87f1a25f9a5757e58a9e1f  certificates/e5-59-468-four-core-cases.py
```
