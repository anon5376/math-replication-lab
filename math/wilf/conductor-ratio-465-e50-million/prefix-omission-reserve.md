# Clarification: charging omitted rows in the 4.710 and 4.715 phase tally

The conductor endpoints and the cited arithmetic certificates are unchanged. This note makes explicit how the existing six-per-omission reserve covers the extra parent-phase term, without giving an omitted top an actual earlier parent.

The phase-dependent calculation is in [4.710 core](certificates/e5-115-4710-core.py), [4.715 higher core](certificates/e5-122-4715-higher-real-core.py), and [4.715 lower core](certificates/e5-123-4715-real-core.py). The absolute and plain exterior calls do not supply a phase, so the copies of the phase-dependent term in those files are not used in their conclusions. The [real tally](proof-quartic-real.md) defines the actual offset $u$, its three compulsory score slots, and the nonquintic omission allowance $\alpha$.

## One reserve for the base slots and the remaining bonus

Write $f(u)=1+\cos(2\pi(u-\kappa))$ for the chosen score centre $\kappa$. On prefix bin $i$, let $L_i$ denote the computed lower bonus for an existing row with no earlier parent, and $R_i$ the nonnegative return assigned to an existing row with an actual earlier parent. The pooled deduction pays $(L_i-R_i)_+$ for each exceptional row. It may also be used for a missing row, but that row pays the remaining $\min(L_i,R_i)$ from the existing $6\alpha$ reserve. Indeed
$$
L_i=(L_i-R_i)_++\min(L_i,R_i),
$$
regardless of which of $L_i,R_i$ is larger. The mesh adjustment rounds the available row mass down and the deductions up. The deduction can use the combined allowance for true earlier rows plus omitted rows, because it maximizes the same nonnegative loss coefficients over that combined budget. Every row in this bonus prefix has $u\le .130<5-Q$, so its top is below $5m$ and cannot have a quintic or longer factorization. Thus missing rows there use the nonquintic allowance $\alpha$. The larger $\eta$ allowed in the 4.710 pooled deduction is only a conservative extra debit.

It remains to verify the **joint** cost of the ordinary base slots and the remaining bonus on a missing row does not exceed six. Outside the bonus prefix there is no remaining bonus and the original base-slot bound applies. Inside, if at most two base slots are present, their cost is at most four and $R_i\le 2\cdot5.15/16$ by its definition. Their sum is strictly below six.

If all three base slots are present, $u\le (D_h-2z_l)/3$, where $D_h$ is the upper duration and $z_l$ the lower marked offset on the cell. The cited covers have $D_h\le .715$, $z_l\ge .300$, and $\kappa\in[.105,.240]$, so $h=\kappa-u\in[1/15,.240]$. In this bin the upper compulsory count $k_1$ is three. The lower count $k_0$ is at most three, and the box clips $z_l\ge D_l/3$, so $3z_h\ge D_l\ge D_l-3b_i$, with $b_i$ the upper bin offset. Therefore $k=3$ is a permissible candidate in the minimum defining $L_i$; it need not be the true count. Its additive $k-k_1$ is zero.

The phase upper endpoint supplied to the prefix score is at least $-.566$ in the cited calls. Indeed, the fixed negative cut $-.65$ is outside the raw phase bands (even the largest low-modulus band is $.648$ in absolute value), every appended matching cut has magnitude at most $.566$, and the negative hull endpoint is used only as the leftmost sentinel, not as an upper endpoint. With $P_L=333/106<\pi$, the existing phase-centre formula thus gives
$$
D_l-3b_i-3v_*\le 3h+.07401,
\qquad
\frac{.715}{4}-\frac38+\frac{3\cdot.566}{2P_L}
=\frac{32857}{444000}<.07401.
$$
The per-bin outward score floor is at most the true $f(u)$ on this row. Dropping the nonnegative uniform ordinary debit in this candidate, and using $5.15$ as an upper bound for both coefficients, yields
$$
3f(u)+\min(L_i,R_i)
\le (1+\cos(2\pi h))
 \left(3+5.15\min\left\{\tfrac{1}{16},\tfrac{(3h+.07401)^2}{3}\right\}\right)
<5.99.
$$
The last inequality is an outward rational check on 512 closed intervals: the cosine factor is bounded at the left endpoint and the increasing clipped quadratic at the right endpoint. It is not point sampling. Therefore the base slots plus the unpaid return on each missing row cost at most six, and the existing $6\alpha$ term supplies the full charge once.

The standalone checker below also audits the literal phase and centre data from the three cited source files. Run from the conductor theorem’s directory:

```sh
python3 -I -B verify-prefix-omission-reserve.py \
  certificates/e5-115-4710-core.py \
  certificates/e5-122-4715-higher-real-core.py \
  certificates/e5-123-4715-real-core.py
```
