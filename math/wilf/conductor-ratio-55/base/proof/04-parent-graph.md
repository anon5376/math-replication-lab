# 4. Typed parent graph and exact closed cover

Use the actual quartic family, good tops, and constants from
[Step 3](03-quartic.md). Let $p$ be the fraction of high axes
and $U=p_U$ the fraction of upper axes. The three colors, low (outside
upper), middle (upper but not high), and high, have fractions
$(1-U,U-p,p)$. Good quartets have at least one high and at least
two upper axes. Work on closed parameter boxes in $(D,k,a,p,U)$,
where $D=Q-4$, $a=\theta/D$, and $p\le U$.

## 1. Sound box contraction

On a box let $D_l,D_h$ and $k_l,k_h$ be the endpoints, and
write $R_h=(k_h/4)^4$ and $S_h=1-(L(k_l)-4)/D_h$.
The affine parent floor $L$ is chosen on one of the two root
$k$-branches of Step 3. In particular
$1-(L(k)-4)/D>0$ across the whole domain.
The high baseline $w=\max(1/3,a)$ and the upper baseline
$w+(1-a)/3\ge5/9$ give lower bounds on $p,U$ using
$S_h$ and the certified $10^{-6}$ error. Enforce $p\le U$.
A type's ambient binomial factor is bounded by the mode
at the relevant fraction $j/4$ clamped to its interval;
subtract only lower bounds for the excluded subpatterns.
For the joint capacity one can take the smaller of the direct
product bound and $(16/9)p(1-p)^3$ bounded at the lower $p$
endpoint, since $(U-p)(1-U)^2$ is maximized at $(1+2p)/3$
and the resulting expression decreases for $p\ge1/4$.
Both support inequalities of Step 3 are retained. In particular,
if $C=(1-p_l^4)R_h+10^{-6}<1$, then
$a\le(1+C/D_l)/4$ by the early non-four-high count.

For an outward nonnegative bound $C_*$ on a capacity factor and
a frequency upper $p_*$ (possibly $p+U$), the coupled budget is
bounded by
$$
 p_*+\frac{\max_{k\in\{k_l,k_h\}}
           \big[(k/4)^4C_*-(L(k)-4)p_*\big]}{D_*}+10^{-6}.
$$
Here $D_*=D_l$ if the numerator is nonnegative and $D_h$ otherwise.
Indeed the bracket is convex in $k$, and replacing the frequency
by its upper bound uses the nonnegative height coefficient. The
same rational test bounds every high, upper and joint capacity.
On the three pieces of $a$ divided by $1/3$ and $1/2$, the
required profiles are affine. Intersect all half-lines exactly and
retain the closed hull of the surviving pieces. Using a hull may
admit extra points, never removes a feasible point. The code can
reject a box only when a necessary test fails or the intersection
is empty.

## 2. True parent deficits

For each actual triple parent $B$ of the original $F$, of weight $w_B$,
define one fixed deficit
$$
 b_B=\frac{c-m-w_B}{mD}.
$$
For any of its good children, of offset $u$, put
$\xi=u/D$ and $Y_i=(a_i/m-1)/D$ for the axis added to $B$.
Then $b_B=Y_i-\xi$ and the child's four normalized excesses sum
to $1+\xi$. This is an identity for each edge, not just a moment
bound. Short means $b_B\le0$ and tall means $b_B>0$. Since
$3m<w_B<c$, we have $-1/D<b_B<1$. Use the three true pools
$$
 [\min(-1,-1/D_l),0],\quad (0,1/8],\quad (1/8,1].
$$
The wider short pool is required when $D_l<1$; above five it
coincides with $[-1,0]$. Each parent is assigned once, even when
used on many edges or only by tops outside the good family. For
geometric tests close the bin endpoints outward, but keep the
actual height cost (short costs one, tall costs two) in the
counting rows. A zero deficit belongs to the actual short pool.

The exact outward color windows come from
$$
 [0,(1-a)/3],\quad [(1-a)/3-\ell/D,a],\quad
 [a-\ell/D,a+\xi].
$$
On a box widen the endpoints using the extrema of $a$ and the
largest lower-bound error $\ell/D_l$, clipping lower bounds
at zero. Assigning an axis to deficit interval
$[\beta_-,\beta_+]$ intersects its color interval with
$[\xi+\beta_-,\xi+\beta_+]$. A full motif specifies each color
count in a good quartet and the number of its axes in each
deficit pool. For each color/pool the lower and upper cost
limits are the max and min of two affine functions. Cut first
at all affine crossings, and then at the crossings of the
motif's minimum and maximum total costs with $1+\xi$.
The midpoint of an exact rational affine segment only identifies
the active affine expressions; it is not a sampled feasibility
test. Availability of a motif throughout each final open cell
is decided by the resulting affine inequalities. True boundary
sites can be dropped in the grid count below.

The geometry covers all nominal offsets $0\le\xi\le1/D_l$:
in the outward closure, choose one high axis at $a+\xi$ and
three middle axes at $(1-a)/3$, and put each in the appropriate
deficit span. This gives sum $1+\xi$, and those deficits lie
between $-1/D_l$ and 1. This is only to ensure geometric
coverage; zero-probability types cannot contribute mass because
of the separate caps. The verifier treats an unexpected
nominal gap as a failure, not a proof.

For each open cell $(s,t)$, its actual good top count divided
by $m$ is at least
$$
 \delta_{s,t}(D)=[\min(Dt,1)-Ds-10^{-18}]_+ .
$$
The missing good sites and the grid endpoints cost at most
$2\eta+2/m<10^{-18}$ per cell, not per word or motif. Widths at
most $10^{-18}/2$ have no demand since $D<2$.
For proof of the inequality relaxation, thin the actual top
mass in each retained cell (or use fractional mass of its
words) to reach exactly this lower demand; all resource
rows only benefit.

## 3. Necessary resource rows

Every top type is one of nine color count vectors with at least
one high and two upper; each triple parent has one of ten
color count vectors. Their ambient multinomial probabilities
are upper bounds after multiplication by $(k/4)^4$ for quartets,
or by $4(k/4)^4$ for parents in $e/m$ units. Indeed $d^4\le e^4$
and $d^3 e\le e^4$. For each count vector $(l,m_*,h)$ the
probability is
$$
 \frac{(l+m_*+h)!}{l!\,m_*!\,h!}\,(1-U)^l(U-p)^{m_*}p^h .
$$
The modal bound is obtained by maximizing on the polygon given
by the box and $p\le U$. On its interior the log objective
has mode $p=h/(l+m_*+h)$, $U=(m_*+h)/(l+m_*+h)$ when all
exponents are positive. Along a face holding one fraction fixed,
the remaining two positive factors are maximized at their
binomial proportion clamped to the face; on $p=U$ only the
middle-zero case has a nonzero value, with the analogous
one-variable mode. Exponent-zero degeneracies follow by the
same one-dimensional formulas or lie on a maximizing face.
Checking these candidates and face endpoints via clamping
gives the exact outward type cap.

For one true triple type and one fixed pool, a parent can have
at most $d$ different primitive extensions, and at most $d$
times the color fraction for a specified color. Therefore in
normalized units total edge use at that type and pool is
at most its normalized parent count times the color fraction.
No extension credit is allowed to migrate across deficit pools.
Split each actual parent pool's mass over the vertices of
the probability polygon using the same convex representation
of $(p,U)$ in every pool; the three color fractions are affine,
so the split preserves all bounds. Charge the triple type cap
over all its three pools together. The budget rows are
$$
 P_0\le4.24,\quad -P_0\le-L(k),\quad h\le4+D-L(k),
 \quad -h\le .24-D,\quad P_0+h\le4+D .
$$
The last row has cost one or two on each parent-column according
to its actual height and zero on each motif-column. Counting
these two translates ignores any later translates, which
relaxes the true resource constraint.

The resulting 114 rows are 9 quartet caps, $10\cdot3\cdot3$
extension-incidence inequalities, 10 triple caps, and 5 budget
inequalities. Cap bounds and columns are constant on each
candidate box after the outward interval choices; only the
explicit $D,k$ terms and moving cell demands still vary.
Actual finite semigroup data induce a feasible point in this
relaxation if all previous necessary conditions hold.

## 4. Each accepted dual excludes a whole box

For nonnegative integer row prices $y$, let $m_j(y)$ be the
smallest motif-column price in cell $j$. Some parent columns
might initially have negative price. Increase the last budget
row price by the largest necessary repair over the parent
columns, with divisor one on a short column and two on a tall
column. This makes the repaired price $\widehat y$ nonnegative
on every parent column and does not affect any $m_j$.
At a feasible solution one must have
$$
 \sum_j\delta_j(D)m_j(y)\le\widehat y\cdot b(D,k),
$$
where $b(D,k)$ is the explicit budget and cap right hand side.
This follows by multiplying the inequalities by the nonnegative
prices and using the per-cell demand equations. No dual optimizer
is needed in this implication.

The only $k$ dependence on the right is
$(k/4)^4 A-L(k)(y_{110}+y_{111})$ when rows are numbered
from zero; $A\ge0$ is the cap-weighted sum. Equivalently the
two rows in this factor are the $-P_0$ and upper tall budgets.
This term is convex in $k$, so its largest value is attained at
an endpoint in each of the two root branches. The remaining
$D$ dependence of the deficit of the inequality is piecewise
affine: for a cell $(s,t)$ possible breakpoints are
$1/t$, $10^{-18}/(t-s)$, and $(1-10^{-18})/s$ when $s>0$.
Check all in-range breakpoints plus both endpoints in $D$.
Thus a strictly positive smallest left-minus-right gap excludes
an entire continuous closed box. Stored prices may be reused
only after the same exact check on the new box.

## 5. Replay and scope

For each fixed slab in [the interval index](../README.md),
start with the two closed $k$ roots $[4.13696,4.1405]$ and
$[4.1405,4.24]$, and closed roots
$a\in[1/4,\min(1,1/D_l)]$, $p\in[.36,1]$, $U\in[.61,1]$.
The $a$ root follows from the actual clipping and seed bound
and the $p,U$ roots from the actual parent baselines.
Every bisection splits one of $k,a,p,U$ into two closed
boxes covering the contracted domain. $D$ stays shared and
unchanged within the slab. The slabs overlap precisely at
included endpoints.

The arithmetic supporting this section is in
`lib/parent_graph.py` and `replay.py`. Each
`.wg.z` file is a zlib-compressed sequence with a seven-byte
tag of the form `W4700G1`. The top eight levels are
regenerated deterministically. After the tag the tape has
the frontier count and a length-prefixed frame per task.
Lengths and positive integer prices are unsigned base-128
varints with bounded width. Within a frame the verifier
regenerates each box; a successful linked rejection consumes
no event. A zero byte requests a bisection, a one byte gives
a sparse nonnegative price vector (positive count and increasing
one-byte row indices with positive integer values), and an
event from 2 to 5 reuses one of up to four recent new prices.
Every new or reused vector must pass the exact full-box gap
test. Every frame and every tape must be consumed exactly.
The binary forest accounting verifies that the non-overlapping
traversal steps are all accounted for (branches can still share
their closed boundary points). A failed assertion, missing
event, or empty nominal cell with no geometric motif is not
a covered branch.

These are the only stages needed to exclude a surviving
quartic. With the finite rank and cubic results this proves
the theorem for the stated embedding-dimension threshold
and closed conductor band. No graph parameter beyond its
certified domain is used.
