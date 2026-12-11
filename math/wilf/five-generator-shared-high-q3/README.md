# All-height shared higher-generator phase through order-four width 34

Suppose $S=\langle m,a,b,B,E\rangle$ is minimally five-generated,
$m<a<b<B<E$, $m=12g$, $\gcd(m,a,b)=3$, $B,E$ are in the
same unit class modulo 3, and $\gcd(4g,B,E)=g$. For every admissible $g\le34$ we prove $W=5|S\cap[0,c)|-c\ge9$ at
all generator heights. Only $3\nmid g$ is admissible. No assertion is
made for larger widths of this family, arbitrary semigroups of those
multiplicities, or general Wilf.

Write $n=4g$, $\Delta=E-B>0$, $p=B\bmod n$ and
$\delta=\Delta/3\bmod n$. Both high generators are multiples of $g$
and units modulo 3, hence $3\nmid g$, and $p,\delta$ generate an
order-four subgroup. The phase $\delta\ne0$, otherwise $E$ is
redundant via $B$ and $m$. Write $C$ for the maximal Apéry label
and $\mu$ for their mean (modulo $m$). The usual genus identity
gives $W=4C-5\mu-3(m-1)/2$.

## Nonunit projected cheap directions

Let $d=\gcd(a/3,g)$, $f=\gcd(b/3,g)$; these are coprime.
An original residue modulo $df$ fixes the cheap coefficients
$0\le i<f,\ 0\le j<d$. Indeed, modulo $f$ only $a$ can
contribute and it is a unit; modulo $d$ only $b$ can contribute
and it is a unit. Extract these actual digits from any word. After
subtracting $ia+jb$ and dividing by $df$, the remaining word
is in $\langle m/(df),a/d,b/f,B/(df),E/(df)\rangle$, and each
such word lifts. Thus $C=A+df C'$, $\mu=A/2+df\mu'$, where
$A=(f-1)a+(d-1)b$; $C',\mu'$ are inner Apéry statistics at
$m'=m/(df)$.

For the canonical weighted downset on at most four nonmultiplicity
axes, the sum of the four fiber endpoint charges, each counted once
per point in its fiber, is five times the weight sum. This is the
fiber argument of [Zhai, Lemma 3](https://arxiv.org/pdf/1111.2779).
The unique maximal label is charged at most $m'+3$ times, since
its four axis fibers intersect only at that point. Other endpoints
are at most $C'-1$. Hence $4C'-5\mu'\ge3(1-1/m')$.
When $df>1$, $A\ge m+3$ and $m'\ge12$, so
$W\ge\tfrac32(A-m+1)+3df(1-1/m')>9$.

## Literal three-digit graph

Write each original residue uniquely as $tB+3h\bmod m$, with
$t=0,1,2$ and $h\bmod n$. Let $u$ be the exact cheap-only
distance on $n$ phases (steps $a/3,b/3$ at prices $a,b$).
Let $f_h$ add the two pure blocks $3B,3E$ at phases
$p,p+3\delta$. Their costs are positive. Splitting the counts of
both high atoms modulo 3 gives exactly
$
w_t(h)=tB+\min\!\left(
\min_{0\le j\le t}\{j\Delta+f_{h-j\delta}\},
\min_{t<j<3}\{3B+j\Delta+f_{h-p-j\delta}\}
\right).
$
The second term is the literal extra block carry, not an extra digit.
The graph routines evaluate these shortest labels by nonnegative cycle
closures; an alternate direct graph checks the same 12-scale
coordinates at sampled corners.

Primitivity requires $b<k a$ if $k a/3\equiv b/3\pmod n$, and
$\Delta<3jB+u(\delta-jp)$ for every $j\ge0$, since otherwise
$E$ would be represented by $1+3j$ copies of $B$, actual cheap
letters, and $m$. A shortest unweighted cheap path to $\delta$
therefore bounds $\Delta/B$ by its length. The respective lower
price scales are $a\ge m+3$, $b\ge m+6$, $B\ge m+7$,
$\Delta\ge m/4$. These use the distinct cheap multiples of 3
and the positive multiple of $3g$ in $\Delta$.

## Analytic low- and high-price boxes

For low prices, partition the original labels into $g$ groups of 12
using $h\bmod g$. In a group choose its cheapest cheap-only label
$y$. Its four actual cheap offsets, divided by $B$, include zero.
The exact twelve-label minimum matrix is the directed three-digit
high graph against these same four offsets. Set $Q=(C-y)/B$ and
let $\Phi$ be the sum of the twelve labels after subtracting $y$
and dividing by $B$. The final digit has minimum at least
$y+2B$; its four labels have common residue modulo $3g$ and
differ, so $Q\ge2+9g/B$.

The exact grid $\Phi\le(33/5)Q+157/40$ is replayed by
[verify-low-price.mjs](verify-low-price.mjs) for $\delta$ of order
two at $\Delta/B\le7/8$ and of order four at $\Delta/B\le3/8$.
Relabeling an order-four $\delta$ to 1 leaves its four possible
relative $p$ phases; for order two, the generating $p$ is odd and
can be relabeled to 1. The grid covers $2\le Q\le12$. In each
rectangle the lower matrix and upper headroom constrain the same
four offsets, and the upper matrix bounds their sum. For any row
that cannot reach its headroom with existing offset caps, branch
over which coordinate attains it; impose the corresponding upper
cap and continue. This is exhaustive, giving an outward bound with
integer arithmetic. Above $Q=12$, the sum using just high paths
from the zero offset is at most $323/8$ in $B$-units, verified at
the largest allowed $\Delta/B$ in each phase, and is already below
the affine bound.

Here is the needed bound on the cheapest cheap representatives.
Their canonical 2-axis section in the projection modulo $g$ is a
rectangle or an L: there are two first excluded pure powers, and
any minimal mixed omission has representative zero (a shared
coordinate would contradict minimality). At most one such omission
can represent zero, since distinct omitted vectors with the same
residue give two proper divisors with equal residues on cancelling
their coordinatewise common part.

Let $D$ be the maximal label of this cheap section. For its
continuous union of cells with side lengths $a,b$, the upper
linear weight is $H=D+a+b$. In weighted coordinates fix the
common inner dimensions $x,y$, take $s=x+y$, and vary each
outer arm independently from zero length to length $H-s$.
The functional 9 times the moment minus 5 times $H$ times the
area is separately convex in the two arm lengths (integrate the
linear weight over a strip), so its maximum occurs at endpoints.
Zero or one maximal arm gives a rectangle with mean at most $H/2$.
With both maximal arms its value is
$xy(4H-\tfrac92s)-s(H-s)H/2$.
If the coefficient of $xy$ is nonpositive the value is
nonpositive; otherwise $xy\le s^2/4$ bounds it by
$-s(3s-2H)^2/8$. Thus the continuous mean is at most $5H/9$.
The discrete mean $\bar y$ is lower by $(a+b)/2$, giving
$\bar y\le5D/9+(a+b)/18\le5D/9+B/9$.
The final digit bound also gives $C\ge D+2B+9g$.
Combining all 12-label inequalities therefore gives
$
W\ge(59/96)B-(27/4)g+3/2\ge(5/96)B+3/2>8
$
whenever $g\ge10$. Since $W$ is integer, $W\ge9$. For $g<10$, the
replay disables this low-price exit and checks that region by other bounds.

For the high-price exit with $\delta$ of order two,
$p$ has order four and $2p=\delta$. If $\Delta/B\ge21/5$,
let $F$ be the cheap graph with additional $p,\delta$ prices
$P=3B,\Delta$. Primitivity gives $\Delta<2P$.
The original higher digits 1 and 2 have precisely the relative
labels of $F$: replace $3E$ by an available $p,\delta$ route
of no greater price, and use the one possible $\delta$ as a
leftover. A canonical $F$ path uses at most one of each $p,\delta$
because $2p$ is more expensive than $\delta$, and $2\delta=0$.
At digit 0, using both together is a literal high block costing
$P+\Delta$; a path with $\delta$ alone pays at most
$2P-\Delta$ extra. At most half of the canonical words have
$\delta$-count one, since removing it maps injectively to a
canonical zero-count word. Thus $C\ge2B+D_F$,
$\mu\le B+\mu_F+(2P-\Delta)/6$, and $4D_F-5\mu_F\ge0$
by the four-axis fiber bound. This proves
$W\ge-2B+(5/6)\Delta-3(m-1)/2\ge9$.

For the second high-price exit, $\delta$ has order four and
$p=-\delta$. If $\Delta/B\ge36/5$, again use the graph with
$p,\delta$ prices $P,\Delta$. Now $\Delta>P$ and primitivity
gives $\Delta<3P$. Any two $\delta$ letters can be replaced by
two $p$ letters, and a mixed $p,\delta$ pair cancels. The
$3E$ block also has an available relative path in this graph.
Thus digits 1 and 2 again use its exact relative labels; only a
single $\delta$ at digit 0 needs an additional cost, at most
$3P-\Delta$. The same injection and mean give
$W\ge-(9/2)B+(5/6)\Delta-3(m-1)/2\ge9$.

## Exact finite support and price check

In the remaining projected-unit case, both cheap marks are distinct,
nonzero modulo $n$, and jointly generate it. Generator minimality
rules out equal marks. The higher marks are among the ten ordered
$(\delta,p)$ with the stated generating and nonzero conditions.
Multiplying all phase marks by a unit is a relabeling and acts
freely since the cheap marks generate $n$. The independent replay
normalizes the first mark by its gcd and one modular inverse,
then checks all visited identities and the empty complement.

The price checker covers $a/B,b/B$ in $[0,1]^2$ and
$\Delta/B$ from zero to the safe graph cap, with all prices
scaled by one integer denominator. Closed bisection boxes can be
discarded by the preceding proved price sectors, true inequalities
on primitivity, or rigorous score lower bounds. From lower and
upper label vectors we know $C\ge C_{\rm lo}$ and every actual
label is at most its upper component $P_r$. Hence
$
m(4C-5\mu)\ge4m C-5\sum_r\min(P_r,C).
$
The minimum over $C\ge C_{\rm lo}$ is at the larger of
$C_{\rm lo}$ and the $\lceil m/5\rceil$-th upper-label order
statistic (ties do not weaken the bound). An additional corner test
uses one fixed residue as a concave lower witness for $C$, and
uses an affine upper mass by fixing one actual path per residue.
The path coefficients are obtained exactly at the box midpoint.
Concavity against affine mass certifies the interior when the same
scale test holds at every corner. Each score is converted using
one common lower price scale stated above. No pure-block endpoint
mass shortcut occurs in this checker.

| Width | Marked roles | Finite roles | Normalized roots | Box leaves |
|---:|---:|---:|---:|---:|
| 1 | 60 | 60 | 30 | 124 |
| 2 | 360 | 120 | 30 | 420 |
| 4 | 1,680 | 560 | 70 | 2,857 |
| 5 | 2,640 | 1,840 | 230 | 15,888 |
| 7 | 5,400 | 4,200 | 350 | 36,738 |
| 8 | 7,200 | 2,400 | 150 | 19,866 |
| 10 | 11,040 | 2,400 | 150 | 27,641 |
| 11 | 13,800 | 11,800 | 590 | 104,157 |
| 13 | 19,440 | 17,040 | 710 | 156,545 |
| 14 | 22,320 | 5,520 | 230 | 68,755 |
| 16 | 29,760 | 9,920 | 310 | 107,909 |
| 17 | 33,600 | 30,400 | 950 | 324,923 |
| 19 | 42,120 | 38,520 | 1,070 | 432,282 |
| 20 | 45,120 | 9,920 | 310 | 170,270 |
| 22 | 56,400 | 15,600 | 390 | 254,916 |
| 23 | 62,040 | 57,640 | 1,310 | 706,375 |
| 25 | 70,800 | 47,600 | 1,190 | 718,280 |
| 26 | 79,200 | 22,560 | 470 | 395,144 |
| 28 | 90,720 | 22,560 | 470 | 423,594 |
| 29 | 99,120 | 93,520 | 1,670 | 1,269,473 |
| 31 | 113,400 | 107,400 | 1,790 | 1,520,961 |
| 32 | 120,960 | 40,320 | 630 | 704,301 |
| 34 | 136,320 | 40,320 | 630 | 883,762 |

The 13,730 normalized roots and 8,345,181 exact price leaves are proof
coverage objects, not counts of actual semigroups. The complements are
empty, with zero unresolved boxes.

## Replay

Run with Node.js and Python 3, using Python assertions:

    node verify-low-price.mjs
    python3 -I -B replay.py

The price replay uses disjoint chunks of at most 48 roots and validates their
fresh numerators and cover, then checks their identities independently.
The checked summary is [receipt.json](receipt.json).
