# A finite check for every height on a positive-offset residue-degree ray

Fix a multiplicity $m$, distinct residues $0<r_i<m$, and positive integer degrees $d_i$ for four generators. For each integer $k\ge1$ form
$$
A_i(k)=mk d_i+r_i,\qquad S_k=\langle m,A_1(k),A_2(k),A_3(k),A_4(k)\rangle.
$$
Assume $\gcd(m,r_1,r_2,r_3,r_4)=1$. In the run here, every $d_i$ is 1 or 2 and both values occur. In this particular degree class, $S_k$ has embedding dimension five for every $k$ if and only if no degree-2 residue is exactly the ordinary integer sum of two degree-1 residues, with repeats allowed. In fact two non-$m$ generators exceed any degree-1 generator, and three exceed any degree-2 generator for $k\ge1$. Single non-$m$ generators have distinct residues. A degree-2 primitive can only be represented by two degree-1 generators and copies of $m$. Their physical sum has the same degree and has positive offset; it is no larger than the target at the same residue precisely when their offsets sum to the target offset, as $0<r_i<m$. This is independent of $k$.

## Exact affine threshold from directed edge inequalities

For every residue $r$ choose a lexicographic minimum $(L_r,I_r)$ among pairs consisting of the weighted degree $\sum d_i x_i$ and positive offset $\sum r_i x_i$ from words $x\in\mathbb N^4$ reaching $r$. The minimum exists because all degrees are positive. It is computable by shortest paths with lexicographic costs; every predecessor on a shortest path has strictly smaller degree than its destination. Define $D=\max_r L_r$, $B=\max\{I_r:L_r=D\}$, $T=\sum_r L_r$, and $G=(\sum_r I_r-m(m-1)/2)/m$.

For each directed edge $r\to s=(r+r_j)\bmod m$, let
$$
\Delta_L=L_r+d_j-L_s,\qquad \Delta_I=I_r+r_j-I_s.
$$
Lexicographic minimality gives $\Delta_L\ge0$, and $\Delta_I\ge0$ if $\Delta_L=0$. Choose $K$ as the maximum of 1 and the following ceilings, taken only when their numerators are positive:
$$
\left\lceil\frac{-\Delta_I}{m\Delta_L}\right\rceil
\quad(\Delta_L>0),\qquad
\left\lceil\frac{I_r-B}{m(D-L_r)}\right\rceil
\quad(L_r<D).
$$
For $k\ge K$, $w_r(k)=mk L_r+I_r$ is an attained label, with all directed edge slacks $mk\Delta_L+\Delta_I$ nonnegative. Since $w_0(k)=0$, no path can be shorter: sum the edge inequalities along any representation. Thus these are the actual Apéry labels. The second ceiling family proves the max label is $mk D+B$. It follows that
$$
c=mkD+B-m+1,\qquad g=kT+G,qquad
W=(4mD-5T)k+4(B-m+1)-5G.
$$
No early path assumptions are needed: the finitely many heights $1\le k<K$ are checked against ordinary weighted shortest paths. An affine tail can be tested for all $k\ge K$ by evaluating its slope and value at $K$. Inside any integer range of heights with the reporting thresholds, $W/c$ is fractional-linear and monotone or constant; its minimum is at an endpoint. Here $c$ and $g$ increase with $k$, and $c\bmod m$ is constant along the tail, so the checked reporting band is a single explicit integer interval.

This proof allows other fixed positive degree vectors, but the primitivity screen and enumerated counts must be updated. In particular the small-multiplicity run below is not a universal result for arbitrary four unrelated heights.

## Exact mixed-degree run, multiplicities 31–36

The enumerator visits every four-subset of nonzero residues and all 14 degree vectors in $\{1,2\}^4$ using both entries. Two physical rows cannot appear twice in this run. Indeed, a genuine semigroup has a unique minimal generating set, its multiplicity is $m$, and its four non-multiplicity generators have distinct residues. Sort by residue to recover the enumeration order. The smallest quotient $\min_i\lfloor A_i/m\rfloor$ is $k$, and then each quotient divided by $k$ fixes its degree. This uniqueness is confined to the present run; it does not de-duplicate these rows against earlier search designs.

The run checked 3,282,804 residue-degree profiles. Exactly 85,624 were disconnected modulo $m$, and 244,862 of the connected profiles had the redundant degree-2 axis described above. This leaves **2,952,318 genuine rays**. Weighted shortest paths separately checked 1,451,421 early heights $k<K$. The largest exact gate was $K=13$; the smallest early $W$ was 53. Every certified tail had positive slope (minimum normalized slope $39/136$), and the smallest $W(K)$ was 51. Thus no negative or equality occurred at any height in this precise class, regardless of the reporting threshold.

### Exact counted reporting band

Write $a=mD$ and $b=B-m+1$. On the affine tail $c=ak+b$ and $g=Tk+G$, where $T>0$. Hence $m\mid c$ holds identically along the tail or not at all according as $m\mid b$. Let $g_0=121$ if $m\mid b$, and $g_0=101$ otherwise. The exact inclusive tail interval is
$$
\left[
\max\left(K,\left\lceil\frac{4m+1-b}{a}\right\rceil,
                 \left\lceil\frac{g_0-G}{T}\right\rceil\right),
\quad \left\lfloor\frac{1250m-1-B}{a}\right\rfloor
\right]\cap\mathbb Z.
$$
An interval with reversed endpoints contributes zero. Replace $4m+1$ by $8m+1$ to count the deep subset. The finite early tests use the same strict inequalities directly. For minimization on tails, the raw margin is affine and $W/c$ is fractional-linear with positive denominator, so evaluating both endpoints suffices; use the separately tightened interval for deep extrema.

| $m$ | Genuine rays | Individually checked pre-gate heights | Eligible pre-gate | Eligible affine heights | Deep pre-gate | Deep affine heights |
|---:|---:|---:|---:|---:|---:|---:|
| 31 | 350,158 | 186,868 | 184,502 | 69,208,895 | 118,387 | 69,087,180 |
| 32 | 388,219 | 177,566 | 176,689 | 73,842,482 | 119,135 | 73,716,365 |
| 33 | 460,117 | 225,302 | 224,812 | 87,471,929 | 155,424 | 87,320,787 |
| 34 | 507,114 | 249,807 | 249,518 | 94,018,024 | 182,122 | 93,870,695 |
| 35 | 599,214 | 324,415 | 324,300 | 112,260,497 | 233,017 | 112,087,366 |
| 36 | 647,496 | 287,463 | 287,429 | 115,506,790 | 219,136 | 115,344,460 |
| Total | 2,952,318 | 1,451,421 | 1,447,250 | 552,308,617 | 1,027,221 | 551,426,853 |

The reporting band therefore contains 553,755,867 distinct physical semigroups of this shape (552,454,074 deep). The prefix heights are individually evaluated; the affine interval lengths count all corresponding physical heights symbolically. Do **not** describe these totals as the number of individually enumerated or directly checked semigroups.

| Extremum | Generators | $c$ | $g$ | $n$ | $W$ |
|---|---|---:|---:|---:|---:|
| Smallest eligible raw $W$ | $(34,37,39,42,93)$ | 144 | 105 | 39 | 51 |
| Smallest deep raw $W$ | $(34,71,73,76,161)$ | 280 | 206 | 74 | 90 |
| Smallest eligible normalized $W/c$ | $(34,10611,10613,10616,21241)$ | 42,440 | 31,516 | 10,924 | 12,180 |

All three rows have independent exact membership verification through the complete conductor window; the ratio minimizer is $12180/42440\approx0.286993$ and also minimizes in the deep bucket. Each lies on the separately certified exact ray $(34,34k+3,34k+5,34k+8,68k+25)$.

### Reproduce the certificate

Run `node replay.mjs` to reproduce the exact integer result in [results.json](results.json).
The verifier computes the finite threshold for each ray, tests earlier heights,
and checks the slope and value at the threshold for every affine tail.

For an independent replay with a separate early-height direct membership
implementation, run:

```sh
g++ -O3 -std=c++17 verify.cc -o verify
./verify
```

Both implementations reproduce every per-multiplicity count and the three
extrema above. The counts in this note overlap earlier finite bands and
must not be added to them.
