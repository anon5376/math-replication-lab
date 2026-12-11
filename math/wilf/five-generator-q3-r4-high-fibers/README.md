# A high-axis fiber certificate for every width of the shared q3/R4 family

**Claim checked here.** Let a numerical semigroup have minimal generators
\(m<a<b<B<E\), with
\[
m=12g,\qquad \gcd(m,a,b)=3,\qquad B\equiv E\not\equiv0\pmod3,
\qquad \gcd(4g,B,E)=g.
\]
For every width \(g\) and every actual generator height,
\(W=5|S\cap[0,c)|-c\ge 3g+2\). This concerns just that family; no claim
about all numerical semigroups of embedding dimension five follows.

Write \(C=\max\operatorname{Ap}(S,m)\) and let \(\mu\) be the mean
Apéry representative. The genus is \(\mu-(m-1)/2\), so
\[
 W=4C-5\mu-\tfrac32(m-1).
\]
It suffices to show \(4C-5\mu\ge21g\), since \(W\) is an integer.
We use exact physical prices \(u=B/g,v=E/g\), integers with \(13\le u<v\).
We have \(3\nmid g\), \(u\equiv v\not\equiv0\pmod3\),
\(\gcd(12,u,v)=1\), and \(u\not\equiv v\bmod 12\) by primitivity.

## 1. Two lower bounds using the same high fibers

Choose one exponent vector \((x,y,i,j)\) per residue modulo \(m\),
minimizing \(ax+by+Bi+Ej\), breaking ties lexicographically in that
order. This choice is a downset: replacing a divisor by a cheaper or
lexicographically earlier representative would replace the whole word.
The high fiber at a fixed cheap pair \((x,y)\) consists of its selected
\((i,j)\). Denote by \(Y,H\) the averages over all \(m\) words of their
cheap and high contributions. Let \(M\) average, over those same words,
the maximum high contribution within the word's high fiber. Thus a fiber
of size \(n\) contributes \(n\) times its maximum, not just once.

At fixed \(y,i,j\), the selected \(x\)'s form a prefix. Its endpoint
has twice the mean \(x\) coordinate. Averaging the endpoint costs in
each cheap direction therefore gives \(3Y+2H\le2C\). Also \(Y+M\le C\)
by the definition of a fiber. Writing \(T=4C-5(Y+H)\) gives
\[
 T\ge(2C-5H)/3,\qquad T\ge5M-5H-C.
\]
Combining these with weights \(3/5,2/5\) gives \(T\ge2M-3H\).
We may now use *any common convex combination* of
\(2M-3H\) and \((2C-5H)/3\).

## 2. Exact local cover, including empty fibers

Group residues by their value modulo \(g\). Every group has twelve
residues. In a group, all cheap-only offsets \(ax+by\) are multiples
of three and agree modulo \(g\). Their differences are multiples of
\(3g\), since \(3\nmid g\). Choose any nonempty fiber's start as the
origin and divide differences by \(g\). This identifies the group with
\(\mathbb Z/12\); starts are in \(0,3,6,9\). A nonempty high fiber
contains \((0,0)\) by downward closure, so two distinct nonempty
fibers cannot have the same start. At least one and at most four such
fibers occur. Their translated high residues partition the twelve
points exactly. This works regardless of which cheap directions are
units modulo \(g\), the shape of the cheap section, or the number of
windings of a cheapest word.

A high pair within a selected word must itself be the canonical
high-only pair for its residue in \(\mathbb Z/12\), or replacement at
fixed cheap exponents improves the selected word. With
\(k=u\bmod12,e=v\bmod12\), choose the minimum of
\((iu+jv,i,j)\) for \(ik+je=r\bmod12\). The exponent of each
letter is smaller than its additive order: a full cycle only costs
more. Thus there are twelve canonical high-only words, themselves a
downset. Every high fiber is an ideal in that downset. Projecting the
twelve words by a unit of \(\mathbb Z/12\) merely permutes residues
and the allowed starts. Neither exponent nor price changes.

The five normalized ordered roles exhaust the possibilities. Below
are the exact pairs before normalization. In every row the starts are
the same four multiples of three; no inversion of a nonunit is needed.

| Role | Ordered \((k,e)\) | High exponent bounds \((i,j)\), both strict |
|---|---|---|
| (1,4) | (1,4), (5,8), (7,4), (11,8) | (12,3) |
| (1,7) | (1,7), (5,11), (7,1), (11,5) | (12,12) |
| (1,10) | (1,10), (5,2), (7,10), (11,2) | (12,6) |
| (2,5) | (2,5), (10,1), (2,11), (10,7) | (6,12) |
| (4,1) | (4,1), (8,5), (4,7), (8,11) | (3,12) |

For each high-word set the checker forms all unions of principal
ideals, including the empty ideal. Starting at the four shifts in
order, it takes every disjoint choice covering the twelve points,
requiring the origin slice to be nonempty. Forgetting the order
*after* checking a cover does not change any score. Some covers
need not be realizable; keeping them is a relaxation.

## 3. Local scores and the two infinite tails

For a partition \(P\) of a group, compute in units of \(g\):
\[
 h_P=\sum_F\sum_{(i,j)\in F}(iu+jv),\qquad
 d_P=2\sum_F |F|\max_F(iu+jv)-3h_P.
\]
Empty fibers contribute zero. If \(C/g\ge c_0\), it suffices to find
one \(t\in[0,1]\) such that for **all** the partitions,
\[
 t(3d_P-756)+(1-t)(24c_0-5h_P-756)\ge0.                 \tag{1}
\]
Indeed the global average over groups, divided by 36, bounds
\(T/g-21\) from below by Section 1. The factor 756 is \(36\cdot21\).

For variable \(z=v/u\), take all intersections among the finite
high-only cost lines \(i+jz\) at \(1\le z\le12\), plus the endpoints.
Inside each open interval, canonical words and the maximizing words of
every ideal are fixed. All scores for a fixed partition are affine;
check the two one-sided endpoints using that interior's words. At
the actual cuts check the lexicographic minimum separately. This is
a continuous-price argument, not a sample grid. All intersections
are at most eleven, so beyond twelve both the selected words and
their order remain fixed.

The result is \(d_P\ge4u\) for each partition at all \(z\ge1\), enough
for \(u\ge63\) with \(t=1\). In the other tail \(z\ge12\) use
\(c_0=v\) since a minimal generator \(E\) is itself an Apéry element.
With \(t=3/4\), the required test is
\(9d_P+24v-5h_P\ge3024\). At \(u=1,v=12\) the minimum is 336,
and the slope in \(v\) is at least 24; \(336\cdot13>3024\).
The minimum of \(d_P\) at that point is 12 with slope at least zero.
These four tail minima are independently checked per role.

## 4. Finite physical prices, unbounded widths

Only \(13\le u\le62,\ u<v<12u\) remain. Apply the integer congruences
above. If \(u\) is a unit and the normalized role is \((1,r)\), then
\(v\ge ru\) would give \(E=rB+qm\), \(q\ge0\), incompatible with
primitivity. The other cases need no upper-price pruning.

For each price pair, intersect the linear conditions (1) on a *single*
\(t\) using exact fractions. If \(d_P\ge252\) for every partition,
\(t=1\) suffices. Otherwise find an integer \(c_0\ge v\) satisfying
(1); the upper threshold for the binary search is explicitly checked.
If \(c_0=v\), no count is necessary.

If all labels were strictly below \(gc_0\), then each of the three
classes modulo three would require \(4g\) words with that strict cost
bound. For a high-only pair with index \(r=ik+je\bmod12\),
the full residue is \(gr\bmod3\). This permutes the three classes.
Count the nonnegative pairs \((x,y)\) satisfying
\[
 ax+by\le gc_0-1-iB-jE
\]
separately for the high words of each class. Counting candidates even
when different words coincide only increases this upper bound.
Insufficiency in one class certifies \(C/g\ge c_0\).
At the relaxed cheap prices \(a=b=12g\) the count is independent of
\(g\): the inequality is equivalent to
\(12(x+y)+iu+jv<c_0\). Hence absence of enough words at \(g=31\)
proves the bound for **all** \(g\ge31\). This applies to all 157
price pairs that need this argument.

For \(1\le g<31\), skip multiples of three and repeat the count
at the actual width. If necessary, enumerate \(12g<a<b<ug\)
in multiples of three with \(\gcd(12g,a,b)=3\). Insufficiency at one
pair persists when both prices increase; at a new \(a\) its least
possible \(b\) is \(a+3\). For every residual pair compute the literal
shortest-path Apéry distances \(d\) on the \(m\) residues and check
\(4m\max d-5\sum d\ge21gm\). Redundant displayed generators in
this last computation are harmless because only the numerical
inequality is checked; the specified family is a subset.

## 5. Replay and counts

Run Python 3.9+ without optimization or external data:

    python3 -I -B check.py > fresh.json
    cmp certificate.json fresh.json

| Normalized role | Affine intervals | Price pairs | Pure high | E floor | Width count | Literal tuples |
|---|---:|---:|---:|---:|---:|---:|
| (1,4) | 16 | 151 | 122 | 0 | 29 | 53,868 |
| (1,7) | 42 | 310 | 275 | 3 | 32 | 11,237 |
| (1,10) | 31 | 469 | 417 | 15 | 37 | 47,634 |
| (2,5) | 10 | 642 | 603 | 14 | 25 | 16,448 |
| (4,1) | 2 | 528 | 450 | 44 | 34 | 13,930 |
| **Total** | **101** | **2,100** | **1,867** | **76** | **157** | **143,117** |

The 157 price pairs give 3,140 small-width triples before the relaxed
count, of which 1,473 need cheap-price consideration. Literal tuples
are residual proof checks, not a count of distinct valid semigroups.
The minimum observed literal \((4C-5\mu)/g\) is \(251/4\) at
\((24,27,30,32,50)\), \(C=127,\sum d=1836\).
No optimality claim is made for this lower bound or for the Wilf ratio.

