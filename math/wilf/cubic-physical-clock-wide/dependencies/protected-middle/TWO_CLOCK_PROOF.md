# Two actual clock prices for the genuine cubic parent graph

**Theorem.** If e>=3*10^8, m<=e^(13/4), and the actual
conductor ratio Q=c/m belongs to either [5,109/20] or
[573/100,29/5], then Wilf holds. These are two closed
conductor bands (5–5.45 and 5.73–5.8), not their convex hull.
The range m<=e^(5/2) uses the independent weighted pair
proof in PAIR_PROOF.md. The remaining proof is finite
typed edge incidence with two actual distinct clock counts.

## Cubic concentration, uniformly up to Q=29/5

Suppose en<c. Select the canonical words, remove the below-
conductor and repeated-letter words, and use the actual
squarefree first-shadow inequality, all as in PAIR_PROOF.md.
For each rank r>=2 whose genuine first shadow has normalized
budget ep_r/m<A, its share satisfies
f_r<b_r(m/e^r)^(1/(r-1)), where b_r^(r-1)=r!(A/r)^r.
Initially use the whole budget A=Q and coefficients 5,4,3.6
for ranks 4,5,6. On e^(5/2)<m<=e^(13/4), rank-at-most-two
words cost <e^-1/2 and the higher exponents are at least 1/4.
Using x=.000058 and y=.0077 as upper bounds for those actual
dimension powers, the total unretained loss is at most
41/e+x+(5+4+3.6)y<.10. Thus the real cubic share f_3>.90.

Squarefree capacity and ordinary first shadow give
.01<R_3=m/e^3<1/(6*.90). The degree-two first shadow of
these cubic tops costs >3*.90 by true incidence. It is
disjoint from each higher degree's canonical first shadow
below c. Hence the remaining per-rank budget is <3.1.
At that budget genuine higher shadow coefficients are
2.1,1.85,1.7. With z=.0015>=e^-1/3 and w=.000009>=e^-3/5,
the refined total loss is bounded by
```text
 141/e + 2.1*.571*z + 1.85*.66*x + 1.7*w < eta=.002.
```
Here .571 and .66 bound R_3^(1/3) and R_3^(1/4).
Thus N>(1-eta)m actual squarefree cubic tops are retained.

## The same real parent graph and two restricted top types

Use all d=e-1 nonmultiplicity primitive labels, letting
L be the labels weighing <2m and H all others, with fractions
a,b=1-a. Each retained cubic top is a triangle of its true
canonical pair parents. Their residue height is
h_p=ceil((c-p)/m), and n>=sum_p h_p. Real LL pair parents
always have h_p>=2, since they weigh <4m and Q>=5.
A pair parent of h_p=1 can only have an L completion, since
p>=c-m and the actual top w<c+m. No triangle can have
three height-1 parents: an LLL triangle has only LL
edges, and any other triangle has an edge completed by H.

Put s=6-Q. There are at most sm LLL tops, all strictly below
6m. There is also a stricter cap on the following actual
bad LLH topology: its LL parent has height 2 and BOTH LH
parents have height 1. If u=(w-c)/m at such a top, the two
actual L primitive weights g1,g2 after dividing by m are
both <=1+u (delete one from w, and use the opposite height-1
parent >=c-m). Its actual LL parent of height 2 satisfies
g1+g2>=Q-2. Consequently u>=(Q-4)/2. The true distinct
integer clock gives at most sm/2 bad tops: the ceiling of
the left end in the half-open interval only reduces its
count. These are two genuine counts of the same retained
top family, not two separately assigned distributions.

## The price table and its finite arithmetic

A price k (depending only on actual primitive population
fraction a, not on any particular top) will be selected.
For a>0,b>0 set
```text
 u_l=1/a,    v=(k-u_l)/2,    u_h=(2-b*v)/a,
 p1=k-u_l-u_h,               p0=(2-b*p1)/a,
 delta=u_h-u_l,              lambda=k-3*p0.
```
The chosen k values certify nonnegativity of all entries,
delta>=0, lambda>=0, and b*k/3<=1. Also a>=b.
For an LL parent of height 2, assign price p0 to an
L completion and p1 to an H completion. For an LL parent
of height >=3, add 1/b to the H price. For LH parents
of height 1, assign u_l to L only; for other LH parents
assign u_h to L and v to H. For HH parents, assign u_l
to L, and k/3 to H only if the parent height is >=2.

For each genuine edge the total charge is at most d h_p:
LL prices use a*p0+b*p1=2 and the permitted extra height
for higher LL parents; height-1 LH can use only L, and
higher LH have a*u_h+b*v=2. HH budgets are 1 and
1+b*k/3<=2. These account for the actual single parent
rather than duplicating its cost across types.

An LLL triangle receives k-lambda. In LLH with LL height
2, one low LH and one high LH give exactly k, both high
give >=k, and both low give k-delta. Higher LL height
adds 1/b>=1/a>=delta, removing that deficit. LHH gets
>=2v+u_l=k because both LH edges are completed by H.
HHH gets k. Consequently
```text
 en/m >= (e/d)[k*N/m - lambda*s - delta*s/2].
```
It is therefore enough to certify
```text
 k*(1-eta) - (6-Q)*(lambda+delta/2) > Q.
```

For the lower Q band and a<=.55, a simpler direct charge
suffices: put price 2 on every height>=2 incidence and
price 1/a on every height-1 incidence (if a=0 there are
none). At most two parents at a triangle have height 1,
so every triangle receives at least min(6,2+2/.55)=62/11.
For the upper Q band and a<=3/5.83, use price 5.83/3
on every incidence as in the ordinary type argument, giving
5.83 per top. If a=1 in either band, all edges are LL
and price 2 per incidence gives 6.

The following choices cover the remaining cases:
```text
 Q band              a interval           k
 5–5.45              [.55,1)              (3+12a-3a²)/(3a-a³)
 5.73–5.8            [3/5.83,.569]        2/(1-a)+1/a
 5.73–5.8            [.569,1)             6.39
```
The checker verifies the price-domain inequalities and both
closed Q ends, after clearing the positive denominators.
It uses exact Bernstein coefficient tests over closed rational
a cells, which bound the entire polynomials, not numerical
sampling of a. Since s is affine in Q, the endpoint checks
cover each whole corresponding Q band. All steps are
independent of the later rank-five/phase machinery.
