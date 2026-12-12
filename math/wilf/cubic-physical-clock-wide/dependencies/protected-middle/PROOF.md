# A protected true middle clock closes the principal cubic upper band

**Theorem.** Let e>=3*10^8 and m<=e^(13/4). Then Wilf holds
whenever the actual conductor ratio lies in
```text
 [5,5.45] or [5.551,5.8].
```
The pair range and the old exterior portions use the bundled
PAIR_PROOF.md and TWO_CLOCK_PROOF.md. The new closed connector
is [5.551,5.73] in the cubic multiplicity interval
e^(5/2)<m<=e^(13/4). No quintic phase calculation is used.
This does not claim Wilf in the remaining 5.45–5.551 cubic gap
or in every multiplicity.

## The real middle clock and its only unpaid subtype

Assume a counterexample in this connector and use the exact
genuine cubic concentration, f=N/m>1-eta with eta=.002,
as in TWO_CLOCK_PROOF.md. The true shadow count implies
```text
 R=m/e^3 > (3/Q)^3 (1-eta)^2/6 > 1/45.
```
Keep the same true vertex types L (<2m), H (>=2m), the same
canonical pair parents and residue heights h, and the same
population fractions a,b=1-a among the d=e-1 primitive labels.
Put t=Q-4. Denote by c0 the actual fraction of all d labels
that are L and have normalized weight <t. Such a small L
cannot belong to an LLL top: its two L companions both weigh
strictly less than 2m, so the total is below c.

Now define the actual middle clock [6-Q,Q-5) for
u=(w-c)/m; its length is 2Q-11>0 on this connector.
An LLL top cannot be in it (w<6m for LLL). If a middle
top has any height-1 parent, its actual completing label
weighs at most (1+u)m <t*m, so this is a small L.
For an LLH top whose LL parent has height 2, no crossing
LH parent can have height 1 in the middle window: one such
small completion and the other L label give the LL parent
weight less than (t+2)m=(Q-2)m, contradicting height 2.

The number of actual middle retained tops is at least
m(2Q-11-eta)-1. Among them, LHH tops whose HH parent has
height 1 use a small L and two H labels, and their count
is at most c0*b^2*d^3/2. Thus after allowing those tops as
the sole unpaid middle subtype, the guaranteed middle share is
```text
 gamma(c0)=max(0, 2Q-11-eta-eps-(45/2)*c0*b^2),
 eps=10^-10 > 1/m.
```
The edge quota and this exclusion concern the same small L
population, not independent budgets that can be fit separately.

## Price table tied to the same deletion counts

If a<=1/2, directly charge 2 per genuine incidence: height-1
edges are completed by at most ad labels, and all other
edges have height at least 2. If a=1, all edges are LL and
again 2 works. For 1/2<a<=117/200=.585, use the existing
two-clock table with k=k_star(a); its exact inequality on
the connector is certified below. This requires no new bonus.

For .585<=a<1 put
```text
 D=3a-a^3,  N0=3+12a-3a^2,
 k_star=N0/D,
 k(c0)=min(6.3, N0/(D-2*a^2*c0)).
```
The denominator is positive even at c0=a because it then
equals 3a(1-a^2). Let k=k(c0).
Retain u_l,v,u_h,p1,delta from TWO_CLOCK_PROOF, but now
take p0=k/3 for an LL edge completed by L. Its true budget
uses only the a-c0 eligible LLL labels, so
```text
 (a-c0)*p0+b*p1 <= 2
```
is exactly the above upper bound on k. An LL parent of
height >=3 still has the extra 1/b price on H. The LH prices
remain unchanged. HH height-1 edges use u_l on L only.
On an HH edge of height >=2 now price an L completion u_h,
and an H completion (k+delta)/3. Since a*u_h+b*v=2, the
latter rule is safe when (k+delta)/3<=v; this condition
is equivalent to k>=4+1/a. It holds at k_star (clear the
positive denominator and the difference is 2a^3(2a-1)),
and during the cap the new k stays at least k_star.

Then every LLL triangle already receives k. An LLH triangle
with LL height 2 and both crossing LH heights 1 still only
receives k-delta; as before this type occupies at most
(6-Q)m/2 genuine late tops. Every other triangle gets at
least k. In the true middle window:
- every LLH with LL height 2 has two high crossing edges,
  so receives k+delta;
- LLH with LL height >=3 receives at least k-delta+1/b,
  hence >=k+delta since delta<=1 and b<=.415;
- HHH and LHH with HH height >=2 receive k+delta;
- the only exception LHH with HH height 1 uses the same
  small L set accounted for by gamma(c0).

Altogether the actual parent incidence payment is at least
```text
 m [ k*(1-eta) - delta*rho(c0) ],
 rho(c0)=(6-Q)/2 - gamma(c0).
```
Since it is at most d n, a strict lower bound >Q
contradicts Wilf failure.

## Uniform cap and quantitative derivative

Throughout this connector rho>=-1/2. Before the cap k=6.3
is active, k'=dk/dc0>=k_star*2a/(3-a^2), and
delta'= -b*k'/(2a). The function rho is continuous
piecewise affine with derivative between 0 and 45 b^2/2.
Thus on each smooth piece the derivative of the displayed
lower payment is at least
```text
 (1-eta-b/(4a))*k_star*2a/(3-a^2) - delta*(45/2)*b^2.
```
This is positive on the three exact cells [.585,.60],
[.60,2/3], and [2/3,1). The checker uses outward constants
on each cell, with k_star>=5.75 on the first and >=5.5
on the others. The stated bounds on delta follow directly
from delta = 1+(b/a)*(1-k/2+1/(2a)).
Hence before the cap it is enough to take c0=0. After
the cap, simply discard the bonus: 6.3*(1-eta)-s/2>Q.
All prices are nonnegative and 0<=delta<=1 in the domain.

At c0=0, gamma=2Q-11-eta-eps throughout the connector,
so the same-law payment is
```text
 k_star*(1-eta)-delta*(14-5Q/2+eta+eps).
```
Exact Bernstein coefficients prove this exceeds Q at
both closed Q endpoints for the full a interval [.585,1].
The small-a old bound is checked similarly. These
comparisons are affine in Q with the same permissible
actual family and cover the entire conductor interval.
