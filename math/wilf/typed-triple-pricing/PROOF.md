# Wilf through actual 53/10 in the finite rank-three band

**Theorem.** If e>=10^7, m<=e^(13/4), and 5<=Q=c/m<=53/10,
then Wilf holds. The subrange m<=e^(5/2) follows from the exact
pair proof supplied in PAIR_PROOF.md. The new proof in the
remaining cubic band is an elementary typed triangle packing
inequality on the genuine below-conductor parent residues.
No phase atlas, computation of numerical semigroups, or
assumption of uniformity of the accepted top *times* is used.

## A genuinely concentrated canonical cubic family

Assume a counterexample, en<c, and e^(5/2)<m<=e^(13/4).
Use the same canonical word and squarefree removal argument
as the pair proof. The cost of removing below-conductor values
and repeated words is less than 41m/e. Counting all rank-at-most
two words contributes at most e^2/m < e^(-1/2). The higher-rank
shares are bounded by the genuine first-shadow inequalities.
Coefficients 4.3,4,3.6 for ranks 4,5,6 are valid at Q<=53/10,
and their exponents on this multiplicity range are at least
1/4. At e>=10^7 use y=.018, x=.000317 as respective upper
bounds for e^(-1/4),e^(-1/2); the total loss is strictly less
than .215. Hence f_3>.785 on the actual family.

Squarefree capacity bounds R_3=m/e^3<1/(6 f_3)<.216; the
ordinary first shadow gives R_3>(3/Q)^3 f_3^2/6>.01.
Thus lower-degree costs less than 100/e. The rank-three
shadow comprises canonical rank-two words, and is disjoint
from all three higher-rank first shadows. Its incidence
alone spends >3*.785 of the genuine normalized Wilf budget,
leaving <2.945 for each higher rank. Thus the improved
shadow coefficients for ranks 4,5,6 are respectively
1.95,1.75,1.65. With exact upper bounds z=.00465 for
e^(-1/3) and w=.000064 for e^(-3/5), their total loss is
at most
```text
 1.95*.60*z + 1.75*.69*x + 1.65*w.
```
Here .60 and .69 bound R_3^(1/3) and R_3^(1/4).
Including 141/e, the resulting loss is strictly less than
eta=3/500, so f_3>1-eta.

## The true weighted two-parent graph

Put d=e-1, the number of nonmultiplicity primitive labels;
include unused labels as isolated vertices. For each
genuine canonical pair parent p of any retained cubic top,
make its two labels an edge and set h_p=ceil((c-p)/m)>0.
These parent values are distinct Apéry values below c.
Each has h_p actual translates below c in its own residue,
so n>=sum_{p}h_p. Each accepted cubic top gives a triangle
of three distinct labels with its actual three edge parents.
Label a primitive L if its weight is <2m, otherwise H; let a
and b=1-a be the respective population fractions.

Two true structural rules hold:
1. An LL parent has weight <4m, hence h_p>=2 since c>=5m.
2. Any parent with h_p=1 can be completed only by an L
   label. Indeed p>=c-m, and the top is <c+m, so the added
   primitive weighs <2m.

It is important that these are not free edges bearing just
an abstract multiset of heights: the complete type-dependent
completion inequality is what closes the cubic band.

## Exact nonnegative edge pricing

Put k=16/3. We assign a nonnegative price to every incidence
of a top triangle with one of its three genuine parent
edges. Each edge's **total** price is at most d h_p; every
triangle receives at least k. Hence k N <= d sum h_p <= d n
for the N actual cubic tops.

If a<=3/k=9/16, simply price every incidence k/3. An edge
with h_p>=2 has at most d incident triangles. An edge of
height 1 has at most ad, so also pays for the simple price.
If a=1, all edges are LL and again the price k/3 works.

Otherwise 9/16<a<1, with b>0. Define
```text
 p0=k/3,  p1=(2-a*p0)/b,
 u=max(0,(k-p1)/2),  v=1/b.
```
The identity
```text
 2 - k*a + (2*k/3)*a^2 = (32/9)*(a-3/4)^2
```
gives p1+2/a>=k, so a*u<=1. Both p0 and p1 are
nonnegative. Use this fixed price table according to the
real parent edge type and its real completion label:
```text
                       completed by L       completed by H
 LL                         p0                    p1
 LH                         u                     v
 HH                         1/a                   p0
```
A low-height edge is never charged an H completion. The
LL edge budget is a*p0+b*p1=2. An LH edge of height 1 costs
at most a*u<=1; for height >=2 it costs at most
a*u+b*v<=2. The analogous HH budgets are 1 and
1+b*p0<=2. The inequality for the HH edge uses b<7/16.

The four genuine triangle types LLL, LLH, LHH, HHH receive
respectively 3*p0, p1+2*u, 1/a+2*v, 3*p0. Each is at
least k: the nontrivial LHH term obeys
1/a+2/(1-a) >= (1+sqrt(2))^2 > k, or equivalently its
positive quadratic after clearing denominators has
4*k-(k-1)^2>0. All quotas count possible last labels of
the stated type for the same edge, not separate copies of
a parent.

Consequently en >= k(e/d)N > k(1-eta)m > (53/10)m,
contradiction. The k=16/3 pricing bound is optimal for this
relaxation: a=.75, low vertex weights 39/20 and high
weights 57/20, with Q=29/5 and all LLL and LLH triangles
retained, give cost ratio tending to 16/3. These weighted
words are not a semigroup and cannot realize the true top
clock; sharpness is claimed only for the typed pricing
relaxation.
