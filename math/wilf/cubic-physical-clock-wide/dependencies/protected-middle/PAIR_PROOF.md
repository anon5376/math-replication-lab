# Wilf in the finite low-multiplicity band by a genuine weighted pair graph

**Theorem.** If a numerical semigroup has embedding dimension
e>=1,600,000, multiplicity m<=e^(5/2), and actual conductor ratio
5<=c/m<=29/5, then en>=c, where n=|S intersect [0,c)|.
This is a restricted Wilf theorem, independent of any Fourier
phase atlas, exact graph enumeration, or quintic shadow constant.

## Reduce a putative counterexample to genuine rank one or two

Assume en<c and put Q=c/m. Choose the lexicographically least
nonmultiplicity exponent word for each Apéry value; its divisors
are canonical Apéry words, since restoring the subtracted
letters preserves lexicographic order and cannot repair a
violation of the Apéry property. All ranks are at most six
as every primitive weighs at least m and the maximum Apéry
value c+m-1 is below 7m. Discard the below-conductor values
and all repeated-letter canonical words. If a word repeats a
letter, deleting one copy gives a below-conductor parent that
still contains that letter. Each such parent affords at most
six possibilities; together with the below-conductor values
we discard at most 7n<41m/e rows.

For a retained rank-r family of fraction f_r, r>=2, all
one-letter deletions are genuine canonical Apéry values below
c. Ordering its squarefree labels yields an ordered family of
size r! f_r m, whose coordinate projections each have size
(r-1)! times the true shadow count p_r. Finite Loomis–Whitney
and ep_r<=en<c imply
```text
 f_r < b_r (m/e^r)^(1/(r-1)),    b_r^(r-1) = r! (Q/r)^r.
```
Exact uniform upper coefficients at Q<=29/5, for r=2 to
6, are 17, 33/5, 5, 4, 18/5.

Use the verified rational upper bounds
x=.0008 >= e^(-1/2), y=.029 >= e^(-1/4),
and z=.000074 >= e^(-2/3) throughout the declared e range.
If m<=e^(3/2), all higher-rank rates sum to less than 37x.
So rank one has fraction greater than .96; its capacity then
gives m<2e. Reapply the same rates: the higher ranks cost less
than 74/e, so f_1>1-115/e. In particular f_1>1-3/625.

Now take e^(3/2)<m<=e^(5/2). Lower ranks have loss less than
e/m<=x, rank three loss less than (33/5)y, and all higher
ranks cost less than (5+4+18/5)x because their exponents
are at least 1/2. Thus f_2>.79. Its true squarefree capacity
and ordinary first-shadow bound give
```text
 1/25 < m/e^2 < 16/25.
```
Indeed the lower bound is (2/Q)^2 f_2/2 and the upper bound
at most 1/(2 f_2). Now lower-degree loss is less than 25/e.
Reinsert the sharper upper R=m/e^2 into the genuine rates:
rank three costs less than (33/5)(4/5)x, rank four less
than 5*(87/100)z (R^(1/3)<87/100), and ranks five and six
together less than (4+18/5)xy since their exponents are at
least 3/4. Including 41/e, the total loss is strictly less
than eta=3/625. Thus f_2>1-eta.

## Rank one and the exact conductor multiple

If the true retained rank-one share is greater than 1-eta,
then e>(1-eta)m. For Q>5 the multiples of m already give
n>=6, contradicting en<c because 6(1-eta)>29/5. At Q=5
the same applies if any nonmultiple of m lies below c.
Otherwise all nonmultiplicity primitives weigh at least c.
None of the m-1 nonzero Apéry values can be decomposable:
a representation using at least two nonmultiplicity
primitives would weigh at least 2c>c+m-1, and no Apéry
representation contains m. Hence e=m and n=5, again en=c.
No use is made of rounding Q at the exact multiple.

## The actual rank-two pair graph

Let its d used distinct primitive labels be the vertices, each
with integer height h_a=ceil((c-a)/m)>=1. The actual Apéry
pair tops give N=f_2 m distinct unordered edges; both
parents are below c. For any edge a,b with top w=a+b,
```text
 h_a+h_b >= ceil((2c-w)/m) >= 5,
```
because w<c+m and Q>=5. Across distinct used primitive
residues their h_a translates by nonnegative multiples of m
are disjoint and below c, so n>=sum_a h_a. To relax only
upwards the allowable edge count, replace heights >=4 by
4. This preserves the necessary edge sum >=5, since its
other endpoint has height >=1; it can only lower the
residue-budget cost.

Let a,b,c0,d0 be the four population fractions of heights
1,2,3,4 (total one), t=a+b, and let
```text
 A = 1-t^2-2*a*c0,        H = 3-t-a+d0.
```
Then 2N<=d^2 A: missing pairs include all among heights 1
and 2, and all between heights 1 and 3. Counting directed
pairs including diagonal only enlarges the bound. Also
sum h_a>=d H.

For lambda=1457/250=5.828 we have 2H>=lambda A. At fixed
t,a the expression 2H-lambda A is affine in d0, so check
the endpoints d0=0 or d0=1-t. At d0=0, direct multiplication
gives
```text
 H*(1-t^2) - (3-t)*A = a*(1-t)*(5-3*t) >= 0.
```
If t=1 then A=0 and there is nothing to prove. Otherwise
2H/A (where A>0) is at least 2*(3-t)/(1-t^2), and
```text
 2*(3-t)-lambda*(1-t^2)
 >= 6-lambda-1/lambda > 0.
```
At d0=1-t, H=4-2t-a>=4-3t and A=1-t^2. Here
```text
 2*(4-3t)-lambda*(1-t^2)
 >= 8-lambda-9/lambda > 0.
```
These completions of the square hold on the full real
interval, not merely selected population types. In
particular n>=d H>=lambda N/d. Since e>=d,
```text
 en >= lambda N > lambda*(1-eta)m > (29/5)m >= c,
```
contradiction. The pair-graph relaxation's first endpoint
has infimum 3+2*sqrt(2), attained by its matching proportions
of heights two and three (not claimed to be a semigroup
extremizer).
