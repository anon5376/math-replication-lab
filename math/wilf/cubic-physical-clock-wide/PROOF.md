# A finite cubic clock packing closes the entire conductor band [5, 5.8]

**Theorem.** A numerical semigroup with embedding dimension
e >= 300,000,000, multiplicity 110 m <= e^4, and actual conductor
ratio 5 <= Q = c/m <= 29/5 satisfies Wilf's inequality e n >= c,
where n counts semigroup elements in [0,c). The interval is closed.
This is not an all-multiplicity theorem and makes no separate claim
for Q < 5.

The authenticated predecessor in `dependencies/protected-middle/`
proves the two exterior conductor bands [5,109/20] and [5551/1000,29/5],
and the elementary pair band m <= e^(5/2) for the entire interval.
The original rank proof there requires the narrower upper multiplicity
bound e^(13/4). The independent finite bootstrap in `WIDER-RANK.md`
repeats the canonical sieve with the broader bound 110 m <= e^4 and
recovers the same conclusion: a putative counterexample with
e^(5/2) < m <= e^4/110 has more than (1-eta)m genuine retained
canonical squarefree cubic Apéry tops in [c,c+m), with eta=1/500.
All typed clock arguments in the exterior subintervals only use this
cubic concentration and the same lower end m>e^(5/2). The proof
below closes the missing closed connector [109/20,5551/1000] in
this full cubic multiplicity band.

## True edge heights and single-clock support

Let d=e-1, the number of primitive labels other than m. Each retained
top w has a canonical cubic word in these labels and distinct letters.
Its three degree-two canonical parents are in the Apéry set and below
c, with distinct residue costs over distinct parents. The inherited
canonical order is compatible with deletion, so a pair defined by
the two labels represents its canonical parent. If p is a parent, its
chain below c contains h(p)=ceil((c-p)/m) elements; consequently
n >= sum_p h(p) over the distinct used parents. Here 1 <= h <= 4
because p>2m and Q<6. Write u=(w-c)/m in [0,1). For each deleted label
g_i=a_i/m, its precise remaining-parent height is h_i=ceil(g_i-u).
In particular h_i=1 implies the completion is an L label, with g_i<2.
The same u is used by all three parents and
```
  g_1 + g_2 + g_3 = Q+u.
```

Split the primitive population into S (1 <= g < 7/4), T (7/4 <= g < 2),
and H (g >= 2). Write L=S union T, and let a be the L fraction and s
the S fraction within L. All labels actually used by a retained top
satisfy g <= 29/5, since g<Q+1-2<29/5. Work with closed endpoints
outwardly. For a conductor box [ql,qr] and fixed types and heights,
intersect each type interval [w_i,v_i] with
[u+h_i-1,u+h_i]. Denote the resulting ends by
`L_i(u)=max(w_i,u+h_i-1)` and `H_i(u)=min(v_i,u+h_i)`.
A necessary condition on u is
```
  L_i(u) <= H_i(u) for each i,
  sum L_i(u) <= qr+u,        sum H_i(u) >= ql+u.
```
On each affine piece all the inequalities are linear over the exact
rationals. `core.py` forms their complete union, with no time samples.
Partition [0,1) into the resulting open cells and endpoint singletons.
An open cell of length b contains at most (b+1/m)m actual tops because
the integer w values are distinct; a singleton contains at most one.
This is at most b+10^-9 as a fraction of m, since m>e^(5/2).
Cells and singletons use one clock, not separately available
time budgets for the three parents.

## Necessary finite packing rows

If a<=11/20, price every height>=2 incidence 2 and each height-1
incidence 1/a (no such incidence when a=0). Each actual parent pays
at most d h: height-1 completions must be L, while every parent
has at most d completions. A triangle has at most two height-1
parents: all LL parents have h>=2; if an H label occurs, the
opposite parent cannot have height 1. Thus each triangle receives at
least min(6,2+2/(11/20))=62/11. Multiplying by (1-eta) exceeds 5551/1000.

Otherwise, use a parameter box for (Q,a,s), with its coordinate
ranges including the true values. If the upper/lower a bounds are
ar/al and upper/lower s bounds sr/sl, the three real primitive
fractions are bounded above by (ar*sr, ar*(1-sl), 1-al),
called p_S,p_T,p_H. From genuine cubic first-shadow and f=N/m>1-eta,
```
 m/d^3 >= m/e^3 > (3/Q)^3 f^2/6 > 1/39.
```
For completeness, write N=binom(x,3). Lovasz's shadow bound gives
at least binom(x,2) distinct degree-two parents. In a counterexample
this is less than Qm/e, so x-2>3fe/Q. Apply binom(x,3)>(x-2)^3/6
and divide by f; the last strict inequality is checked exactly in
`core.py` with Q=5551/1000 and f=1-eta.

For each pair type and integer height, use the variable y equal to
d/m times its number of distinct used parents. Use the variable x
equal to 1/m times the number of retained tops of a given triple
type, three true deletion heights, and one shared time cell.
These outgoing x variables count retained tops, not separate
copies of each top. Necessarily:
- A parent of fixed pair type and height has at most p_t d
  completions of type t. Summing such incidences gives at most
  p_t y, charging a repeated deletion type with the correct
  multiplicity.
- For pair types i,j the sum of y over heights is at most
  39 p_i p_j/(1+[i=j]); for each triple type the total x is at
  most 39 times its population product divided by its repeat
  factorials. Both are ordinary squarefree label capacities.
- Each clock cell uses at most its actual length plus 10^-9.
  Total retained top mass exceeds 1-eta.
- LLL tops have u<6-Q because each of their weights is <2.
  The total such mass is at most 6-Q. An LLH top with both
  crossing parents of height 1 and LL parent of height 2
  has u>=(Q-4)/2: each L label is <=1+u and their sum is >=Q-2.
  There are at most (6-Q)m/2 such tops. Using ql in these two
  right sides is an outward relaxation on a box.
- The optional cost-100 dummy variable is exactly zero for
  every genuine model. It is only an aid for finding dual
  certificates and has no structural interpretation.

Let C have costs h on the y variables and zero on genuine x.
The actual objective C dot v is at most dn/m, which is <Q
if Wilf fails. All preceding outward rows have the form A v<=B,
v>=0. If a certificate vector z<=0 satisfies A^T z<=C and
B dot z>qr, then C dot v >= v dot A^T z >= B dot z > qr >= Q.
This rules out the actual counterexample. The dual is checked
exactly, including the cost-100 dummy column.

## Finite coverage and replay

`check.py` needs only Python 3's standard library. It reconstructs
each entire model from its exact rational box, not a saved matrix.
The two static JSON trees split the root Q interval into two closed
halves and then bisect one of (Q,a,s) at each internal node, so their
terminal cells cover all of the stated domain. At every leaf the
checker validates signs, every cost inequality, and positive strict
margin in exact fractions. No floating feasibility result, HiGHS,
or external solver is needed to replay. A proposal script is not
part of the trusted arithmetic or the archive. Run `python3 -B replay.py`
to authenticate and check both the connector and the original exterior
interval/cubic concentration package. The geometry and incidence
proof above, not the solver transcript, licenses passing from the
certificate to actual semigroups.
