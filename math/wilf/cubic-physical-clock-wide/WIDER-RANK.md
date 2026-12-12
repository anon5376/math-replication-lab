# Replacing the cubic rank-entry multiplicity bound by 110 m <= e^4

The following finite algebraic bootstrap gives exactly the same
retained cubic family used in the earlier two-clock and protected
middle-clock proofs. All later parent/time inequalities in those
proofs use only that family and the unchanged lower end m>e^(5/2);
they do not use their earlier upper bound e^(13/4).

Suppose e>=3*10^8, 5 <= Q=c/m <= 29/5, 110 m <= e^4, and Wilf fails.
For m<=e^(5/2), use the already proved actual rank-one/pair theorem.
Otherwise use the same canonical squarefree sieve appearing in
dependencies/protected-middle/PAIR_PROOF.md. Its entirely finite sieve
loses less than 41m/e repeated/below-conductor entries including
the rank-zero entry; words of ranks one and two cost at most e^2/m
as a fraction. No retained rank exceeds six. For ranks 4,5,6 choose
uniform whole-Wilf-budget first-shadow coefficients 4.74,4,3.6, so
`f_r < b_r (m/e^r)^(1/(r-1))`. Given m<=e^4/110 and e>=3*10^8
this bounds their respective shares strictly by
```
 .9894, .00939, .000574.
```
The exact strict tests are raising to powers 3,4,5, respectively.
Together with lower ranks and the sieve they leave genuine rank
three fraction f3 > 1/2000. This is only an initial point; it is
not adequate by itself for the later clock proof.

All retained cubic words use distinct squarefree triples, so
(f3*m <= binom(e-1,3) < e^3/6), yielding
(R_3=m/e^3 < 1000/3). Now use this new bound in the same
whole-budget shadow bounds. Since R_3^(1/3)<7, R_3^(1/4)<5,
R_3^(1/5)<4, a strict upper bound on the noncubic fraction is
```
 41/e + .000058
      + 5*7*.0015 + 4*5*.000058 + 3.6*4*.000009 < .10.
```
The explicit rational upper bounds .0015,.000058,.000009 for
e^(-1/3),e^(-1/2),e^(-3/5) are checked at e=3*10^8 in rank.py.

We have recovered f3>.90. Starting at precisely this point, repeat
the unchanged second step of TWO_CLOCK_PROOF.md: capacity and the
ordinary cubic shadow give .01<R_3<1/(6*.90), the genuine degree-two
first shadow spends more than 3*.90 of the normalized Wilf budget,
and distinct genuine higher-rank first shadows each spend less
than 3.1. Reinsert the sharper R_3 into the formula for the ranks
and the refined lower-degree count to obtain exactly f3>1-.002,
using that predecessor proof's explicit constants. The first
part of that proof is no longer the source of the rank entry.

Every clock argument now applies unchanged on the declared
exterior subintervals as well as the new closed cubic connector.
This is an actual multiplicity condition, not a point grid and
not a claim about larger quartic/mixed-rank multiplicities.
