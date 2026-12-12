# A four-parent Fourier bound for Wilf’s inequality at rank five

## Theorem

Let S be a numerical semigroup, m its multiplicity, c its conductor, e its embedding dimension and n the number of its elements strictly below c. Put q=c/m. Then **en ≥ c whenever 32 ≤ q ≤ 1004/25** and either of the following holds:

1. e ≥ 700^6 and e^5/10^6 ≤ m ≤ e^5/114.
2. e ≥ 2^88 and e^5/10^6 ≤ m ≤ e^6/4046.

Both regimes are finite implications; no limiting argument is used. This is not the unrestricted Wilf conjecture. All terminating decimals denote exact rationals.

## Argument and replay

The proof recovers almost all of the Apéry top grid as squarefree quintics. On ordered labels, a cost for rejected completions plus the mean unused fraction of a four-parent height is less than .401. Entropy gives a lower bound on the first term; a trigonometric polynomial on the **unconditioned** parent distribution, evaluated using the fifth-power constraint from the grid, gives a lower bound on the second. Their sum is greater than .401. No independence after conditioning is required.

Run with a standard Python 3.10+ interpreter, without optimization:

```sh
sha256sum -c SHA256SUMS
python3 -B audit.py
python3 -B independent.py
python3 -B controls.py
```

Only `audit.py` is needed for the arithmetic of the proof. It uses 2,049 rational grid knots and a degree-20 positive coefficient test. The redundant `independent.py` checks the harmonic polynomial using a different angle approximation, a complex multiplication recurrence and 5,001 knots; it replaces the coefficient argument by direct bounds over 2,300 closed intervals and repeats finite-regime and entropy checks. The control examples are supplied separately. No network, external solver or data files are needed.

## 1. Deterministic rank and recovery of the top grid
Suppose en < c. Set H=c+m−1, d=e−1. For each residue select a minimum-weight monomial in the non-m primitive axes g_i, breaking ties by a fixed additive monomial order. The selected set D is a downset by substitution and cancellation; its m weights are the Apéry set with maximum H (c−1 is missing; adding m to any integer ≥c is not Apéry). Put w(x)=Σg_i x_i, p=|x|, h_p=#{x∈D:|x|=p}, H−w(x)=m k_x+u_x with 0≤u_x<m; the u_x permute residues, n=Σk_x by counting translates below c. Write ℓ=m−1−u_0, so c=mk_0−ℓ. Since g_i>m, p≤41.

Let λ_x=Σ_{i:x+e_i∉D}(x_i+1), where e_i denotes the i-th unit vector. For R=5,6 we have
    en−c ≥ Σλ_x k_x − (R−2)m/2 − Σ_{p>R}(p−R)h_p.            (1)
Indeed subtract Σλk from en−c and group incoming edges by their child y to get ℓ plus, for each p=|y|≥1, (1−p)k_y−k_0+Σ y_i k_{y−e_i}. Each term is [u_0+(p−1)u_y−Σ y_i u_{y−e_i}]/m, hence at least −floor(((p−1)(m−1−u_y)+ℓ)/m). Replacing p−1 by R−1 in this debit costs at most (p−R)_+. Extend the new nonnegative sum over all residues. For J=R−1 and h=gcd(J,m), Σ_{t=0}^{m−1} floor((Jt+ℓ)/m)−ℓ=((J−1)m−J+h)/2−(ℓ mod h) ≤ (R−2)m/2 since remainders run h times through the class ℓ modulo h.

Parents of p-words have k≥1. Their total λ is T_p=(e+p−2)b_{p−1}−p h_p, where b_{p−1} counts distinct parents; the subtracted p is weighted incoming multiplicity. These first charges use disjoint source degrees for different p. If h_p>0 and h_p=binom(t,p), then b_{p−1}≥p h_p/t by applying [Eliahou, Theorem 5.10](https://arxiv.org/pdf/1703.01761) to the standard graded monomial quotient whose allowed words are the divisor closure of the p-layer. Thus t≤(p!h_p)^{1/p}+p−1.
For p≥7 we have t≤p(m^{1/7}+1); in either regime e/(m^{1/7}+1)>15000 (raise to the seventh power at the stated e minimum, then use monotonicity). Hence T_p−(p−5)h_p≥14000 h_p, even at p=41.

For the second regime only, if m≥1000e^5 then t_6/e≤(720/4046)^{1/6}+5/e<6/8.0001 and T_6≥2.0001 h_6 (trivial for an empty layer). The layers below 6 have size ≤binom(e+4,5)≤e^5/100≤m/100000. Equation (1) with R=6 now forces en−c>0, a contradiction. In the remaining part of the second regime, t_6/e≤(720000/e)^{1/6}+5/e<1/2500, giving T_6−h_6≥14000 h_6.

For the first regime put x=h_6/m, y=.00011. If x≥y, then (T_6−h_6)/m ≥ f(x)=6x/(A x^{1/6}+B)−7x, where A=(720/(114·700^6))^{1/6}, B=5/700^6. On [y,1], f'≥5/(A+B)−7>0. Since A y^{1/6}+B<6/14007, f(y)>14000y>1.5, impossible by (1) with R=5. Therefore x<y, and substituting y in the denominator gives T_6−h_6≥14000 h_6.

In either remaining case (1) with R=5 implies Σ_{p≥6}h_p<1.5m/14000 and leaves Σ_{|x|=4}λ_x k_x<1.5m: all charges spent on degrees ≥5 have disjoint sources. The lower layers through 4 contain ≤binom(e+3,4)≤e^4 words. Bad degree-five words (repetitions or k>0) number ≤10e^4+n≤(10^7+41)m/e<10^{−10}m by a union bound on repeated slots and en<c. Consequently the N good, squarefree degree-five k=0 words satisfy t=N/m>1−y=.99989; their distinct weights lie in [c,H]. They omit fewer than ym of its m sites.

## 2. Exact costs, means and true heights
Take five iid uniform raw primitive labels in [d]. Let G mean an ordering of a good monomial. Its probability is a=120N/d^5. For an ordered four-parent define C as the actual conditional probability that a fifth raw label completes it to G; call it active if C>0. Unless specified raw, expectations below condition on G. For the fifth label put X=(g+1/5)/m, and define X_i likewise. Let U=(H−w)/m, V=X+U=q+1−Σ_{i=1}^4 X_i, K=floor(V), T=1−{V}. Then K=k_parent≥1 exactly (shifting an integer numerator by 1/5 cannot change a multiple-of-m floor). T is a function of the parent alone, always in (0,1]. The same orientation applies to each deleted label by symmetry; Σ_i V_i=q+1+4U. Also E U≥.5−.0001 by the full m-grid mean and at most ym missing sites. Thus
    E K=(q−4+4E U)/5+E T,   E K≥5.999.                       (2)
For H_j=E[K·1_{K≥j}], we have H_j≥5.999−(j−1). Also H_7≥.699: at U≥.5 the sum of the V_i is ≥35, forcing some K_i≥7 even at equality. Counting grid points, including the floor when m is odd, gives P_G(U≥.5)≥.5−y−1/m, and (7/5)(.5−y−1/m)>.699.

Define b=E[K(1−C)/C] and F=E log(1/C). Each active unordered parent occurs with 24 orderings. Hence
    b+E K = (d/(5N)) Σ_active k_x ≤ dn/(5N) < q/(5t).
Combining with (2) gives b+E T < .401, using q≤40.16. Also b=(1/(5N))Σ_active k_x(d−#good successors). At each such parent, the number of absent directions is ≤λ_x; present but bad successors contribute at most five incoming incidences per bad degree-five word, with each parent height ≤41. Hence b≤(1.5+205·10^{−10})/(5t)<.301. We never replace actual active-parent completions by independent conditioned labels.

## 3. The entropy threshold without pure-height assumptions
For b_j,F_j restricted to K=j (contributions to the same totals), let D_j=P_raw(X<j+1), r=D_j/(1−D_j). Every true completion of a height-j parent has X<j+1; every true completion of a parent of height ≥j+2 has X>j+1. Therefore
    b_{≥j+2} ≥ r H_{j+2},    F_j ≤ b_j L(r)/j,    L(r)=r log(1+1/r).
The second follows since C≤D_j and L is increasing; use L(0)=0 by continuity. For j=1,…,5 the denominator is nonzero by the positive lower bounds for H_{j+2}. The concave function L is bounded by both 15r/8+1/16 (tangent at 1/15 with slope rounded up, using log 2<.7) and r/2+1/3 (tangent at 1/2 using log 3<7/6). Since r≤.301/H_{j+2}, the first bound gives F_j≤b_j/6 for j=2,3,4; the second does so for j=5. For j≥6, log(1/C)≤(1−C)/C gives F_j≤b_j/j. In particular j≥7 saves at least b_{≥7}/42 over rate 1/6.

For j=1 use r=D_1/(1−D_1). Then b_1≤.301−3.999r and b_{≥7}≥.699r. If 15r/8+1/16≤1/6 we are done. Otherwise the excess F−b/6 is bounded by
    (.301−3.999r)(15r/8+1/16−1/6)−.699r/42 < 0;
the quadratic has negative leading term and discriminant −132034199/12544000000. Thus F≤b/6. By the entropy chain rule, H(labels|G)≥Σ_i H(label_i|all others,G). The two sides equal 5 log d + log a and 5 log d −5F, respectively. Hence b≥−(6/5) log a and a>.77, the latter since log(1/.77)≥46/177>5·.301/6.

## 4. The common-law Fourier-to-clock lemma
For any raw iid law of five labels with real values X and any symmetric event G of probability a>0, suppose q+1−ΣX_i on G is uniform on N distinct members of {0,1/m,…,(m−1)/m}, N/m=t>.99989 and m>12. Let V=q+1−Σ_{i=1}^4 X_i and T=1−{V}. For every integer 1≤k≤12 the full grid character sum is zero. Thus, with φ_k=E_raw exp(2πikX),
    |φ_k|^5 ≤ 1−a+a(1−t)/t ≤ 1−.99988a.
Indeed split the raw five-fold character on G and its complement and bound the good sum by the missing grid; no iid assertion is made after conditioning. The **raw** four-parent character of T has modulus |φ_k|^4 ≤ M=(1−.99988a)^{4/5}.

Use P(x)=.4138+10^{−6}Σ_{k=1}^{12}[C_k cos(2πkx)+S_k sin(2πkx)] with coefficient vectors

```
C = (-141521,-85787,-53391,-43375,-32813,-20325,-13552,-9843,-5933,-3620,-2609,-1148)
S = (-251617,-73767,-34774,-17739,-3063,2061,1613,2143,2155,969,641,633)
```
 They obey Σ hypot(C_k,S_k)≤604000 and P(x)≤min(x,.69) for all 0≤x≤1. Thus for every G as above,
    a E[T|G] ≥ E_raw P(T)−.69(1−a)
               ≥ .4138−.604M−.69(1−a).
This removes non-G words only once, and does not assign their completion probabilities to independent orientations. It is valid even for a fractional-part seam T=1.

## 5. Final incompatibility and continuous certification
For all .77≤a≤1 the exact certificate in `audit.py` proves
    .4138−.604(1−.99988a)^{4/5}−.69(1−a)−.401a+(6/5)a log(1/a) > 0.
This contradicts b+E T<.401 and b≥−(6/5) log a. The proof handles q=32, q=38 and q=40.16 inclusively. Raw 32 and U=.5 make ΣV_i exactly 35; strict K_i<7 would force a strict inequality. No other q-dependent partition was used.

The replay uses Machin's identity, the indicated alternating series and exact rational Taylor floors at i/2048; error <30·10^{−12} per sine or cosine (13 rounded terms, degree-25 remainder ≤4^26/26!, π error <10^{-12}). Linear interpolation costs at most 40Q/(8·10^6·2048²) by the second derivative bound; min(x,.69) is concave. The minimum checked grid gap exceeds .000115 and total error is <.000008. For the last inequality replace log(1/a) by 2(z+z³/3) with z=(1−a)/(1+a)≥0, a lower bound. Move the root term to the right, multiply by 10000(1+a)^3 and raise both sides to the fifth power (odd, hence order-preserving). Substitute a=(77+100x)/(100+100x), x≥0, homogenize and clear 25000^4. All 21 coefficients of the degree-20 difference are positive; the leading term covers a=1.

## 6. Literal semigroup regression controls and falsifier
The auxiliary script `controls.py` constructs and checks small examples; they are not an ingredient of the proof. For S=⟨m,g_1,…,g_5⟩∪[c,∞) the code enumerates every sum of the five labels through H, checks c−1 missing, the Apéry table, primitive axes, unique squarefree weight in its residue, the real K floors and the clock at each deletion. Here w is word weight; the much larger Wilf values are separately printed.
* m=10000, c=383000: w=389476 with K=(8,7,7,7,7), and w=390132 with K=(6,7,8,8,8). The latter crosses K6/K7 by just one integer on each side of the boundary.
* q=38.25: U=.3875 with K=(8,7,7,7,7) and U=.44375 with K=(9,7,7,7,7), plus alternate genuine high configurations at both seams.
* For this test a tail label means X>8. The same no-tail axes (65331,79961,79968,79981,79997) have w=385238 and K=(6,8,8,8,8) at q=37.975, changing to (7,8,8,8,8) at q=38. Thus extending “a K6 parent needs a tail ancestor” even this far below raw 38 is false. The argument above does not use that implication.
* Controls at raw 32 with U=.5 and at raw 40.16 test both edges. These small semigroups are regression tests, not negative candidates nor members of the large-e hypotheses.
