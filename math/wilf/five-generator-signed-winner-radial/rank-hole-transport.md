# Rank-hole and paid endpoint transport lemmas for five generators

This note gives the supporting actual-rank lemmas for the [linear conductor reduction](linear-conductor.md). For the physical head and first-failure arguments see the [signed-winner proof](README.md).

## 1. Rank holes in any genuine e=5 Apéry section

Let D be the hereditary lex/cost canonical section on four nonmultiplicity generators, let R=max |x| over D, and let h be the minimum degree of a missing word. Every unit belongs to D: a minimal generator cannot be decomposed by m or represented by other generators. If R=1, D consists of 0 and the four units, m=5, and W_5=4H−sum a_i−6≥0 because the four distinct nonnegative numbers H−a_i sum to at least 6. Thus R≥2 for a negative example.

A minimal missing word z has a true canonical winner y of the same residue with support disjoint from z. If two distinct minimal missing words with the same winner have overlapping supports, their nonzero signed difference parts are proper true subwords and have the same residue, impossible. Consequently for a specified winner their losing supports must be pairwise disjoint. There is at most one full-support minimal missing word, and its winner is 0.

**Lemma.** D is not the full standard rank ball B_R={x∈N^4:|x|≤R} for any R≥2.

* If R≥4, the rank R+1 layer contains binom(R,3)>1 full-support words, all minimal missing if B_R=D, impossible.
* If R=2, m=15. The four minimal missing triple-support words have degree 3, one per complementary axis, and have pairwise overlapping supports. Their possible winners have support on their respective complementary axis or are 0. If one of the four uses 0, none of the 12 two-support minimum absences can use 0, as any pair meets any triple. Their nonzero winners must all be distinct: distinct pair supports either meet or are complementary, and a common winner of complementary supports could only be 0. Also no pair can use one of the other three triples' nonzero winners because the supports meet. This would require at least 15 nonzero words in D, which has only 14. Hence all four triple winners are p_i e_i with p_i∈{1,2}. Writing S_a=sum a_i gives S_a≡(p_i+1)a_i mod 15 for each i. At most one p_i can be 1, since multiplication by 2 is invertible and the a_i have distinct nonzero residues. If all four p_i are 2, the sole congruence modulo 5 for all their residues has only three lifts modulo 15, impossible. If exactly three are 2, they are the three lifts x,x+5,x+10, whose sum is congruent to 3x=S_a. This leaves the fourth residue 0, again impossible.
* If R=3, m=35. The single full-support word (1,1,1,1) uses 0. For each complementary axis i, the three minimal missing words of support on the other axes must then use e_i,2e_i,3e_i exactly. For a two-axis support, its three minimal missing words cannot use 0 or any of the pure winners: their supports intersect any triple. Hence they exhaust the three positive two-coordinate true words on their complementary support. Now the minimal missing pure-axis word 4e_i cannot use any already assigned pure or double winner: if that winner avoids i, its associated missing support meets i; if it contains i, winner and 4e_i would not have disjoint supports. It therefore must use the only possible true triple winner, the sum of the complementary three units. Thus 4a_i≡S_a−a_i mod 35 for each i, forcing all four a_i to have the same residue mod 7. The full rank-3 ball sees at most four residues mod 7, contradicting coverage of Z/35Z.

This argument uses neither the physical equality of generator weights nor an LP relaxation. In particular 2≤h≤R in every e=5 section with R≥2.

For each true x and i, let b_i(x) be the true endpoint of its i-fibre, and define

    T_R = sum_{x,i} [R−|b_i(x)|],  tau_R=T_R/m.

This is an unweighted rank charge on the *same* actual tile. First, a minimal absent z of degree h immediately contributes h(R−h+1)≥R to T_R: each blocked i predecessor repeats z_i times in its fibre. Second, an exact missing-side identity is available. For an absent x∈B_R let q_i(x) be the first absent exponent on its i-fibre within B_R, equal to the minimum z_i among minimal absences z≤x. Along an orientation with other-coordinate rank u, if the first missing exponent is k≥1, the repeated true endpoint charge is k(R−u−k+1), precisely k times the number of missing cap words of that fibre. Fibres with k=0 or with no missing x contribute zero. Summing gives exact equality

    T_R = sum_{x∈B_R\D} sum_i q_i(x).                       (1)

The average first-failed-coordinate proof in the companion applies to these integer rank weights, giving

    h≥1+(2/5)(R−4 tau_R).                                  (2)

It uses only the actual downward set, regardless of which weights made it canonical.

**Quantitative rank gap.** For R≥2, tau_R≥1/500. For R≥120, tau_R≥1/125.

For R≤19, T_R≥R and m≤binom(R+4,4) give the first claim: the latter binomial divided by R is increasing and at R=19 is smaller than 500. Otherwise suppose tau_R is below the desired threshold; either threshold and (2) imply h>2R/5. Set L=floor(3R/10). Along a fixed axis i, there are binom(L,3) full-support words of rank R+1 whose other three coordinates have sum at most L. At most one can be minimal missing. Each remaining such word has a missing immediate parent at rank R, still with other-coordinate sum ≤L. Each parent supports at most four children. For every distinct such missing parent x, q_i(x)≥h−L since the other coordinates total ≤L and all minimal missing words have rank at least h. Use (1) and sum over all four orientations; each uses independent oriented endpoint charges. This gives

    tau_R ≥ (binom(L,3)−1)(h−L) / binom(R+4,4).           (3)

This count distinguishes *actual* missing parents and uses uniqueness only for the full-support minimal absence, not for all minimum absences.

For 20≤R<50 substitute h−L>2R/5−L in (3), giving >1/500 by the exact 30-case check. For R≥50 use L−2≥.24R, h−L>.1R and binom(R+4,4)≤(1.08R)^4/24: the same lower bound exceeds 1/500. For R≥120 the sharper product lower bound for binom(L,3) uses the three factors (.3−j/120)R for j=1,2,3; the denominator uses (1+j/120)R for j=1,2,3,4. Allowing for the subtraction of 1 by subtracting 1/120^3 on the normalized numerator still gives >.00837>1/125. This proves both claims.

## 2. Real transfer along a heavy direction forces a narrow physical spread

Use the companion's physical notation H=max_D w, A=a_1>m, S_a=sum a_i, tau=4H−5 E w, and t=(tau+1.5 S_a)/(H+S_a). Negativity gives tau<1.5m. The physical angular result is t>.0221. Let rho=E L_1/H, where L_1 is the physical length of each true first-axis fibre, repeated at each of its words. With delta_1 its repeated endpoint slack, the physical fibre identity gives

    rho = 2/5+(2 tau/5−2 E delta_1)/H ≥ 2/5−1.6 tau/H.

For a j with d=a_j−A>0, call a first-axis fibre good if its endpoint u has u_1≥1 and delta_1(u)<d. Then u−e_1 is a true word and u−e_1+e_j has weight H−delta_1+d>H. Thus u−e_1 is a genuine blocked j-edge, of head slack delta_1+A≥A. Different good fibres have different predecessors, hence different oriented j-edges. A first-axis fibre has at most R+1 words, where R is the actual maximum rank. Markov's inequality and 0≤L_1/H≤1 show that the good fibres carry ≥rho−tau/d of the uniform word mass: the L_1/H expectation of the bad nonzero-length fibres is at most Pr(delta_1≥d)≤tau/d, and zero lengths contribute nothing. Therefore

    tau ≥ A (rho−tau/d)/(R+1).
    d ≤ tau/[rho−tau(R+1)/A] whenever the denominator is positive.    (4)

This uses actual weighted incidence rather than per-column marginals; even if the endpoint maps to a different rank on transfer, its true j-edge is counted once with its correct nonnegative multiplicity.

Let Delta=a_4−A. An endpoint of rank s≤R has true slack at least A(R−s)−s Delta, since there is a true word of rank R. If A>R Delta, this is at least (A−R Delta)(R−s) for s<R; when s=R the same lower bound is zero and follows from slack nonnegativity. Summing over all repeated endpoint slacks, and adding the trivial case A≤R Delta, shows universally

    A ≤ R Delta + tau/tau_R.                               (5)

No equal-weight assumption on the canonical section is made.

The independent rank-ball residue controls and numerical checks can be reproduced with `node check_e5_rank_holes.js`.
