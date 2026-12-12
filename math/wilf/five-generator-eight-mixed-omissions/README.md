# Five generators: eight mixed minimal Apéry omissions are necessary

**Theorem.** If a numerical semigroup with five minimal generators and multiplicity $m\ge31$ violates Wilf's inequality, then its canonical Apéry section has at least eight mixed minimal omissions. This rules out exactly seven in addition to the [symbolic result for at most six](../five-generator-depth-and-mixed-omissions/README.md). It is not a proof of Wilf for five generators.

Choose the lexicographically least factorization of each Apéry minimum in four nonmultiplicity generators, so the resulting section is hereditary. A mixed minimal omission is a coordinatewise-minimal exponent vector outside the section with at least two nonzero coordinates. Let $H$ be the largest physical Apéry value and $\overline w$ their mean. By the companion depth proof, any negative case in this range has $H\ge6m+6$. Therefore it suffices to show $\overline w\le3H/4$ for the remaining profiles.

Every pair of axes must appear together in an omitted word in a negative case. Indeed, if axes $i,l$ form a nonedge, then at any actual point extending both to their individual heads remains feasible: any omitted word dividing the combined extension would need a positive threshold on both increments, as neither one alone triggered an omission. Choose a scan axis $j$ different from $i,l$. On each actual $j$-fibre of length $\ell$, at level $u$ the two available heads have combined slack at least $H-w(x_{-j},u)\ge a_j(\ell-1-u)$. Their total pays the $j$-weight, so the companion one-axis identity implies $\overline w\le3H/4$.

## Complete partition with seven mixed omissions

An axis's membership is the number of mixed omissions in whose support it occurs. The [scanner lemmas](membership-five.md) show that a negative candidate can only have memberships 3, 4, and 5. The [aggregate width bound](width-cap.md) gives each pure extent at most five. Cases with a membership of five are exhausted by the exact catalogue. Otherwise total support incidence lies between 14 and 16; the only possibilities are seven pairs, one triple and six pairs, one full-support omission and six pairs, or two triples and five pairs. These branches respectively use a symbolic argument or the three remaining exact catalogues.

| Branch | Proof | Exact replay result |
| --- | --- | --- |
| Some membership five | [Proof](membership-five.md), [checker](membership-five.js) | 317,935 nontrivial profiles; 317,761 scanner, 23 small, 151 exact duals |
| Seven pairs | [Symbolic proof](seven-pairs.md) | No computation needed |
| One triple, six pairs | [Proof](one-triple.md), [checker](one-triple.js) | 64,864 profiles; 15,142 small and 49,722 exact duals |
| One full support, six pairs | [Proof](one-full.md), [checker](one-full.js) | 1,047,287 profiles; 471 small and 1,046,816 exact duals |
| Two triples, five pairs | [Proof](two-triples.md), [checker](two-triples.js) | 12,637,667 profiles; 12,637,658 scanner and nine exact duals |

All counts are formal exponent profiles, not claims of realizable semigroups. The proof skips a formal profile only by a verified scanner inequality or cardinality below 31. For residual profiles the checker verifies a nonnegative rational combination of actual roof rows and coordinate positivity, giving four times the literal coordinate sum with right-hand side at most three times the cardinality. Floats propose a row basis; they do not accept a proof.

Run each checker with stock Node.js. The checkers assert the exact coverage counts and exit nonzero for an unresolved profile. There are no external input files. Check file integrity with `sha256sum -c SHA256SUMS`.
