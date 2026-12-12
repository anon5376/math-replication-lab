# Wilf's conjecture at multiplicity 44 and embedding dimension five

**Theorem.** Every numerical semigroup of multiplicity 44 and embedding dimension five has $W=5n-c\ge9$, where $c$ is the conductor and $n$ counts its elements strictly below $c$. This is an all-conductor result at this single multiplicity and embedding dimension. It is not a global Wilf proof, nor a claim of the sharp normalized margin.

## Finite cover of the true infinite price domain

Let $A_1<A_2<A_3<A_4$ be the non-multiplicity primitives; their residues mod 44 are nonzero and distinct. If an omitted-axis route of the same residue cost no more than the corresponding primitive, adjoining a nonnegative multiple of 44 would give a genuine decomposition; hence all true primitive inequalities are strict.

Write $g=\gcd(A_1,44)$ (not numerical semigroup genus here), and $j$ for the first prefix spanning $\mathbb Z/44$. Then $g\in\{1,2,4,11,22\}$. A unit reindexes residues to make the first residue $g$: solve modulo $44/g$ after dividing by $g$ and extend the inverse to a unit by choosing it nonzero on any prime factor of 44 not present in $44/g$. Reindexing residues never changes actual costs. Separately divide actual costs by $A_j$; earlier costs are between zero and one, the anchor cost is one, later costs are at least one. Each later cost has a finite upper cap given by the unit-price shortest path in the full prefix. This does not assume cheapest-only reachability. The virtual maximum is at least one since some residue is outside the preceding subgroup. Included virtual endpoints only enlarge the actual physical domain.

If $D,T$ are the normalized maximum and sum, $B=4D-5T/44$, and $C$ is the physical maximum, then $C=A_jD$ and $W=A_jB-129/2$. The genus identity used here follows by counting gaps in each residue string modulo 44. Actual compact lower bounds on $C$ or $A_j$ come from independent calculations at real residues with actual integer lower costs; these do not confuse rotated residues with physical prices. When bounded-price extrema do not have to be genuine, monotonicity still yields a lower bound; an actual primitive equality witness certifies exactness.

The projective boxes use exact upper labels $v_r$ and lower corner maximum $D_l$. The true mass is at most $\sum_r\min(D,v_r)$, and $D\ge D_l$. The cases use a convex clipped-mass affine lower score to certify a virtual ratio or a scale-sensitive bound on $A_j B$. In the latter branches, a compact bound $C\ge C_0$, an absolute anchor bound $A_j\ge H_0$, or a cheapest-price bound $A_1\ge a_0$ gives three possible sufficient inequalities for $A_jB\ge K$:
$$
C_0B\ge K D,\qquad H_0 B\ge K,\qquad a_0 B\ge K (A_1/A_j).
$$
Cases using only two of these retain the stated subset of tests. A uniform projective $1/3$ floor is false in the cheapest-gcd-4 ranks two and mixed three: these branches are certified using absolute scale rather than such a floor. For example the independent genuine family $\langle44,48,44k+2,44k+45,44k+47\rangle$ at $k\ge12$ has positive $W=11k+726$ and $W/c\to1/4$, not a counterexample. The separately checked residue-cap and compact arguments supply certificate inputs, not counts of semigroups.

Finite arithmetic is exact. Each subdivision retains two closed children covering their parent. Omission tests at upper corners safely reject nonprimitive boxes or tighten prices. Cyclic labels are calculated on all gcd cosets, and infinite omitted labels stay infinite until reachable. Independent residue shortest-path checks, actual direct membership, and in some rank-last boxes exact quotient/coset identities validate the associated pieces. Finite boxes are covers of real intervals, not samples from unbounded heights.

## Exhaustive partition and lower bounds

Rank-four counts below sort the two unmarked earlier residue slots; the gcd11 and gcd22 rank-four replays retain both physical slot orders, so process twice these counts. At rank two, later residues are sorted but not their prices. All physical lifts are covered by residue reindexing.

| Cheapest gcd | Rank 1 roles | Rank 2 roles | Rank 3 roles | Rank 4 roles | Lower bound on $W$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 11,480 | 0 | 0 | 0 | 9 |
| 2 | 0 | 18,040 | 17,600 | 4,180 | 10 |
| 4 | 0 | 18,040 | 17,600 | 4,180 | 12 |
| 11 | 0 | 32,800 | 3,200 | 40 | 26 |
| 22 | 0 | 16,400 | 20,800 | 4,220 | 36 |

The gcd4 rank-three split is essential: the original row's explicit hypothesis $A_2\equiv0\pmod4$ covers 7,920 roles, and the mixed $A_2\equiv2\pmod4$ branch covers the remaining 9,680. The earlier row's language about the “whole” slice is to be read only under its stated pre-anchor subgroup hypothesis; both are replayed here. Gcd4 rank four splits into 792 pre-anchor gcd4 and 3,388 pre-anchor gcd2 roles. Gcd2 rank four pairs odd anchors by a unit fixing even residues. Nonunit rank one is impossible, and true gcd 1 of the full generator set forces some first spanning rank. These alternatives exhaust all actual semigroups in the theorem.

## Exact replay inventory

Place these frozen proof sources in the same directory and run `node wilf-m44-e5-projective-theorem-20261211.mjs`. The runner verifies every input SHA-256, executes the exact check, and asserts each branch-specific ledger and the split denominators. The [index-four rank-last note](anchor-last-index-four.md) gives the analytic subcase. `python3 check_role_partition.py` independently checks the support partition and both composite gcd-four splits. The runner SHA-256 is `eed5af5c291e91b12d3c6518daf1953319ac5c6acd883887b81e549675f394a1`.

- `wilf-m44-e5-nonunit-anchor-20261211.mjs`: `086d07b853cf873cf6cb0f5258b174ffb9ba9ae57496ed67a2feb3fa0e7897ae`
- `wilf-m44-e5-g2-first-spanning-rank2-20261211.mjs`: `065f1248db8be86b79b4fd3bfd6ad7d9c67ea6eaa3d59fe57732369c069eab9e`
- `wilf-m44-e5-g2-first-spanning-rank3-20261211.mjs`: `16ebd21f493383f0fbf681ada88772bcfd6f3e47d1f9ae01b6435eff1304126c`
- `wilf-m44-e5-g2-first-spanning-rank4-20261211.mjs`: `c7a2d71735da821873921b649a0713844df2e47f4d35f3dd512e28899fb5bab2`
- `wilf-m44-e5-rank3-compact-and-g4-subgroup-20261211.mjs`: `0e04ae141168bef0d57e09f0efa1cd275c4f9587701ff95d1d6e505896f7161e`
- `wilf-m44-e5-g4-first-spanning-rank2-hybrid-20261211.mjs`: `9d1b3283ba29d11f123c98fd6673263703166dd768d6fc3281650cc2c7a43eac`
- `wilf-m44-e5-g4-first-spanning-rank3-20261211.mjs`: `57c4e4416e0072c0be058074a32cb22649ff4ca91a952c3e0ef349151e5a676c`
- `wilf-m44-e5-anchor-last-g4-20261211.mjs`: `44c1eb708f312bb09d9237c00fa6536d084cdc84ddaeab23010a76ef85bc8fdf`
- `wilf-m44-e5-g4-first-spanning-rank4-mixed-20261211.mjs`: `62d6aa165b4063f58220d79aaeb2b41bb5964c4891098eb912d82c26f1c6a3eb`
- `wilf-m44-e5-g11-g22-ordered-compact-20261211.mjs`: `05b3f981b571ce21edeafbca593530a7a92f7c08cf33aadd0ea7fe6fdce73df0`
- `wilf-m44-e5-g22-slice-theorem-20261211.mjs`: `db28265bbc00bdbc33d25601635132474f189c5c3140f17f8f2f99573afea9db`
- `wilf-m44-e5-g11-slice-theorem-20261211.mjs`: `2b62d203e5be0f017569b47a2c180f2610b99f101bd6754b04f632ef17fd47b3`
- `wilf-m44-e5-g1-slice-theorem-20261211.mjs`: `27e9e31e349e78833bf2232a91baf8e1973e7220f5df2bf10854fbbc3d496ff3`
- `wilf-m44-e5-g4-first-spanning-rank3-mixed-20261211.mjs`: `86072af18f159c1a989749496586c46d6b4ed51fbe646b38e08b767ad87daafe`
