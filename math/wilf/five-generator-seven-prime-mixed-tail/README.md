# Seven-prime Apéry tail exclusion for heights (k,k,k,2k)

Let $m$ be one of the primes in the table. Take four pairwise distinct nonzero residues $r_i$, and the given generators $m$ and $mk+r_1,mk+r_2,mk+r_3,2mk+r_4$. If these are the five actual minimal generators and $k$ reaches the listed threshold, then $W/c\ge609/2122$, and in particular $W\ge0$. No conductor ceiling is assumed. This does not cover smaller $k$, offsets, or general independently changing heights.

| $m$ | Marked unit classes | Physical supports before minimality | Sufficient $k$ | Minimum limiting ratio |
|---:|---:|---:|---:|---:|
| 37 | 6545 | 235620 | 9 | 125/185 |
| 41 | 9139 | 365560 | 12 | 120/205 |
| 43 | 10660 | 447720 | 14 | 120/215 |
| 47 | 14190 | 652740 | 13 | 135/235 |
| 53 | 20825 | 1082900 | 19 | 130/265 |
| 59 | 29260 | 1697080 | 12 | 211/354 |
| 61 | 32509 | 1950540 | 14 | 204/366 |

## Proof and replay

Unit multiplication taking the heavy residue to 1 is unique. Choose the remaining three residues as an unordered triple. Compute the weighted auxiliary distances $D_r$ with edge costs $(1,1,1,2)$, and set $H=\max_rD_r$, $S=\sum_rD_r$. In a physical lift the actual Apéry label $w_r$ satisfies
$$mkD_r\le w_r\le(mk+m-1)D_r,$$
because an auxiliary minimizing word has at most $D_r$ letters and each physical residue is at most $m-1$. So $c\ge mkH-(m-1)$ and $g\le kS+(m-1)S/m-(m-1)/2$. For $R=609/2122$, use $W-Rc=(4-R)c-5g$ to obtain
$$W-Rc\ge k[(4-R)mH-5S]-(m-1)[3/2-R+5S/m].$$
The replay checks positive slopes and takes the maximum integer ceiling of constant divided by slope, clearing denominators exactly. The last column reports the minimum $4-5S/(mH)$, not a positive finite-height optimum. Physical lifts are not identified by their actual Apéry costs. There are 123,128 normalized supports and 6,432,160 physical supports across the table, not that many individually enumerated semigroups.

A degree tie is not a redundancy test. For example at $m=34$, light residues $2,20,23$ and heavy residue $9$ have a two-light virtual tie $20+23\equiv9$. In physical values, $(34k+20)+(34k+23)=68k+43>68k+9$, and the other two-light sums do not land in the heavy residue. This tie cannot justify dropping a support.

Run `node verify.js`. An independent weighted bitset first-arrival enumeration agreed with the Dijkstra orbit counts, limit ratios and sufficient thresholds.

