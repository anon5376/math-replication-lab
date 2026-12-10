# Exact Wilf margins for two to four first-layer generators at multiplicity 43

Assume a numerical semigroup has multiplicity $43$ and exactly five minimal generators. The first layer here is the open interval $(43,86)$. The following whole-height minima hold; the minimum of $W$ and the minimum of $W/c$ need not occur at the same semigroup.

| First-layer generators | Minimum $W$ | Minimum $W/c$ | $W$ witness | $W/c$ witness |
|---:|---:|---:|---|---|
| 2 | 128 | 11/25 | $\langle43,45,63,93,110\rangle$ | $\langle43,68,77,132,133\rangle$ |
| 3 | 108 | 66/139 | $\langle43,44,53,54,92\rangle$ | $\langle43,52,79,80,128\rangle$ |
| 4 | 79 | 4/9 | $\langle43,45,48,54,56\rangle$ | $\langle43,47,48,54,58\rangle$ |

## Exact finite coverage

Distinct minimal generators other than 43 occupy distinct nonzero residues. Choose the first-layer residues as an unordered set, then choose the higher residues among the remaining ones. For any higher residue $r$, let $u_r$ be its Apéry label using only the first-layer generators and 43. It is finite since 43 is prime. Primitivity requires the actual higher generator $43h+r$ to be strictly below $u_r$, so $2\le h\le(u_r-r)/43-1$. This finite bound uses no assumption on the conductor. With one higher generator it is also sufficient; the smaller first-layer generators cannot be reproduced, and by the bound neither can the higher one. With two higher generators it is a rectangular superset; a claimed low-margin singleton counts only if deleting either higher generator raises the Apéry label in its own residue above its real weight.

For all three- and four-first-layer cases the replay computes actual Apéry labels by exact Dijkstra and compares margins by integer cross multiplication. It evaluates 1,714,240 and 111,930 genuine semigroups, respectively. For two first-layer generators it covers 43,817,995 capped tuples over 623,256 realizable marked supports. Some capped tuples can be redundant. The finite heights with both higher generators in the same layer 2 are genuine whenever both caps admit 2, so the support count has no false positives.

For two first-layer generators the monotone box test avoids visiting every tuple. Put $H=\max_r w_r$ and $S_1=\sum_r w_r$ for actual Apéry labels. Then $c=H-42$ and $43W=172H-5S_1-2709$. The lower and upper corners give $H\ge H_L$ and $S_1\le S_U$. The raw bound is certified if $172H_L-5S_U-2709\ge43\cdot128$. Separately, the ratio bound is certified if $(172\cdot25-43\cdot11)H_L-125S_U-2709\cdot25+1806\cdot11\ge0$. All unresolved boxes are split without omitting any tuple. A cyclic Apéry and direct membership replay supplies an independent check on the height caps, ledgers and attaining examples.

Run `g++ -O3 -std=c++17 -Wall -Wextra -Werror verify.cc -o verify && ./verify`. This result does not address semigroups with zero or one first-layer generator.

