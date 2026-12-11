# Averaged physical B filler lowers the circular short-width threshold

This general physical estimate is used as the averaged physical foundation for the correlated circle here. TRANSFER-FRONTIER.md draws the needed stronger n=4 price join and derives a distinct exact two-branch forward cutoff. In the literal negative-odd construction, for every $3\le s\le183$ the following are sufficient:
 
| Actual phase-price range | Any $n\in\{2,3,4\}$ | $n=2$ only |
|---|---:|---:|
| $w<4sB$ | $A/s\ge680$ | $A/s\ge660$ |
| $w<8sB$ | $A/s\ge840$ | $A/s\ge825$ |

In particular the smaller range includes every literal negative-seven $R\ge664$, and the extended range includes every literal negative-seven $R\ge832$. Higher offsets are covered using $A/s$, not $R$ alone. This is a sufficient test for a short moderate price, not a claim about the omitted heavy or wide regimes. It remains valid when $s<e$, because the lower bound includes every possible physical wind.

Retain the genuine source, 24 true origins, 12-start subset at $i=0$, and ordered physical circular gaps. Write $V=(A-s)/12,\ D=2s+2n/3+1/2,\ E=D+11s/12,\ U=Bw/(sB+w),\ M=\max(B,w/s)$. The all-start largest gap has length at least $V-D$, while the subset's true circular gaps $g_1,\ldots,g_{12}$ have $\sum g_j=A$ and $\sum (g_j-A/12)^2\le12E^2$. These follow from the actual start formula $R'=jV+i(s+1)/2+d_f/12$ with $j=3k+6i+c_f,\ (c_f)=(0,2,4,1,-1),\ (d_f)=(0,4n,8n,8n,4n)$; modulo twelve the real positions have one cluster per $j$, and every offset after adjusting the true A-circle lies in $[-s,s+2n/3+1/2]$. The assumed thresholds give $V>D$.

### Track the actual filler and its exact mean, not a worst allowance per source residue

For the continuous physical envelope use the two slopes $B,w/s$, with zero-wind directed distance from the left and positive-wind directed distance from the right. At an integer physical location in the backward part of a 12-subset gap, select the true first wind toward that actual right endpoint. Its additional cost over the backward continuous line is **exactly** $b(B+w/s)$, where $b\in[0,s)$ is the real B filler: $Ns=A-v+b$. The chosen backward positions of each gap form one interval of consecutive integers, lifted through the periodic seam if needed, and $b$ runs through consecutive residues modulo $s$. An interval of $\ell$ such positions has filler sum at most $\ell(s-1)/2+s^2/8$. Indeed every complete period has exact mean $(s-1)/2$, and a remainder of length $k$ has excess at most $k(s-k)/2$. Over at most 12 runs and at most $A$ chosen positions, the mean excess is at most
$$
(B+w/s)\left[(s-1)/2+3s^2/(2A)\right].
$$
The bound counts a real route at each position. It neither treats overlapping residues as independent nor assumes the first wind is a minimizer.

The lower physical head takes **all** 24 origins and every possible wind, as before: for any $z\ge1$, $Nw+bB\ge (A-v)w/s$, whereas $z\le0$ costs at least $vB$. Nearest-integer sampling of a real cusp loses at most $M/2$ by the exact periodic Lipschitz constant $M$; centered unit-box sampling of the mean loses at most $M/4$ since the integral of distance to the center in one unit interval is $1/4$. The selected 12 starts have $i=0$, so their actual prices are at most $5a$, with no unnecessary $u$ charge. All 24 original starts cost at least $-x$.

The resulting original Wilf lower bound is
$$
W\ge AU-32U(s/12+D)-240UE^2/A
    -20(sB+w)((s-1)A+3s^2)/(sA)-50w-26M-32x-12A+(21a+3)/2.
$$
This inequality uses the true original phase-seven head and all eight true phase means.

### Signs and exact endpoints

Set $\lambda=w/(sB)>8/s,\ \zeta=A/s$. The normalized real price loss after dividing by $sU$ is bounded by
$$
(20+60/\zeta)(\lambda+2+1/\lambda)+50(1+\lambda).
$$
It is convex in $\lambda$. For $\zeta\ge660$, this is below 554 on $[8/183,1]$, 376 on $[1,4]$, and 654 on $[1,8]$ by evaluating the rational endpoints with coefficient $20+60/660=221/11$. The normalized $26M+32x+12A$ loss is below $77/6$ for $\lambda\le1$, $134/3$ for $1\le\lambda\le4$, and $238/3$ for $1\le\lambda\le8$, using $32x+12A<2B$. Finally the geometric losses contribute $32(1/12+D/s)+240(E/s)^2/\zeta$. Their first term is at most $776/9$ for $n=2$, and $904/9$ uniformly. The variance term is below 5 for $n=2,\zeta\ge660$; below 4 for $n=2,\zeta\ge825$; below 6 for all $n,\zeta\ge680$; and below 5 for all $n,\zeta\ge840$. In each row the pertinent sum is strictly below the required $\zeta$. This proves the claimed positivity without numerical coverage premises.
