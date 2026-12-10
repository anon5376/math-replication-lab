# A positive Wilf-margin ray with normalized limit 1/(e−1)

For integers $d\ge2$, $q\ge2$, and $k\ge q$, set $m=dq$ and consider
$$
 S=\langle m,\ m+d,\ mk+1,\ mk+2,\ldots,mk+d-1\rangle .
$$
The multiplicity is $m$ and the embedding dimension is $e=d+1$. The second generator is below $2m$. The other $d-1$ generators each have a distinct nonzero residue modulo $d$, cannot be made using only the first two, and cannot be made from two heavy generators or a different single heavy generator. Thus all claimed generators are primitive.

Modulo $m$, the cheap generator $m+d$ runs through the $q$ residues divisible by $d$ in its first $q$ powers. Their least values are $j(m+d)$, $0\le j<q$. Each other coset $r$ has one heavy base $mk+r$, to which these same $q$ cheap values are added. No word using two or more heavy generators can improve any label: even $2(mk+1)$ exceeds the largest proposed label $mk+dq^2-1$ when $k\ge q$. A minimizing word never needs the multiplicity itself.

Summing these $dq$ labels and using the usual conductor and residue-gap identities gives
$$
\begin{aligned}
 C&=mk+dq^2-1, & c&=dq(k+q-1),\\
 g&=(d-1)qk+\tfrac12dq(q-1), & n&=qk+\tfrac12dq(q-1),\\
 W= en-c&=qk+\tfrac12d(d-1)q(q-1),&
 \frac Wc&=\frac1d+\frac{(\binom d2-1)(q-1)}{d(k+q-1)}.
\end{aligned}
$$
For each fixed $d,q$ the ratio approaches $1/d$ as $k$ grows. This does not claim the global infimum at any fixed embedding dimension.

At $d=4$, $q=11$, $k=10{,}000$, the concrete five-generator comparison is
$$
 \langle44,48,440001,440002,440003\rangle,\qquad
 c=440440,\quad g=330220,\quad W=110660,\quad
 W/c=110660/440440\approx0.25124875.
$$
It beats the previous search comparator $609/2122$ but has a positive Wilf margin. At $m=44$ the ray improves that comparator exactly for integers $k\ge328$. It does not alter any certificate whose original scope was confined to another multiplicity.

Run `node verify.js` for an independent residue shortest-path check of the complete formula on representative sizes and exact comparisons around the old benchmark.

