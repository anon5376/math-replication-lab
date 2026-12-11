# A two-layer Apéry bound and both signed physical charts

## Theorem (no signed parametrization required)

Suppose the **five minimal generators** of a numerical semigroup \(S\) are
\[
 m,\quad P=8m+8,\quad U=17m/2+4,\quad a\ge2m,\quad b\ge10m ,
\]
where \(m>75\), \(U\) is integral and the generators have gcd one. Then \(m\) is the multiplicity and
\[
 W(S)=4c-5g\ \ge\ (3m-16)/16>0 .
\]
Minimality is an assumption on the actual generators, not inferred from the displayed price bounds.

**Proof.** For each residue modulo \(m\), choose a word of least weight
\(h=iU+\ell P+ka+jb\), breaking ties lexicographically in the four nonnegative coordinates. These \(m\) words form a downset \(D\): replacing any subword by a cheaper or lexicographically earlier word in the same residue would improve the whole word. They are genuine Apéry representatives, since a least representative cannot use \(m\). As \(2U=P+9m\), every such word has \(i\le1\).

Write \(H=\max_D h\) and \(G=H-\operatorname{avg}_D h\). Along any nonempty fiber of a coordinate priced at \(d\), its range is \(0,\ldots,L\). Its average cost \(dL/2\) is at most the average deficit \(H-h\) on that fiber, because its final weight is at most \(H\). Thus each of \(\ell P,ka,jb\) averages at most \(G\), and \(iU\) averages at most \(U/2\). Hence \(H-G\le3G+U/2\). Using \(c=H-m+1,\ g=\operatorname{avg}_D h-(m-1)/2\), we obtain
\[
 4W=20G-4H-6(m-1)\ \ge\ H-\tfrac52 U-6(m-1)=H-\tfrac{109}{4}m-4 .
\]

If \(H<28m\), every word satisfies
\(8\ell+2k+10j<28-17i/2\). At \(i=0\) this means \(4\ell+k+5j\le13\); at \(i=1\) the bound is 9. The counts of all nonnegative triples are
\[
\begin{array}{c|rrr|r}
 &j=0&j=1&j=2&\text{total}\\ \hline
 i=0&32&15&4&51\\
 i=1&18&6&0&24
\end{array}
\]
by summing \(1+N-5j-4\ell\) over \(0\le4\ell\le N-5j\) with \(N=13,9\). No \(j\ge3\) is possible. Thus \(m=|D|\le75\), a contradiction. Consequently \(H\ge28m\), including possible equality, which gives the claimed bound. No winding truncation, semigroup search, or quotient estimate is needed.

## Physical corollary, without choosing a sign

Let \(A\ge11\) be odd, \(n\ge2,\ x\ge1,\ T\ge0\) integers with \(n+T+x\) odd. Put
\[
 m=8A,\quad B=8A+1,\quad u=(17A+1)/2,\quad Z=nB+TA,\quad a=Z+3x,\quad b=5a-8x.
\]
Then \(S=\langle m,8B,8u,a,b\rangle\) satisfies the theorem. Indeed \(P=8B,\ U=8u\) have the required values, \(a\ge2B+3x>2m\), and **\(b=5nB+5TA+7x>10m\)**. Both \(a,b\) are odd, and \(\gcd(A,B)=1\) gives cofiniteness. The old atoms \(A,B,u\) are minimal: \(B\) is not a multiple of \(A\), \(u\bmod A=(A+1)/2\), and \(0<u-B<A\). The old scaled atoms cannot use \(b>U\), and using \(a\) without \(b\) would require at least \(8a>U\). The least odd atom \(a\) is primitive, and a representation of \(b\) without itself would require at least five copies of \(a\) modulo eight, contrary to \(b<5a\).

## Which signed charts this covers

Take \(\sigma\in\{-1,1\}\), odd \(E\ge1\), \(s\ge1\), and positive \(R\equiv-\sigma\pmod3\) even (that is, \(R\equiv4\bmod6\) for the negative sign and \(R\equiv2\bmod6\) for the positive sign). Let
\[
 n\in\{2,3,4\},\quad n\equiv\sigma E\pmod3,\qquad
 (R+\sigma)s+\sigma E\equiv4\pmod8,
\]
\[
 A=Rs+\sigma E,\qquad
 x=((R+\sigma)s+\sigma E-4n)/12\ge1,\qquad T\ \text{even},\quad 0\le T<8x .
\]
Use exactly the physical generators above. The congruences force \(s,A\) odd, \(x\) integral and \(x+n\) odd. For the negative sign \(A=12x+4n+s\ge21\). For the positive sign \(A\ge2s+1\) and \(A+s=12x+4n\ge20\), hence \(A\ge15\) by oddness. Both meet every hypothesis. This includes all odd signed offsets under these stated constraints, not arbitrary semigroups of embedding dimension five.

For these signed profiles the parity quotient really has embedding dimension six. Pairing odd letters gives \(S/2=\langle4A,4B,4u,a,b,q\rangle\), \(q=(a+b)/2=3a-4x\). Here \(q=3Z+5x>4u,\ b>q,\ 4a>4u\), so the old atoms remain minimal. The least odd atom is \(a\), while \(q<3a\) and \(q-a\equiv2\bmod4\). For \(b\), both \(2q\) and \(q+2a\) exceed \(b\), while \(b-q,\ b-3a\) are \(2\bmod4\). The remaining possibility \(b-a=4(Z+x)\) fails: \(r=n+x<n+3x=(A+\sigma s)/4<(A+1)/2\), and the least old representative at \(r\) is \(rB\) by \(2u=B+9A\), since one \(u\) there needs more \(B\)'s than no \(u\). But \(Z+x-rB=(T-8x)A<0\). The quotient assertion is not used to prove Wilf.
