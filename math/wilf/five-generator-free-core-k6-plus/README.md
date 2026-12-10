# Wilf for a five-generator free-core family, inner modulus at least six

**Theorem.** Let \(k\ge6\), \(2\le A<B\) coprime and \(D=\langle A,B\rangle\). Choose positive \(Z\in D\), \(x\ge2\) with \(\gcd(x,k)=1\), and a gap \(B<u<x+\lceil k/3\rceil Z\) of \(D\). Assume \(a=3x+kZ\) is odd, and put \(b=7x+5kZ\). Then \(S=\langle8kA,8kB,8ku,a,b\rangle\) has five primitive generators and satisfies Wilf, without a conductor cap.

## Exact outer residue modules and a gap test

Put \(D'=\langle A,B,u\rangle\), \(h=2x+kZ\), \(p=x+kZ\) and \(V=\langle kA,kB,ku,h,a\rangle\). Modulo eight, the anchors \(0,a\) have scaled module \(V\), anchors \(2a,3a,4a\) have \(J_p=V\cup(p+V)\), and anchors \(b,a+b,2a+b\) have \(J_x=V\cup(x+V)\). Indeed \(3b=7a+8kZ\) reduces the \(b\)-degree \(j\) to \(0,1,2\). For outer class \(ra\bmod8\), take the least \(a\)-degree \(i\equiv r-5j\bmod8\). Relative to the listed anchor the three offsets divided by eight are \(0,h,2h\) for \(r=0,1\), \(0,h,p\) for \(r=2,3,4\), and \(x,0,h\) for \(r=5,6,7\). Here \(3a+b=8h\), \(2(b-a)=8p\), \(5a-b=8x\). Extra multiples of eight copies of \(a\) give \(a\) in the scaled module. All generators of \(V\) lift, so the descriptions are exact.

A nonempty \(h/a\) word of residue zero mod \(k\) has \(x\)-coefficient at least \(k\) and at least \(\lceil k/3\rceil\) letters. Its weight after division by \(k\) exceeds \(u\); thus the three core primitives of \(D'\) remain primitive in the zero row. The odd generators are primitive since \(a<b\) and representing \(b\) with \(a\) and the core requires at least \(5a>b\). Gcd one follows from \(\gcd(A,B)=\gcd(x,k)=1\), odd \(a\), and \(\gcd(3,7)=1\).

Write \(m\) for the true multiplicity, \(F\) for Frobenius and \(H=F+m\). The canonical shortest words modulo \(m\), minimizing \(b\)-degree first for ties, form a downset. Their \(b\)-degree is at most two and has mean at most one by initial-interval fibres. In each fixed \(b\)-degree slice the other three coordinates are a downset: the three coordinate fibre means, each half its endpoint coordinate length, give a mean weight at most \(3/4\) of the remaining budget. Thus the full Apéry mean is at most \((3H+b)/4\). The residue-string genus identity gives \(4W\ge F+6-5(m+b)\), where \(W=5(c-g)-c\). A genuine gap at least \(5(m+b)-6\) suffices.

## Inner modulus \(k\ge9\)

In \(J_x\) choose residue \((k-1)x\bmod k\). The \(h/a\) coefficient of \(x\) is at least \(k-1\) without the \(x\) shift and \(k-2\) with it. Both require at least \(\ell=\lceil(k-2)/3\rceil\) letters. The earliest entry is \((k-1)x+\ell kZ\), attained by an \(x\)-shifted word with \(k-2\) expressed as a sum of exactly \(\ell\) twos and threes. Hence \(q=b+2a+8((k-1)x+\ell kZ)-8k\) is an actual missing value, one original residue period before the first entry. Since \(m\le a\), its excess above the sufficient threshold is at least
\[
(8k-45)x+(8\ell-23)kZ-8k+6\ge10k-84>0 .
\]

## Inner moduli \(6,7,8\)

The same row starts at \((k-1)x+2kZ\) via \(h+a,2a,x+2a\), respectively. Other starts at the same \(x\)-coefficient differ by a nonnegative multiple of \(Z\). The next possible coefficient is at least \(2k-1\), requiring at least four \(h/a\) letters even with the shift. Therefore, after subtracting the first entry and dividing by \(k\), the exact row below \(x+2Z\) is \(D'\). If \(F'=F(D')<x+2Z\), the entire row is \(D'\), since all late starts are already in \(D'\).

Its original base at outer anchor \(b+2a\) is \(\beta=(8k+5)x+23kZ\). Put \(R=A+[5(m+b)-\beta]/(8k)\). We have \(R\le A+7Z/8-(8k-45)x/(8k)<x+2Z\). If \(F'\ge R-A\), keep the gap \(F'\) if below \(R\), or decrease it by multiples of \(A\) into \([R-A,R)\). This preserves nonmembership in the true row and gives an original gap at least \(5(m+b)\).

If \(F'<R-A\), use the genuine gap \(\beta+8kF'\). For \(V\) select the empty word at row zero, coefficient \(k+1\) at row one, and coefficient \(j\) at other rows, always using \(\lceil j/3\rceil\) letters for a coefficient \(j\ge2\). For \(J_p\) replace row one with \(p\). For \(J_x\) use \(0,x,h\) at rows \(0,1,2\), then \(x\) plus a word of coefficient \(j-1\). The three module multiplicities are \(2,3,3\). Their weighted \(x\)-coefficient sum is \(4k^2-2k\) and letter sum \(U=54,70,91\), respectively. The sum of the eight outer anchors is \(60x+28kZ\). Take these true references and their \(D'\) Apéry translates modulo \(8kA\), bounding the actual labels by them. The genus formula gives
\[
2g(S)\le16k g(D')+(8k+11)x+(7k+2U)Z-(8k-1).
\]
The two-axis downset mean gives \(g(D')\le(2/3)F'+A/6+1/2\). Subtracting five times the genus bound from \(8(\beta+8kF'+1)\) gives
\[
2W\ge(24k-15)x+(149k-10U)Z+(32k/3)F'-(40k/3)A+3>0 .
\]
Indeed the three \(Z\) coefficients are \(354,343,282\), each greater than \(40k/3\), with \(Z\ge A\) and \(F'>0\). This finishes the proof.

Run the accompanying Python checks for exact normal-form identities, numerical reference totals and actual original gap controls. The checks are not a finite-enumeration premise. No conclusion is drawn about all five-generator semigroups or about inner moduli below six.
