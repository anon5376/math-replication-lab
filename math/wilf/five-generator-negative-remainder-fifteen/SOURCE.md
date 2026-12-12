# Negative fifteen: independent source, quotient atoms, and exact B-filler winding

Throughout only the physical family
\[
 R\equiv4\pmod6,\quad (R-1)s\equiv3\pmod8,\quad
 x=((R-1)s-27)/12\ge1,\quad T\in2\mathbb Z,\quad0\le T<8x
\]
is considered, with positive integer s. Put \(A=Rs-15,\ B=8A+1,\ u=(17A+1)/2,\ Z=3B+TA,\ p=Z+x,\ h=Z+2x,\ a=Z+3x,\ b=5a-8x,\ w=4a=(97+4T)A-s\).
Here \(x\) is even and \(A,a,b\) are odd, \(12x<A\), and \(w>12B\). The congruence modulo 3 follows from \(R\equiv4\pmod6\). Using the wrong \(n=2\) with these same \(A,B,x,T\) makes both alleged odd generators even, hence not a numerical semigroup. Allowing odd \(T\) has the same defect.

The old monoid \(L=\langle A,B,u\rangle\) has \(2u=B+9A\) and \(u\bmod A=(A+1)/2\). Every residue below \((A+1)/2\) has cheapest old representative \(rB\): after reducing the \(u\)-count to 0 or 1, the one-\(u\) representative needs more B letters and adds \(u>0\). The unwrapped residues of \(p,h,a\) are \(3+x,3+2x,3+3x=(A-s)/4\), all below \((A+1)/2\). All are genuine old gaps since \(TA<8xA<xB\).

For \(S=\langle8A,8B,8u,a,b\rangle\), multiplicity \(8A\) and five-generator minimality follow directly. The old atoms are primitive in \(L\) (for \(u<2B\), any use of \(B\) could only be once, and its difference is not a multiple of \(A\)); \(b>8u\), and an odd-\(a\)-only contribution to a multiple of eight needs at least \(8a>8u\). Also \(a\) is the smallest odd atom, and a decomposition of \(b\equiv5a\pmod8\) using only \(a\) as odd atom needs at least \(5a>b\). Cofiniteness is from \(\gcd(A,B)=1\) and odd \(a\).

The exact parity quotient is \(\langle4A,4B,4u,a,b,q\rangle\), \(q=(a+b)/2=3a-4x\), by pairing odd letters. The old atoms cannot use a contribution from odd pairs: \(2a\equiv2\bmod4\), \(a+q=4h>4u\), \(2q>4u\), \(4a>4u\), and all pairs involving \(b\) exceed \(4u\). The atom \(q<b\) is below \(3a\) and differs from \(a\) by 2 modulo 4. For \(b\), one \(a\) leaves \(4p\), a genuine old gap; one \(q\) or three \(a\)'s leave 2 modulo four; \(2a+q>b\), and \(5a>b\). So the quotient has rank six.

The equality \(3b=7a+8Z\) reduces the number of b letters to 0, 1 or 2. For phase \(t\in\{0,\ldots,7\}\) modulo eight, the least compatible a count is \([t-5j]_8\) if \(j\) b letters remain. Dividing the excess over \(ta\) by eight gives the three actual excess menus
\(K=(0,h,2h)\) for \(t=0,1\), \(P=(0,h,p)\) for \(t=2,3,4\), and \(Q=(0,-x,p)\) for \(t=5,6,7\).
Use \(2u=B+9A\) and divide additional a counts by four to obtain exactly 24 physical starts \(o=f+iu+ka\) per menu, \(i=0,1\), \(0\le k<4\), followed by the two real rays \(B,w\). Retain \(A\) only to define residues/minima. For original residue \(ta+8rB\bmod8A\) the reduced target is \(v=[r-o]_A\), since \(B\equiv1\bmod A\).

Write \(v=ps+\tau,\ 0\le\tau<s\). For each wind \(z\ge1\) the cheapest feasible ray coefficients at that fixed \(z\) are exactly
\[
 N_z=\left\lceil(zA-v)/s\right\rceil=Rz-p-\left\lfloor(\tau+15z)/s\right\rfloor,\qquad
 b_z=(\tau+15z)\bmod s.
\]
They obey \(v+N_z s-zA=b_z\), \(N_z\ge1\), and \(0\le b_z<s\); larger \(N_z\) increase both ray count and B count. Winds \(z\le0\) cannot beat pure \(vB\). The real positive cost is \(N_zw+b_zB\). Without optimizing, a full period \(s/\gcd(s,15)\) suffices since the ray count increases by \(A/\gcd(s,15)\) each period without changing its B filler. Misusing 11 in both places yields instead \(v+N'_zs-zA=b'_z+4z\); the missing \(4zB\) is physical, not a coordinate normalization.

If \(s\ge15\), monotonicity inside each floor block leaves only its first wind. After the first crossing \(z_2=\lceil(s-\tau)/15\rceil\), further block starts have ray count increase at least \(R-1\) and all block-start fillers are in \([0,14]\); since \((R-1)w>14B\), only \(z=1,z_2\) can win beyond the zero wind. If \(s<15\), successive ray counts increase by at least \(\lfloor A/s\rfloor\ge1\), whereas the filler can fall by at most \(s-1\le12\). Thus the **single** first positive wind is exact in all those small widths, not an assumed model restriction. In particular \(s=15\) may have a positive first wind with several indispensable real B letters even though its wind period is one.

The physical first-wind cost in a directed gap at backward distance \(\ell\) from its selected actual right origin is \(Nw+bB\), \(N=\lceil\ell/s\rceil,\ b=Ns-\ell\). Relative to \(\ell w/s\) the cost is exactly \(b(B+w/s)\). Over consecutive physical positions the filler is consecutive modulo s; summing a length-\(\ell_0\) run is at most \(\ell_0(s-1)/2+s^2/8\). This explicitly charges both the first-wind one-/multi-B terms without independent overlapping counts. The whole route selected across any one menu's 12-origin circular gaps has average extra at most \((B+w/s)((s-1)/2+3s^2/(2A))\), because there are at most 12 such runs and total run length at most A. None of these are assumptions about the winning winding or the actual Wilf margin.


## Independent literal controls

Node source-controls.js checks original and parity-quotient atom minimality by bounded true monoid membership, not by a generator-count assertion.

- R10,s11,T2 original generators (760,6088,6464,2491,12407); parity quotient primitives (380,3044,3232,2491,12407,7449). True W=109843. The false n=2 original has gcd 2.
- R46,s15,T0 has period one, but using the old eleven-wind term corrupts 1896 actual original minima; at phase 0,residue index 81 the true representative is 1177848 and the false old term is 1615216. Dropping B corrupts 2072 minima, including an independently verified genuine seven-B representative 1480304.
- R4,s801,T0 gives 1575 wrong maxima-phase representatives if only the first positive wind is allowed. At phase 1, residue index 157 the exact true representative is 30514205; its winning third wind needs one B, compared with 32121461 if restricted to pure B and first wind. The full original graph has W=50336490.
- R52,s1,T14 is independently primitive, W=52381, and its genuine price lies above the wide ideal range. No low-width clipping is justified by that range in the exact finite proof.

All selected representative/gap pairs also check direct original monoid membership and the predecessor by one true multiplicity.
