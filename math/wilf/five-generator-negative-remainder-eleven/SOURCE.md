# Negative eleven: independent source, quotient atoms, and exact B-filler winding

Throughout only the physical family
\[
 R\equiv4\pmod6,\quad (R-1)s\equiv7\pmod8,\quad
 x=((R-1)s-27)/12\ge1,\quad T\in2\mathbb Z,\quad0\le T<8x
\]
is considered, with positive integer s. Put \(A=Rs-11,\ B=8A+1,\ u=(17A+1)/2,\ Z=4B+TA,\ p=Z+x,\ h=Z+2x,\ a=Z+3x,\ b=5a-8x,\ w=4a=(129+4T)A-s\).
Here \(x,A,a,b\) are odd, \(12x<A\), and \(w>16B\). The congruence modulo 3 follows from \(R\equiv4\pmod6\). Reusing the negative-nine \(n=3\) with these same \(A,B,x,T\) makes both alleged odd generators even, hence not a numerical semigroup. Allowing odd \(T\) has the same defect.

The old monoid \(L=\langle A,B,u\rangle\) has \(2u=B+9A\) and \(u\bmod A=(A+1)/2\). Every residue below \((A+1)/2\) has cheapest old representative \(rB\): after reducing the \(u\)-count to 0 or 1, the one-\(u\) representative needs more B letters and adds \(u>0\). The unwrapped residues of \(p,h,a\) are \(4+x,4+2x,4+3x=(A-s)/4\), all below \((A+1)/2\). All are genuine old gaps since \(TA<8xA<xB\).

For \(S=\langle8A,8B,8u,a,b\rangle\), multiplicity \(8A\) and five-generator minimality follow directly. The old atoms are primitive in \(L\) (for \(u<2B\), any use of \(B\) could only be once, and its difference is not a multiple of \(A\)); \(b>8u\), and an odd-\(a\)-only contribution to a multiple of eight needs at least \(8a>8u\). Also \(a\) is the smallest odd atom, and a decomposition of \(b\equiv5a\pmod8\) using only \(a\) as odd atom needs at least \(5a>b\). Cofiniteness is from \(\gcd(A,B)=1\) and odd \(a\).

The exact parity quotient is \(\langle4A,4B,4u,a,b,q\rangle\), \(q=(a+b)/2=3a-4x\), by pairing odd letters. The old atoms cannot use a contribution from odd pairs: \(2a\equiv2\bmod4\), \(a+q=4h>4u\), \(2q>4u\), \(4a>4u\), and all pairs involving \(b\) exceed \(4u\). The atom \(q<b\) is below \(3a\) and differs from \(a\) by 2 modulo 4. For \(b\), one \(a\) leaves \(4p\), a genuine old gap; one \(q\) or three \(a\)'s leave 2 modulo four; \(2a+q>b\), and \(5a>b\). So the quotient has rank six.

The equality \(3b=7a+8Z\) reduces the number of b letters to 0, 1 or 2. For phase \(t\in\{0,\ldots,7\}\) modulo eight, the least compatible a count is \([t-5j]_8\) if \(j\) b letters remain. Dividing the excess over \(ta\) by eight gives the three actual excess menus
\(K=(0,h,2h)\) for \(t=0,1\), \(P=(0,h,p)\) for \(t=2,3,4\), and \(Q=(0,-x,p)\) for \(t=5,6,7\).
Use \(2u=B+9A\) and divide additional a counts by four to obtain exactly 24 physical starts \(o=f+iu+ka\) per menu, \(i=0,1\), \(0\le k<4\), followed by the two real rays \(B,w\). Retain \(A\) only to define residues/minima. For original residue \(ta+8rB\bmod8A\) the reduced target is \(v=[r-o]_A\), since \(B\equiv1\bmod A\).

Write \(v=ps+\tau,\ 0\le\tau<s\). For each wind \(z\ge1\) the cheapest feasible ray coefficients at that fixed \(z\) are exactly
\[
 N_z=\left\lceil(zA-v)/s\right\rceil=Rz-p-\left\lfloor(\tau+11z)/s\right\rfloor,\qquad
 b_z=(\tau+11z)\bmod s.
\]
They obey \(v+N_z s-zA=b_z\), \(N_z\ge1\), and \(0\le b_z<s\); larger \(N_z\) increase both ray count and B count. Winds \(z\le0\) cannot beat pure \(vB\). The real positive cost is \(N_zw+b_zB\). Without optimizing, a full period \(s/\gcd(s,11)\) suffices since the ray count increases by \(A/\gcd(s,11)\) each period without changing its B filler. Misusing 9 in both places yields instead \(v+N'_zs-zA=b'_z+2z\); the missing \(2zB\) is physical, not a coordinate normalization.

If \(s\ge11\), monotonicity inside each floor block leaves only its first wind. After the first crossing \(z_2=\lceil(s-\tau)/11\rceil\), further block starts have ray count increase at least \(R-1\) and all block-start fillers are in \([0,10]\); since \((R-1)w>10B\), only \(z=1,z_2\) can win beyond the zero wind. If \(s<11\), successive ray counts increase by at least \(\lfloor A/s\rfloor\ge1\), whereas the filler can fall by at most \(s-1<10\). Thus the **single** first positive wind is exact in all those small widths, not an assumed model restriction. In particular \(s=11\) may have a positive first wind with several indispensable real B letters even though its wind period is one.

The physical first-wind cost in a directed gap at backward distance \(\ell\) from its selected actual right origin is \(Nw+bB\), \(N=\lceil\ell/s\rceil,\ b=Ns-\ell\). Relative to \(\ell w/s\) the cost is exactly \(b(B+w/s)\). Over consecutive physical positions the filler is consecutive modulo s; summing a length-\(\ell_0\) run is at most \(\ell_0(s-1)/2+s^2/8\). This explicitly charges both the first-wind one-/multi-B terms without independent overlapping counts. The whole route selected across any one menu's 12-origin circular gaps has average extra at most \((B+w/s)((s-1)/2+3s^2/(2A))\), because there are at most 12 such runs and total run length at most A. None of these are assumptions about the winning winding or the actual Wilf margin.

## Independent literal tests (standard Node, source-controls.js)

- R10,s7,T0 yields original atoms (472,3784,4016,1901,9481), exact six quotient atoms (236,1892,2008,1901,9481,5691), and actual W=62083. Independent bounded knapsack proves all atoms primitive. The fake n=3 source has gcd 4.
- R46,s11,T0 has period one. Using 9 instead of 11 corrupts 808 original representatives; the selected physical head 638128 at (t,r)=(0,71) becomes the fake value 1022232. Omitting B corrupts 792 representatives; at (0,76) the genuine head 796568 uses exactly five B letters after its winning origin and first wind. The fake value is 638128.
- R4,s509,T0 has 363 failures of the first-wind-only rule among the three maximum phases. At (1,243) the actual head 8928523 uses four w rays on wind 2, versus the first-wind-or-zero value 17060923. At (1,115) the winning wind 2 really carries one B, actual head 10239699 versus the first-wind-or-zero value 14970099. Its actual full graph has W=24025182. R40,s1,T6 remains independently rank five with W=38049 and lies strictly above the large-width ideal price domain.
- Every computed head, conductor, genus and Wilf metric uses independent original residue Dijkstra; selected head and its predecessor are also checked by direct original monoid membership.
