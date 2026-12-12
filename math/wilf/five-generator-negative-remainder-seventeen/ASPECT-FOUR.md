# Full aspect four for the physical negative remainder-seventeen chart

R=4 has \(A=4s-17,\ s\equiv7\bmod8,\ s\ge15,\ x=(s-11)/4\) odd, \(Z=4B+TA\), \(w=(129+4T)A-s>16B\). All \(T\) are even in \(0\le T<8x\). The exact raw physical labels are \(4R'=\mu s+\gamma_f-32i-17k\) with \(\gamma=(0,-6,-12,5,11)\), and the source phase correction is \(-73/4\le\delta\le72/4\) by the included original-label theorem for \(s\ge102\). In particular \(f=h,i=1,k=2\) has raw \(R'=4s-18=A-1\); its true source offset at \(r=R'\) is 18, not the previous odd-offset number.

At \(s\ge5303\), compare the same ideal origin at \(r-73/4\) to its actual residue. It advances at most \(145/4\), pays at most 17B from the actual first winding, at most B from unit sampling, at most 18B from deleting the 17 missing residues (\(4s\ge306\)), and actual origin discount/rise bounded by \([-2x,u]\). Thus the upper reduced mean rises by at most \(73B+u\). At an ideal right-edge head \(H=sBh\), take the true source probe
\[
 r=\lfloor\mathrm{edge}-35-17H/(4w)\rfloor.
\]
The largest physical fine retreat is \(217/4+17H/(4w)<s/4\), using \(H/(4w)\le1/4+s/256\). Actual first post-crossing clearance is at least \(17+17H/(4w)\), so **every** physically later wind has price at least H before its start. The unaffected pure B and pre-crossing lines lose at most the true retreat times B and 2x. In the original identity and exact phase weights this gives
\[
W\ge sB[J_0-(136B/w)h]-4704 B+3/2,\qquad
4704=32(217/4)+40(73)+48 .
\]
This proof uses the actual head even when the ideal first winding is not the physical winner.

The explicit common R4 table has cells \([0,1/3],[1/3,1],[1,2]\), with weighted sums \((S_A,S_B)=(182,0),(170,4),(132,42)\) and actual leading K heads \(h=(3\lambda+1)/4,(3\lambda+1)/4,(2\lambda+2)/4\) at quarter indices 1,7,7. Each required origin comparison and both endpoints are replayed (144 phase-position values, 13,824 affine comparisons). Directly \(J_0-6h\ge3/2\). Since \(\beta=w/B\ge16+(3s-33)/(32s-135)>1609/100\), the true first ideal cell satisfies
\[
 s[J_0-(136B/w)h]=3s+(205/32)\beta-102-34s/\beta
 > (3-3400/1609)s +(205/32)(1609/100)-102>4704 .
\]
The final expression increases in s and is already strict at 5303. Here \(\lambda=\beta/s\); for \(\lambda\ge1/3\) the penalty is \(\le408/s\le6\) and \(3s/2>4704\). The true \(\lambda<2\) follows from \(w/B<s+5+1/12\). Eighteen independent actual source controls probe the high side, including s5303,T0 (r2263, original representative 1294951797, independently actual W2153013965) and the real prices bordering the first and second ideal price switches.

The **disjoint finite part** \(s=15,23,\ldots,5295\) has 661 widths and 1,747,684 genuine prices. Here \(4x=s-11\), so the count also follows directly from the arithmetic progression. Five exact original endpoint batches certify all of them with 3897 disjoint strict cross intervals, 7794 endpoint evaluations and 220 independent compressed-versus-original differentials. The eight least cross margins in each batch also get direct original Dijkstra at both endpoints. Least cross 5071 in s175,T=[164,326] is independently original; it is not a minimum W. Both c and g are nondecreasing in fixed-width price (actual normalized same physical residue labels, all available origin/ray affine coefficients nonnegative); no monotonicity in W is used. There is no legal width between 5295 and 5303.

Replay these five exact blocks using `node r4-direct.js lo hi` with [15,1071], [1079,2135], [2143,3199], [3207,4263], [4271,5295]. Source controls, the reusable exact raw-label checker, and the independent high-price tests are included. Match each physical row report against its r4 entry in expected.json. No earlier physical remainder is a prerequisite.
