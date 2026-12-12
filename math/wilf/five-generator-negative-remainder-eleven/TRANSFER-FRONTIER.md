# Negative eleven: physical phase transfer, exact-priced forward exit and finite frontier

Only the genuine negative remainder-eleven source proved in SOURCE.md is in scope. This is independent of all previously frozen physical error constants. The common quarter-cell model can be shared because its leading start labels and price multipliers are identical; no other physical coefficient is transferred.

## True phases and the penalty eleven

For the true five start types \((0,h,2h,p,-x)\) put \(c_f=(0,2,4,1,-1)\), \(d_f=(0,16,32,32,16)\), and let \(j=3k+6i+c_f\). Their raw physical residues are exactly
\[
R'=j(A-s)/12+i(s+1)/2+d_f/12=(\mu s+c)/4,\quad
\mu=(R-1)j/3+2i,\quad c=\gamma_f-20i-11k,
\quad \gamma_f=(0,-2,-4,7,9).
\]
They lie in \([-x,2A)\). Normalize a true source residue by \(v=r-R'+U A\), \(0\le v<A\). The exact correction is \(\delta=-11U-c/4\), so \(v\) agrees with \(r+\delta-\mu s/4\bmod Rs\). For \(R\ge10,s\ge144\), \(-53/4\le\delta\le42/4\). For \(R=4,s\ge13\) the stronger lower endpoint is \(-51/4\).

Here is the label verification, including the distinction at aspect four. The only negative raw label is \(-x\), whose \(U=-1\) correction is \(35/4\). For \(U=1\) the available \(c\)'s lie between -57 and 7. If \(c<-42\), then \(i=1,j\ge14\). For \(R\ge10\), \(\mu-4R\ge4\), whence \(4(R'-A)=(\mu-4R)s+c+44>0\); for \(R=4\) the lowest case \(j=14\) has \(c=-44\) and \(R'=A\), and \(j\ge15\) gives \(4(R'-A)\ge s-13\) (at \(s=13\) a weak inequality suffices). Thus \(c<-42\) cannot occur at \(U=0\). If \(c>-35\) then \(j\le11\), yielding \(\mu-4R\le-5\) for \(R\ge10\) and \(4(R'-A)<0\). In aspect four a \(U=2\) label with \(c>-37\) has \(\mu\le13\), or \((\mu,c)=(15,-35)\). In the former group the largest value of \(13(\mu-16)+c+44\) across the literal finite labels is negative, and the latter gives \(-s+9<0\). Therefore \(U=2\) there has correction at least -51/4. The boundary really differs from negative nine: in the actual R10,s143 source the raw label \(f=2h,i=1,k=1\) is 1457, with literal \(v=1381\) at \(r=0\), and its correction is \(-53/4<-43/4\).

Write \(\alpha=sB,\ \lambda=w/\alpha\). The leading price for an origin \(f+iu+ka\) drops \(iu-dx\), whose range is \([-2x,u]\). Its ideal ray offers at directed residue difference \(p_0s+\tau\), \(0\le\tau<s\), are \((p_0s+\tau)B\) and \((R-p_0)w+\tau B\). Their minimum can increase at most B per real unit, including at coarse seams (the height has only downward jumps there). Compare ideal at \(r-53/4\) (at R4, \(r-51/4\)) to the actual at r. Advancing to the real corrected position costs at most \(95B/4\) (at R4, \(93B/4\)). Their true first positive wind adds at most \(11B\) to its own ideal line, since falling across the seam only drops one ray and s B letters. Shifted periodic unit sampling adds at most B, and deleting the 11 missing residues incurs at most \(12B\) at \(Rs\ge132\), using the pure zero start bound \(RsB\) on each ideal price. Therefore each of the actual reduced phase means is at most the ideal mean plus \(48B+u\). This mean argument selects a genuine origin before comparing and never treats overlap independently.

At an actual ideal phase head \(H=sBh\) supported on the right edge of some fine quarter, probe the literal original r given by
\[
r=\lfloor\mathrm{edge}-43/2-11H/(Rw)\rfloor.
\]
Every true start has retreat at most \(143/4+11H/(Rw)\) (R4: \(141/4+11H/(Rw)\)). When this is below \(s/4\), every actual origin stays in the same ideal quarter side, and pure B and positive winds before their first fine crossing have cost at least their ideal value minus retreat times B and \(2x\). Every true later wind has fine clearance \(s-\tau\ge11+11H/(Rw)\); the first crossing has ray count at least \(R(s-\tau)/11-R\), and later counts increase for \(s\ge11\), so these winds all cost at least H before the start. This is the price of every actual later route, not just an ideal branch. Since \(64x+40u+12A<48B\), the original Wilf identity then gives
\[
W\ge sB[J_0-(352B/w)h/R]-3112B+3/2
\]
(and 3096 replaces 3112 at R4). Here \(J_0\) is the original ideal score divided by \(sB\) using the chosen literal phase head; the correction is the explicitly rederived **352**, not 288. The source lower uses the actual phase head while the upper charges all eight phase means. Nine independent literal graphs and predecessor membership controls are in transfer-controls.js.

For R≥10, the four \(i=0,f=0\) origins give \(h\le1/4+(R+3/4)\lambda\). Using \(w>16B\), we have \(H/(Rw)\le1+3/(4R)+s/(64R)\); the retreat guard thus holds at every \(s\ge205\). Also \(\lambda<(R-1)/3+(7+1/12)/s\), using \(T<8x\) and \(8x/B<1/12\); it lies in the verified ideal domain \([0,(R-1)/3+1]\). The common exact ideal inequality \(J_7=J_0-28h/R\ge2+(R/4)\min(\lambda,1)\) applies here because \(352B/w<22\). Hence a sufficient **physical** criterion is
\[
s\ge205,\qquad 8sB+R\min(sB,w)\ge12448B.
\]
Every admissible \(s\ge1557\) meets it. For one exact ideal affine cell with \(4H=g_1w+c_1sB\), \(16R sB J_0=a_1w+b_1sB\), a strictly clear phase and positive physical margin are guaranteed by the exact integer tests
\[
((s-143)R-11g_1)w>11c_1sB,\qquad
(a_1w+b_1sB-49792RB)w-1408B(g_1w+c_1sB)\ge0 .
\]
The ideal own first-wind weight has \(c_1\ge1\); the second expression is a quadratic with negative constant term and admits the same one-turn / concave interval arithmetic, checked on integer \(T/2\). The classifier keeps a few true leading candidates, not an unproved claim every omitted price has a certificate.

## Improved actual circular and forward-ray tests

Put \(\zeta=A/s,\ U_0=Bw/(sB+w)\). The literal averaged physical B-filler estimate uses \(D=2s+19/6,\ E=D+11s/12\). It follows by the true 24-origin maximum circular gap \(V-D\), \(V=(A-s)/12\), and the 12-origin right-route choice with exact average filler charged in the source proof. The latter gap variance is at most \(12E^2\) from the actual label offsets; nearest-integer cusp sampling loses at most \(\max(B,w/s)/2\), and centered integral mean sampling loses at most \(\max(B,w/s)/4\). The resulting inequality in REAL-ESTIMATES.md and its exact BigInt implementation use that literal gap geometry specialized here to the exact \(D,E\); it includes every real physical wind, with no independent counting of overlapping routes.

For the true circular all-price join it suffices that \(\zeta\ge552,\ \lambda\ge32/\zeta\). More precisely, for \(s\ge3,\lambda\le1\), the normalized losses after division by \(sU_0\) are at most \(904/9+240(143/36)^2/\zeta+7/2\) for geometry plus origin/sampling, and 
\((20+60/\zeta)(\lambda+2+1/\lambda)+50(1+\lambda)\) for start price and actual B filler. The \(7/2\) uses \(s\lambda>16\) and \(32x+12A<2B\), not the prior negative-nine divisor. By convexity in \(\lambda\) evaluate at \(32/\zeta\) or 1. At the smaller endpoint the total is 
\[
(5/8)\zeta+735/8+904/9+7/2+165965/(27\zeta)+1920/\zeta^2<\zeta,
\]
since this is exact at \(\zeta=552\) with positive margin and the excess to \(\zeta\) increases. At 1 the total is below 300. With \(1\le\lambda\le4\) use the same convex endpoint test with origin/sampling charge \(134/3\); the resulting total is below 528. All \(s=1\) and \(\lambda\ge4\) cases covered by this join use the next true forward-ray estimate: for s≥5 its basic lower score is at least \(AB/3\), requiring \(\zeta>252+1140/s\); for s=3 its actual \(\lambda>16/3\) gives \(AB/2\), requiring \(\zeta>2(84+380/3)\); s=1 has \(\lambda>16\), and if \(\zeta\ge552\) the literal congruence \(R\equiv16\pmod {24}\) guarantees \(A\ge557>(84+380)12/10\). Thus no extra short-width cutoff is needed.

In fact one can use a sharper exact forward-ray criterion of independent usefulness, including small aspects without an \(A/s\) cutoff. Recenter the raw physical labels by their true twelve equal rational slots. Their extrema are bounded by \(-13s/12,\ s/12+19/6\), so the span is \(\Delta=7s/6+19/6\). Put \(D_0=AB/12\). In the true forward-only leading model the Q head after slot four is
\[
H_Q=D_0+\min(2a,a+D_0),\qquad \bar V_{\rm ideal}\le4D_0+12.5a,
\]
from the three slot multiplier lists \((0,3,1,1,2,2),(0,1,1,1,2,2),(0,1,1,1,2,0)\) repeated in slots 6–11. At \(A\ge49\) the needed \(a/D_0<2\) holds by \(a<(4+x)B+2x,12x<A\). Use the actual integer head \(\lfloor5A/12+\delta_{\min}-g\rfloor\), with \(g=\lceil sH_Q/w\rceil\), and require \(sH_Q/w+\Delta+2<A/12\). Then no origin crosses the previous real gap, and every actual positive wind costs at least \(H_Q\), because it has \(N\ge(A-v)/s\ge g/s\). The phase witness after shifts is at least \(H_Q-(\Delta+g+1)B-2x\). Upper original mean grows from the forward ideal by at most \(8[(\Delta+1)B+u]\), comparing to the same ideal origin before its shift. It follows directly that
\[
W \;>\; 32H_Q-20D_0-(69/2)a-32 H_Q/\lambda - (84s+380)B .
\]
The earlier conservative slope \((12-32/\lambda)D_0\) is a consequence for \(\lambda\ge4\) only; the exact formula needs no such \(\lambda\) or aspect assumption. In BigInt write \(Q=12H_Q=\min(AB+6w,2AB+3w)\). The exact new sufficient tests are
\[
sQ+(14s+62)w<Aw,\quad
(64Q-40AB-207w-24(84s+380)B)w-64Q\,sB>0 .
\]
On each of the two branches of Q the first condition is a monotone turn-on. The second's leading coefficient is 177 on the first branch with negative constant, and -15 on the second branch, so the recorded integer interval arithmetic is exhaustive for this specific test. Costs or monotonicity of the true Wilf function itself are not inferred.

## Exact seams and the new frontier

For \(R\ge628\), \(\zeta\ge R-11>552\); the circular join removes \(\lambda\ge32/\zeta\). Else \(w>16B\) forces \(s>\zeta/2\), and \(sJ_7>2s+4R>\zeta+4R\ge5R-11>3112\). These widths satisfy the retreat guard and ideal range. The common ideal ledger covers through R7234, and at R7240 the independent affine large-aspect theorem \(R\ge5443+\lceil490\cdot11/3\rceil\) takes over (note: the ceiling value is 1797, so the boundary is exactly 7240).

The finite box R10…622 at s≤1555 has exactly **20,033** genuine widths and **1,636,458,036** physical prices (not arbitrary tuples). Applied in order, the exact disjoint cuts are **355,831,980** circular, **1,257,933,446** uniform physical transfers, **20,995,488** exact-priced forward exits above, **341,958** averaged physical B-filler, and **989,055** exact leading witness-price cells. The exact remainder is **366,109** physical prices at 2,086 width rows, s≤1151, through R436 (R430 itself has zero; do not interpolate). There is one R436 price, at s5,T6, with independently verified original conductor 22053188, genus 11145236 and W32486572; the route cross lower bound is 31547062. All R442…622 have an empty complement. Use the original exact physical graph / route solver for the remainder, not an assumption about ideal monotonicity.

Twelve independently computed original graphs confirm the exact-priced forward cut against real heads, prior-period gaps, true genus and both physical branches. At R40,s17, the cut turns on across T388→390 and switches branches across T412→414. In the final finite aspect R436,s5, T6 fails the forward score and T8 passes it, but actual W **falls** 32486572→32134497. This confirms the clipping is of a proved sufficient inequality, not an assumed monotonicity of Wilf.
