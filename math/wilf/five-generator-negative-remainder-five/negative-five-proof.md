# Wilf's inequality for the signed negative remainder-five chart

## 1. Exact theorem and original source

Let \(R\ge4\), \(R\equiv4\pmod6\), \(s\ge1\), and \((R-1)s-5\equiv4\pmod8\). Set
\[
 A=Rs-5,\qquad J=(A-s)/4,\qquad d=x=(J-4)/3\ge1.
\]
For every even integer \(0\le T<8d\), set
\[
 B=8A+1,\quad u=(17A+1)/2,\quad Z=4B+TA,\quad
 p=Z+x,\quad h=Z+2x,\quad a=Z+3x,\quad b=5a-8x,\quad w=4a.
\]
Then the numerical semigroup \(S=\langle8A,8B,8u,a,b\rangle\) has five primitive generators, multiplicity \(m=8A\), and parity quotient of embedding dimension six. For its conductor \(c_S\) and genus \(g_S\),
\[
 W=5(c_S-g_S)-c_S>0.
\]
This is the complete literal negative remainder-five family. It makes no claim for arbitrary five-generator semigroups. In particular it does not rely on any other signed remainder or on a conjectural bound.

The congruences give odd \(s,A,J\) and integral \(x\), with \(x\) odd; \(a\) is odd. In \(E_0=\langle A,B,u\rangle\) one has \(2u=B+9A\), \(u\bmod A=(A+1)/2\), and \(B\bmod A=1\). The oriented residues \(4+x,4+2x,J\) lie below \((A+1)/2\). Their least representatives in \(E_0\) are the pure \(B\) multiples with those counts: at most one \(u\) is needed, and using one requires more \(B\) and is larger. Thus
\[
p<(4+x)B,\qquad h<(4+2x)B,\qquad a<JB
\]
are genuine old gaps, by \(T<8x\). The even atoms \(8A,8B,8u\) are primitive; \(u<2B\) and \(u-B\) is not a multiple of \(A\), and the even atoms are too small for \(b\) or \(8a\). The odd \(a<b\) is primitive. Expressing \(b\) without \(b\), modulo eight, would require at least five copies of \(a\), more than \(b=5a-8x\). Coprimality follows from \(B\bmod A=1\) and odd \(a\).

The parity quotient has atoms \(4A,4B,4u,a,b,j_*=(a+b)/2=3a-4x\). In the nonzero classes modulo four, \(a\) is smallest; \(j_*<3a\); \(b<j_*+2a\), \(b<2j_*\), and \(b-a=4p\) uses a true old gap. The three small even atoms cannot use \(4a\) or \(a+j_*\) by size. This verifies quotient rank without assuming it.

## 2. Literal original phases, exact winds and ideal transfer

The relation \(3b=7a+8Z\) reduces the \(b\) count to \(0,1,2\). In physical residue \(ta+8rB\bmod 8A\), \(0\le t<8\), reduce the \(a\) count modulo eight and use \(2u=B+9A\). After removing base \(ta\) and dividing by eight the offsets from the three \(b\) counts are
\[
K=\{0,h,2h\}\ (t=0,1),\quad
P=\{0,h,p\}\ (t=2,3,4),\quad
Q=\{0,-x,p\}\ (t=5,6,7).
\]
For example, one \(b\) contributes \(a-x\) for \(t<5\) and \(-x\) otherwise; two contribute \(2a-2x\) for \(t<2\) and \(a-2x\) otherwise. For each group the 24 starts are \(f+i u+k a\), \(i\in\{0,1\},\,0\le k\le3\), and the further rays have prices \(B\) and \(w=4a\). This yields a bijective normalized chart for each \(T\). For an oriented residual \(v=p_0s+t'\) in \([0,A)\), the cheapest word within a positive wind \(z\) uses
\[
N_z=\left\lceil\frac{zA-v}{s}\right\rceil
    =Rz-p_0-\left\lfloor\frac{t'+5z}{s}\right\rfloor,\qquad
b_z=(t'+5z)\bmod s.
\]
Indeed \(b=v+Ns-zA\) increases with \(N\) within that wind. The zero wind uses pure \(vB\). The positive winds satisfy \((N_{z+\ell},b_{z+\ell})=(N_z+A/\gcd(s,5),b_z)\) for \(\ell=s/\gcd(s,5)\). Thus one whole positive period suffices. For \(s\ge5\), within a constant-floor block the first wind wins, and after the initial block consecutive block starts rise by at least \((R-1)w-4B>0\), since \(w>16B\). It suffices to keep pure \(B\), \(z=1\), and \(z=\lceil(s-t')/5\rceil\), with the **actual** \(B\) filler in both nonzero cases. At \(s=1,3\) use the complete period as stated, not the three-wind menu.

For each original phase let \(P_*\) be the least reduced head and let \(H_S\) and \(\bar V_S\) be the maximum and mean of the genuine original Apéry set modulo \(8A\). The three groups have weights \(2,3,3\) and maximal phase indices \(1,4,7\). Here \(c_S=H_S-m+1,\ g_S=\bar V_S-(m-1)/2\), whence
\[
 W=4H_S-5\bar V_S-\tfrac32(m-1).
\]
The price satisfies \(w=(129+4T)A-s>16B\), and \(\lambda=w/(sB)<(R-1)/3+73/(8s)\).

### 2.1 Exact ideal quarter score

For \(f=0,h,2h,p,-x\) use \(c_f=0,2,4,1,-1\), \(\ell_f=0,1,2,1,0\), and \(\gamma_f=0,2,4,9,7\), respectively. Let
\[
\nu=(R-1)/3,\quad j=3k+6i+c_f,\quad c=\gamma_f-8i-5k,\quad R'=((\nu j+2i)s+c)/4.
\]
The leading positions are \(s[\nu j+2i]_{4R}/4\), with ideal prices \((\ell_f+k)a\). To obtain an ideal head at a quarter left edge, for a residual \(4p_0+t\) use the minimum of
\[
g\lambda+t+4p_0,\qquad (g+4(R-p_0))\lambda+t,\qquad g=\ell_f+k
\]
over the 24 true start labels; prices are in units \(sB/4\). Each quarter has slope \(B\). If the weighted aggregate left-edge lines are \(S_A\lambda+S_B\) over the \(4R\) quarter positions per group, then \(\mu_{\rm id}=7\lambda/8+(S_A\lambda+S_B)/(16R)+1\) is the original mean in units \(sB\). A chosen right-limit head has reduced value \(h=(u_A\lambda+u_B+1)/4\). For its group phase \(t_i\) the score used is
\[
 4(t_i\lambda/4+8h)-5\mu_{\rm id}-10h/R .
\]
For \(R=4,\ 0\le\lambda\le2\), the following covers all prices. It is checked by comparing each selected affine winner against every candidate at both endpoints, giving 13,824 comparisons in the 144 group/position/interval combinations.

| \(\lambda\) | \(S_A,S_B\) | K position | \(u_A,u_B\) | 256 × (score − 2) |
|---|---:|---:|---:|---:|
| \([0,1/3]\) | 182,0 | 1 | 3,0 | \(1160\lambda+96\) |
| \([1/3,1]\) | 170,4 | 7 | 3,0 | \(1400\lambda+16\) |
| \([1,2]\) | 132,42 | 7 | 2,1 | \(272\lambda+1144\) |

For \(R=10,16,\ldots,5098\), the exact checker sweeps \(0\le\lambda\le(R-1)/3+1\) and proves a score at least \(2+(R/4)\min(\lambda,1)\). To do this, split each fine quarter's \(q\)-strip at each leading origin wrap. All increasing candidates have common slope in \(q\), as do all decreasing candidates, so the lower hulls of the two intercept sets give two lines per price interval. Insert the real price at which their crossing passes each integer \(q\) in the strip and split also at \(\lambda=1\). The exact two arithmetic progressions give the sum, and each progression's extreme gives a genuine quarter head. Choose one head whose score-minus-target is nonnegative at both price endpoints; it certifies the entire interval. This is an exact rational calculation, not sampled interpolation. Across all 849 aspects there are 726,320 intervals and 26,369,700 local pieces, with 140 independent direct ideal sums/head audits.

### 2.2 Transfer to a true original head and mean

For a physical normalization \(v=r-R'+UA\) the displacement relative to the ideal residual is \(\delta=-5U-c/4\). At the widths in this clause raw starts are in \([-x,2A)\). \(U=-1\) occurs only at raw \(-x,c=7\). For \(U=0\) a label \(c\le-19\) forces a start above \(A\); for \(U=2\) a label \(c\ge-8\) forces \(j\le10\) and a start below \(A\). Thus \(-31/4\le\delta\le9/2\), and \(U=1\) fits directly. Comparing the ideal at \(r-8\) advances the true fine coordinate by \([1/4,25/2]\), costing at most \(12.5B\) because the ideal only jumps downward and rises with slope \(B\). The true first wind costs at most another \(5B\), unit-box sampling at most \(B\), and five deleted samples less than \(5.1B\). The physical reduced mean is at most the ideal mean plus \(24B+u\).

For a proposed right-limit reduced head \(H=sBh\), take actual \(r=\lfloor\mathrm{edge}-19/2-5H/(Rw)\rfloor\). The zero start gives \(H/(Rw)\le1/(1+\lambda)+1/(R\lambda)\le1+s/(16R)\). The retreat is at most \(23.25+5s/(16R)<s/4\), valid in the high-width domains \(R=4,\ s\ge811\) and \(R\ge10,\ s\ge107\). Right clearance is at least \(5+5H/(Rw)\); the real first wind does not pass a fine seam, and the true later seam costs at least \(Rw((s-t')/5-1)\ge H\). The physical head is at least \(H-(19+5H/(Rw))B-2x\). Since \(w>16B\) and \(64x+40u+12A<47.5B\), the original inequality is
\[
 W\ \ge\ sB[\mathrm{score}]-1616B+1.5.
\]
The \(R=4\) score yields \(W\ge(2s-1616)B+1.5\), and the other scores yield \(W\ge(2s+4R-1616)B+1.5\) when that scalar bound is used. The mode \(\texttt{--controls}\), together with the aspect-four calculation, checks literal phase heads and preceding gaps independently of the score sweep.

## 3. Analytic short and large joins


Put \(\alpha=sB,\ \beta=w,\ m_0=\min(\alpha,\beta),m_1=\max(\alpha,\beta)\); \(\beta>16B\). The physical normalization \(\delta=-5U-c/4\in[-31/4,9/2]\) gives coarse deviation
\[
E_c=(t-t')/s+(3k+c_f)/12+\delta/s
\]
from \(q-jR/12\) for actual \(r=qs+t\). Thus \(|E_c|<5\) at \(s=3\), \(<4\) at \(s\ge5\), and \(<3\) at \(s\ge101\). Each true start price lies in \([-x,1.5\beta]\). If \(d_0(p)=\min(\alpha[p]_R,\beta[-p]_R)\), real pure B and the actual first wind give \(P_*(v)\le d_0(p_0)+\alpha\). For \(s\ge5\), every genuine nonzero wind count \(N_z\ge(R-1)z-p_0\), so \(P_*(v)\ge d_0(p_0)-\beta\). At \(s=3\) the same true floor bound is \(N_z\ge(R-2)z-p_0\), hence a \(2\beta\) loss. Uniformly even at \(s=1\), \(N_z\ge(R-5)z-p_0\).

### Moderate small widths

Each phase supplies all twelve evenly-spaced ideal coarse centers. Write \(C=R/12,\ H_c=C\alpha\beta/(\alpha+\beta)\), whose continuous unweighted mean is \(H_c/2\). At \(s\ge5\) take a slow fallback at directed ideal distance \([5,C+5]\) from one coarse center; physical drift gives cost at most \((C+9)m_0\). At most 132 bad integer \(q\)'s within five of a center lie in proportion \(<133/R\), contributing at most \(12m_0\) on average. On other \(q\)'s, a slow ideal winner charges at most \(4m_0\). A fast winner lies in one of 12 directed intervals of length \(Cm_0/m_1\), hence has average extra cost below \(6m_0\) by charging the minimum of \(4m_1,(C+9)m_0\) over at most \(12(Cm_0/m_1+1)\) integers. Unit-box coarse error and five missing physical samples add at most \(2m_0\) since \(5H_c/A<m_0\). With fine forward cost and real origin prices this gives reduced mean \(\le H_c/2+24m_0+\alpha+1.5\beta\).

With actual \(t=0\) take the slow-side integer displaced by 4 from the first coarse cusp (floor minus four or ceil plus four). Directed loss is at most \(9m_0\), plus the true wind loss \(\beta\) and origin \(-x\). Consequently
\[
W\ge10.5a+12H_c-1248m_0-40\alpha-92\beta-32x-12A+1.5.
\]
For \(s\le105\), \(\alpha\le7m_0\) from \(\beta>16B\). When \(\beta\le8\alpha\) the net charge is at most \(2264m_0\), dominated by \(12H_c\ge(R/2)m_0\) at \(R\ge5104\). When \(\beta\le4\alpha\), the charge is at most \(1656m_0\) if \(\alpha=m_0\), and at most \(1620m_0\) if \(\beta=m_0\). Thus at \(R\ge3322\) this closes all \(5\le s\le105\) on the moderate side of the true \(4sB\) seam. The leftover \(-32x-12A\) is smaller than \(2B\); the minimum coarse margin is \(5m_0\).

For \(s=3\) in the moderate regime \(\beta\le8\alpha\), use a slow fallback \([6,C+6]\), bad count at most 156 (ratio \(<158/R\)), costs respectively \(15,5,7,2\) units of \(m_0\) on bad/slow/fast/rounding, and cushion five at the coarse head. Actual head lower is \(H_c-11m_0-2\beta-x\), and mean upper \(H_c/2+29m_0+\alpha+1.5\beta\). The charge is \(1512m_0+40\alpha+124\beta\le2544m_0\), as \(m_0=\alpha\) and \(\beta\le8\alpha\). This proves strict W at \(R\ge5104\). At short-bridge threshold \(R\ge3322\) one instead sends all \(s=3\) to the \(4sB\)-heavy side since \(\beta>16B>4sB\). At \(s=1\) the moderate domain is empty.

### Moderate widths \(s\ge101\) at high aspect

Use paired coarse/fine ideal centers. Each coarse center contains two opposite fine quarter slots of its parity because \(\nu=(R-1)/3\) is odd. Put \(V=sB/4,\ \Omega=C\alpha\beta/(\alpha+\beta)\); matching and opposite centers in a fixed fine interval have coarse offsets 0 and \(V\). If \(V\ge Cm_0\) the opposites are dominated, giving paired ideal \(H=2\Omega+V,\ \mu=\Omega+V/2\). Otherwise the alternating centers give \(H=\Omega+(1+\theta)V,\ \mu=\Omega/2+V-V^2/(2C(\alpha+\beta))\), where \(\theta=\max(\alpha,\beta)/(\alpha+\beta)\). Thus \(32H-40\mu\ge(R/2)m_0+8V\), from \(\Omega\ge Cm_0/2,\theta\ge1/2\), and \(H\le2Cm_0+V\).

The real coarse comparison uses \(|E_c|<3\): matching slow fallback at \([4,2C+4]\); at most 108 bad integers (ratio \(<110/R\)) charge at most \(26m_0\) in mean; good slow winners at most \(3m_0\); fast winners within distance \(2Cm_0/m_1\) of a center have average below \(9m_0\) by clipping to \(\min(3m_1,(2C+7)m_0)\). Coarse+fine unit-box and the five missing samples add at most \(2m_0+2B\) because \(5H/A<m_0+B\). Compare the ideal at \(r-8\), so true fine drift adds at most \(12.5B\) and the true first wind at most \(5B\). With start cost and \(\beta\le8\alpha\), reduced mean is therefore \(\le\mu+52m_0+20B\).

For the true Q peak take slow coarse cushion 3 and fine \(t=\lfloor s/4\rfloor-b_0\) with \(b_0=10+\lceil5H/(R\beta)\rceil\). Left clearance is positive since \(b_0+8\le119/6+5s/(64R)<s/4\) at the stated bound. Right clearance is at least \(b_0-4.5\ge5+5H/(R\beta)\), so the first actual wrap does not cross the fine seam and the costs of all genuine later wind choices before starts are at least \(H\). Fine loss is at most \((b_0+9)B\le21B+V/24\); coarse loss at most \(8m_0\) and start loss at most \(x\). Thus
\[
W\ge10.5a+(R/2-2336)m_0+\big((5/3)s-1472\big)B-32x-12A+1.5>0
\]
because \(R\ge5104,\ m_0>16B\) in this regime.

### Heavy: actual true forward phase and all nonzero backwards words

The exact weighted ideal 12-slot multipliers for groups K/P/Q repeat \( (0,3,1,1,2,2),(0,1,1,1,2,2),(0,1,1,1,2,0)\). With \(D_0=AB/12,\lambda_0=a/D_0<2\) by \(p<(4+x)B\) and \(a=p+2x\), the original ideal upper mean is \(4D_0+12.5a\); ideal Q right limit after slot four is \(H_Q=D_0(1+\min(2\lambda_0,\lambda_0+1))\). The resulting ideal original W margins in the two intervals \(\lambda_0\le1,\lambda_0\ge1\) are \(D_0(12+29.5\lambda_0),D_0(44-2.5\lambda_0)\).

The actual price perturbation is in \([-2x,u]\) and position perturbation at most \(E=\lceil13s/12+2\rceil\). Indeed \(12(R'-jA/12)=(6i-j)(s-1)+(6i+4j+3c)\), with the first coefficient bounded in magnitude by 13, and across the 40 actual label types the second is between -9 and 37. For the actual forward mean use \(r-E\), increasing error by at most \(8((2E+1)B+u)\). Choose physical \(r=\lfloor5A/12\rfloor-E-g\) with \(g=\lceil s(H_Q/w+5)\rceil\). Real residuals are at most \(A-g\), the same ideal forward side is preserved by \(A/12>2E+g+1\), and every nonzero physical winding has cost before the start at least \(w(R-p_0-5)\ge H_Q\). This last inequality uses \(v\le A-g< Rs-g\), not a small-wind truncation.

If \(\gamma=w/(sB)\ge8\), \(g\le A/24+5s+1\), and subtracting \(32H_Q/\gamma\) from the ideal margin leaves at least \(8D_0\). The final loss is at most \((144E+160s+104)B+64x+40u+12A-1.5\), smaller than \( (316+583.5/s)sB\), so \((2/3)BA\) dominates at \(R\ge5104\) and also at \(s=1,R\ge3322\). If \(\gamma\ge4\), the sharper clearance \(g\le A/48+(11/2)s+1\) follows from \(H_Q\le D_0+2a\). At \(R\ge3322,s\ge3\) this still preserves the forward side. The ideal margin after \(32H_Q/\gamma\) is at least \(4D_0\). The same true remainder is now at most \(510.5sB\), smaller than \((1/3)BA\). These calculations cover the exact short-width \(w=4sB\) and the all-width \(w=8sB\) seams including literal \(s=1,3\).

### Improved short analytic bridge

The small-width calculation above gives, at \(s\ge5,\ \beta=w\le4sB=4\alpha\), \(12H_c=R m_0 r/(1+r)\), \(r=m_1/m_0\), and total coarse claim \(1248m_0+40\alpha+92\beta\). Do not replace \(r/(1+r)\) by \(1/2\) uniformly. When \(\beta\ge\alpha\), \(1\le r\le4\); at \(R=2770\) the numerator of ideal surplus over \(1+r\) is
\[
1390r-1288-92r^2,
\]
at least 10 since it is concave and its values at 1 and 4 are 10 and 2,800. When \(\alpha\ge\beta\) and \(s\le105\), \(1\le r\le7\) and the corresponding numerator \(1390r-1340-40r^2\) is at least 10 at the two endpoints. In either case the true residual \(-32x-12A+1.5\) is absorbed by more than \(2B\) worth of coarse surplus. Thus all these moderate prices close from \(R=2770\), not just from 3322. \(s=1,3\) have no \(4sB\)-moderate prices.

The same actual heavy argument above satisfies its clearance already at \(R\ge262\) whenever \(\gamma=w/(sB)\ge4\). Indeed \(E=\lceil13s/12+2\rceil\), \(g\le A/48+(11/2)s+1\), and \(2E+g+1\le A/48+(23/3)s+8<A/12\) by \(A=Rs-5\). At \(s\ge3\) the exact total error after deducting \(32H_Q/\gamma\) is at most \(510.5sB\), so \((1/3)BA\) dominates for \(R\ge1540\). At \(s=1\), \(\gamma>16\) and the stronger \(8D_0=(2/3)BA\) outweighs the at-most \(899.5B\) loss. Thus every actual \(R\ge1540\) with the literal heavy condition \(w\ge4sB\) is closed at all widths, including \(s=1,3\). Together these facts prove all widths and actual prices at all \(R\ge2770\): use the complete middle ideal for \(s\ge107\), the new short analytic seam for \(s\le105\), then §2 through 5098 and the direct large-aspect argument above. No price-dependent finite run needed for this join.

### Exact monotone cut inside the remaining heavy branch

For \(R\ge262\) and \(\gamma\ge4\), the ideal margin after deducting \(32H_Q/\gamma\) is at least \((12-32/\gamma)D_0\) on the entire actual \(\lambda_0=a/D_0<2\) domain. For \(\lambda_0\le1\), the surplus over this constant is \((29.5-64/\gamma)\lambda_0\ge0\). For \(\lambda_0\ge1\) the worst endpoint is 2, and the surplus is at least \(27-96/\gamma\ge3\). Thus
\[
W\ge AB-\frac{2AsB^2}{3a}-L,\quad
L=(144E+160s+104)B+64x+40u+12A-\tfrac32.
\]
With \(D_2=2(AB-L)\), whenever \(D_2>0\), the exact strict analytic \(a\)-threshold is
\[
a\ \ge\ \max\left(sB,\left\lfloor\frac{4AsB^2}{3D_2}\right\rfloor+1\right).
\]
It is a real upper-tail rule at fixed \((R,s)\), since \(a=a_0+AT\) and the entire proof preserves a genuine forward head. It is not a claim that W itself is monotone; below the threshold may still pass and is not discarded.

## 4. Disjoint joins and finite replay

| Actual aspects | Actual widths and prices | Exact coverage |
|---|---|---|
| \(R=4\) | \(s=11,19,\dots,803\) | 100 exact finite rows, all original prices |
| \(R=4\) | \(s\ge811\) | three exact rational ideals and actual phased true 5-wind transfer |
| \(10\le R\le64\) | all widths/prices | ten-exact-aspect theorem, with separate high-width and finite ledgers |
| \(70\le R\le2764\) | \(s> \max(105,\lfloor(1616-4R)/2\rfloor)\) | exact rational ideal and true \(s\ge107\) transfer |
| \(70\le R\le2764\) | remaining \(s\) | unified exact finite ledger below |
| \(2770\le R\le3316\) | all widths/prices | high-width ideal plus short analytic \(w=4sB\) split at \(s=105/107\) |
| \(3322\le R\le5098\) | all widths/prices | high-aspect joined packet, with same short seam |
| \(R\ge5104\) | all widths/prices | direct analytic theorem, with physical \(w=8sB\) split |

### Direct original finite kernel

For each literal width row let \(T=2j,\ 0\le j\le4d-1\). First remove the true analytic heavy upper-tail \(j\)'s via the exact monotone \(a\)-criterion in §3, or the stronger \(w\ge4sB\) rule at \(R\ge1540\). Then on every surviving \(s\ge107\), intersect each explicit rational ideal price interval with closed affine half-lines for every head score at most \(1616B\). Their exact integer price union is the **direct** set; its complement within the non-heavy set is strictly transferred. Both exclusions are disjoint by construction. All remaining \(s<107\) are sent directly to the original engine.

The original engine computes the actual source Apéry sums and maxima by cutting genuine coarse progressions or fine-stride-five strips at every origin wrap and actual first-wind seam \(t'=s-5\). Equal-slope alternatives reduce to one minimum intercept in each direction; the single exact integer crossing between the two remaining lines yields exact sums and maxima of two true arithmetic progressions. Retain the whole real wind period at \(s=1,3\). At fixed physical \((R,s)\), all candidates in the bijective **normalized phase/residue chart** are affine nondecreasing prices in \(T\) (the corresponding literal original residue label itself can rotate). Hence the genuine F and g are nondecreasing, and \(4(F(T_l)+1)-5g(T_u)>0\) proves every physical price in a closed interval. Otherwise bisect, and reject any uncertified singleton. No use of monotone W.

Independent BigInt arithmetic audit: 7,642 rows contain 173,136,400 original prices. After true heavy pruning (**145,665,684** prices) the maximum possible candidate bound is 288,542,814,349,962; largest possible single-strip sum is 1,826,894,364,443,775, from exact integer arithmetic over every nonempty row including excluded ideal prices. The unpruned price cap can exceed \(2^{53}\), so this integer Number fast kernel is only used after the genuine analytic cutoff. All candidate additions/single residues stay exact under the audited safe caps; row arithmetic uses integer chunks and BigInt for genus, rational price exclusions, and cross-end signs. Before the full replay, 216 actual small cases compared the fast kernel with independent BigInt strip calculations and raw original Dijkstra, including the tiny actual periods. In the finite full replay, every batch minimum is separately recomputed with raw original Dijkstra at its two exact endpoints.


### 16-batch ledger

| R window (physical aspects only) | rows | direct prices | heavy | ideal transfer | direct intervals | endpoints | min cross |
|---|---:|---:|---:|---:|---:|---:|---:|
| 70–118 | 697 | 194893 | 0 | 6402223 | 1000 | 1999 | 5394 |
| 124–196 | 793 | 480248 | 0 | 9586068 | 1576 | 3152 | 298 |
| 202–298 | 655 | 992176 | 0 | 7300492 | 2218 | 4436 | 9905 |
| 304–448 | 383 | 713728 | 1537619 | 705289 | 2565 | 5130 | 1671 |
| 454–598 | 331 | 124301 | 2944031 | 0 | 1789 | 3578 | 50470 |
| 604–748 | 331 | 87079 | 3851293 | 0 | 1617 | 3234 | 431617 |
| 754–898 | 332 | 74449 | 4761503 | 0 | 1548 | 3096 | 441968 |
| 904–998 | 212 | 42568 | 3506744 | 0 | 944 | 1885 | 3439470 |
| 1000–1174 | 397 | 78088 | 7545732 | 0 | 1742 | 3484 | 7838993 |
| 1180–1354 | 398 | 78034 | 8810326 | 0 | 1740 | 3480 | 47824048 |
| 1360–1534 | 397 | 78028 | 10073832 | 0 | 1740 | 3480 | 91775513 |
| 1540–1774 | 530 | 104040 | 15398440 | 0 | 2320 | 4640 | 113865409 |
| 1780–2014 | 530 | 104040 | 17645640 | 0 | 2320 | 4640 | 182679703 |
| 2020–2254 | 530 | 104040 | 19892840 | 0 | 2320 | 4640 | 266187629 |
| 2260–2494 | 530 | 104040 | 22140040 | 0 | 2320 | 4640 | 329832323 |
| 2500–2764 | 596 | 116892 | 27557644 | 0 | 2607 | 5214 | 413535193 |
 
The unified remaining aspect range has **7,642** actual width rows, **173,136,400** prices. The disjoint coverage is **145,665,684** analytically heavy, **23,994,072** exact rational ideal transfers, and **3,476,644** direct values covered by **30,366** intervals with **60,728** cached endpoint evaluations. No uncovered singleton or nonpositive accepted interval. The smallest certified cross margin is **298** at actual (R,s,T_low,T_high)=(124,11,444,886); independent original Dijkstra recomputed all 16 batch minima at both endpoints. The most expensive original-kernel candidate guard among directly tested rows was 55,751,236,397,034 (strictly below the independently bounded 288,542,814,349,962 limit). Window 904–998 contains actual aspects only through 994; the next actual aspect is 1000.

The three finite contributors across the entire theorem (aspect four, aspects 10–64, and this unified complement) represent 177,042,828 literal bounded-domain price parameters: 3,603,321 direct, 27,773,823 ideal transfers, and 145,665,684 heavy. These counts exclude the analytically settled infinite parameter domain and are never raw unpruned original enumerations.

## 5. A literal one-B 100th wind

At any actual \(R\equiv4\bmod6\) of the original negative remainder-five chart, fix \(L\ge2,\ T=0\), and admissible \(s>(68R+20)L+60\). Let \(r=s-5L+1\). Then in **every** original phase \(t=0,\ldots,7\), the unique minimum word in the Apéry residue \(t a+8rB\bmod8A\) is
\[
Y_t=(t+32(RL-1))a+8B.
\]
Its divided physical negative winding is exactly \(L\), with one literal B filler. This falsifies any bounded winding number across varying actual width (and the literal old remainder-three later choice at this residue). Not a Wilf counterexample.

Proof. The zero start with \(N=RL-1,z=L\) gives filler one. Write any real start \(4R'=\mu s+c\) with \(\mu=\nu(3k+6i+c_f)+2i,\ c=\gamma-8i-5k\), \(\nu=(R-1)/3,\ c_f=0,2,4,1,-1,\ \gamma=0,2,4,9,7\) for \(f=0,h,2h,p,-x\). Its actual price is at least \(-x\). For a competitor at most the displayed price, \(N\le RL-1\) because \(w>B+x\); and \(4q<68RL\) for its B filler \(q\), since \(w<17B\) at \(T=0\). As \(s>5L\), \(Ns<LA\), thus real \(z=\lfloor(v+Ns)/A\rfloor\le L\). Normalize \(v=r-R'+UA\), where \(U\in[0,2]\) because \(r+x<A\) and \(-x\le R'<2A\). Put \(\xi=z-U-L\in[-L-2,0]\). The exact physical equality gives
\[
4q\equiv20\xi+4-c\pmod s.
\]
Its right representative lies in \([-20L-45,27]\); our strict width bound makes it equal to \(4q\), not just congruent. Consequently \(c\equiv0\bmod4,\ q=5\xi+1-c/4\), and \(N-(RL-1)=R\xi+\mu/4\).

The actual \(c\) divisible by four are \(4,0,-4,-8,-16\). When \(\xi=0\), \(\mu>0\) except at the actual zero start, which gives exactly \(q=1\). The only possible \(\xi<0\) with \(q\ge0\) is \(\xi=-1,c=-16\); the labels are \(h,i1,k2\) and \(-x,i1,k3\), both with \(\mu/4=(7R-4)/6\ge R\). At equality \(R=4\) their start price exceeds B, so cannot tie even with \(q=0\). This proves uniqueness across all literal starts and winds. Reducing any original triple of b introduces four actual B letters, inconsistent with the unique normalized one-B word; reducing two u introduces m, impossible in an Apéry word. Thus the original factorization is unique as well.

For \(R=4,s=29267,L=100\), phase 1 true \(Y=48{,}120{,}637{,}125\); deleting earlier capability by restricting to the old offset-three wind menu yields \(51{,}122{,}132{,}445\), above the actual maximum \(50{,}965{,}618{,}973\). Retaining raw first but banning later one-B filler gives at least \(48{,}211{,}478{,}013\). Independent original \(F=50{,}964{,}682{,}469,\ g=25{,}488{,}407{,}210,\ W=76{,}416{,}693{,}830\). Four original controls in the master check all eight literal phases, independent Dijkstra, direct nonnegative-factorization membership, and the previous-period gap.

## 6. Offline replay

The companion `negative-five-master.js` assembles the three bundled `.js.part` slices, verifies the assembled source digest, and runs the exact proof. Keep the four replay files next to each other. Apart from those bundled files it takes no input and uses only built-in JavaScript. Node commands:

```text
sha256sum -c SHA256SUMS
node negative-five-master.js --full
node negative-five-master.js --quick
node negative-five-master.js --batch=0
```

The default is \(\texttt{--full}\). Its selected modes are \(\texttt{--controls}\), \(\texttt{--ideal}\), \(\texttt{--finite}\), \(\texttt{--bounds}\), and one of the 16 direct batches \(\texttt{--batch=0}\) through \(\texttt{--batch=15}\). \(\texttt{--quick}\) is only a smoke check, not a full theorem replay. The 16 batches and original source safeguards are regenerated, not loaded from a results file. The expected count/digest records do not constitute certification without the exact checker.

The aspect-four bounded complement separately covers 40,000 literal prices in 100 rows, 467 intervals and 934 cached endpoint evaluations, with twelve independent original minima and least cross margin 3,830. For aspects 10 through 64 the following additional finite ledger is disjoint from the unified one:


| R | max finite s | rows | direct prices | half-line transfers | direct intervals | endpoints | min cross margin |
|---|---:|---:|---:|---:|---:|---:|---:|
| 10 | 788 | 98 | 3433 | 112599 | 139 | 277 | 880 |
| 16 | 776 | 97 | 4210 | 184746 | 120 | 239 | 25198 |
| 22 | 764 | 95 | 5110 | 247590 | 114 | 226 | 43224 |
| 28 | 752 | 94 | 6082 | 310510 | 107 | 212 | 24963 |
| 34 | 740 | 93 | 8168 | 368668 | 101 | 201 | 22041 |
| 40 | 728 | 91 | 9269 | 424255 | 103 | 206 | 144823 |
| 46 | 716 | 89 | 10281 | 465691 | 102 | 203 | 58 |
| 52 | 704 | 88 | 11197 | 513283 | 103 | 205 | 68179 |
| 58 | 692 | 87 | 14003 | 555673 | 106 | 211 | 1126 |
| 64 | 680 | 85 | 14924 | 596736 | 102 | 204 | 239929 |

Totals: **917** physical \((R,s)\) rows, **86,677** directly covered prices in **1,097** disjoint intervals with **2,184** cached endpoint evaluations, and **3,779,751** different prices covered only by the model-to-original transfer. All ten actual cross minima independently match original Dijkstra. The smallest is **58** at \(R=46,s=5,T_l=0,T_u=32\), not the value of W at a singleton. Original admissibility, no interpolation and no terminal-conductor assumption are explicit.
