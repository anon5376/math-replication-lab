# Wilf's inequality for the negative remainder-three ratio-five family

## 1. Exact original-source statement and admissibility

Let \(R\ge4\) with \(R\equiv4\bmod6\) and \(s\ge1\) with \((R-1)s\equiv7\bmod8\). Put
\[
A=Rs-3,\qquad J=(A-s)/4,\qquad d=x=(J-3)/3\ge1 .
\]
For any even integer \(0\le T<8d\), put
\[
\begin{split}
B&=8A+1,\qquad u=(17A+1)/2,\qquad Z=3B+TA,\\
p&=Z+x,\quad h=Z+2x,\quad a=Z+3x,\quad b=5a-8x,\quad w=4a,\quad m=8A .
\end{split}
\]
The original numerical semigroup \(S=\langle m,8B,8u,a,b\rangle\) has embedding dimension five and multiplicity \(m\). With true conductor \(c\) and genus \(g\), \(W=5(c-g)-c>0\). Its parity quotient has embedding dimension six. This is only the specified signed negative remainder-three family, not a result for all \(m=8A\), all five-generator semigroups, or all ratio-five sources. No theorem or code for the opposite sign or for offset one is assumed.

The congruences make \(s,A,J\) odd and \(d\) a positive integer. In \(E_0=\langle A,B,u\rangle\), \(2u=B+9A\) and \(u\bmod A=(A+1)/2\). The oriented residues \(3+x,3+2x,J\) of \(p,h,a\) are positive and less than \((A+1)/2\). Their least old values are pure \(B\), because one \(u\) requires strictly more \(B\) letters and two are replaced. The price restriction \(T<8d\) implies \(p<(3+x)B,\ h<(3+2x)B,\ a<JB\); these are literal old gaps. Furthermore \(B<u<p,\ a>8A,\ b>8u,\ a\) is odd, and \(b<5a\). Thus the three original even generators cannot use \(b\) or eight \(a\) by size and are old primitives. The odd \(a\) has smaller price than \(b\), and an \(a\)-word for \(b\) would need at least five \(a\) modulo eight. All five are primitive. Cofiniteness follows from \(B\bmod A=1\) and \(a\) odd.

For the parity quotient the actual generators are \(4A,4B,4u,a,b,j_*=(a+b)/2=3a-4x\). Its three multiples of four cannot use \(a+j_*\) or four \(a\) by size. Since \(j_*\equiv3a\bmod4\) and \(j_*<3a\), it is primitive. The only candidate \(j_*\)-word for \(b\) starts with \(j_*+2a>b\). The only cheaper \(a\)-word would require \(b-a=4p\) with \(p\in E_0\), excluded by the actual old gap.

Reduce any triple of \(b\) by \(3b=7a+8Z\). In the physical phase \(t a\bmod8\), \(0\le t<8\), \(b\)-counts 0, 1 and 2 give divided offsets \(K=\{0,h,2h\}\) for \(t=0,1\), \(P=\{0,h,p\}\) for \(t=2,3,4\), and \(Q=\{0,-x,p\}\) for \(t=5,6,7\). In fact one \(b\) contributes \(5a-8x\): the least compensating \(a\)-count gives divided offset \(-x\) at \(t\ge5\), else \(a-x=h\). Two \(b\) contribute \(10a-16x\): the offsets are \(a-2x=p\) at \(t\ge2\), else \(2a-2x=2h\). Arbitrary further eight \(a\) are the divided \(a\)-edge. Reduce \(2u\) and group divided \(a\) powers by four; each phase uses the 24 true start choices \(o=f+i u+k a,\ i\in\{0,1\},0\le k\le3\), with remaining edges \(A,B,w\). For \(P_*(v)=\operatorname{Ap}(\langle A,B,w\rangle;A)_v\), the physical head at \(t a+8rB\pmod{8A}\) is exactly
\[
t a+8\min_o\!\big(o+P_*([r-o]_A)\big).
\]
Here \(w\equiv-s\bmod A\). The actual groups have multiplicities \(2,3,3\), maximal phase indices \(1,4,7\). If \(H_S,\bar V_S\) denote the physical Apéry maximum and mean, \(c=H_S-m+1,\ g=\bar V_S-(m-1)/2\), and
\[
W=4H_S-5\bar V_S-\tfrac32(m-1).
\]

## 2. All physical negative windings before pruning

At oriented residual v=p_0 s+t'∈[0,A), 0≤t'<s, every physical negative wrap z≥1 first occurs at
```
N_z=ceil((zA−v)/s)=Rz−p_0−floor((t'+3z)/s),
b_z=(t'+3z) mod s.
```
Here s<A for every admissible source. The true price in the wrap increases with ray count, so its first representative is cheapest. In a constant floor((t'+3z)/s) block the first representative's cost grows strictly in z, with slope Rw+3B. For s≥5, each positive block start is reached, with filler 0,1 or2, and successive starts have ΔN≥R−1. Thus their prices strictly increase by at least (R−1)w−2B>0. The **exact** reduced menu consists of pure B, true first wrap z=1, and true first fine-block change z=ceil((s−t')/3), retaining its physical B filler. These two positive choices can coincide. For s=1 or3, the B filler is constant across wraps and N_z respectively is (R−3)z−p_0 or (R−1)z−p_0, so pure B and true wrap 1 suffice. No modulo-one phantom first-wrap or later fine-block shortcut is assumed. In particular w=(97+4T)A−s>12B by A−s>12.

## Literal all-original-phase obstruction to modulo-one pruning

At T=0 choose L≥2, gcd(s,3)=1, s>(52R+12)L+50. Set r=s−3L+1. In every original phase t the unique Apéry word at t a+8rB is
```
Y_t=(t+32(RL−1))a+8B.
```
It uses physical wrap L and one literal B in divided units.

For an actual start f+i u+k a write 4R'=μs+c, μ=η+2Ri+(R−1)k, c=γ−4i−3k. Here ν=(R−1)/3 and, in order 0,h,2h,p,−x, η=0,2ν,4ν,ν,−ν and γ=0,2,4,7,5. Normalize v=r−R'+U A∈[0,A). At physical wrap z and ray count N define q=v+Ns−zA, B filler, and y=z−U. The candidate f=i=k=0 with N=RL−1 and z=L gives q=1. Any competitor at most this price has N≤RL−1 since B+x<w. At T=0 w<13B implies 4q<52RL+8. The allowed Ns are <LA since s>3L, so z≤L. Raw indices are in [−x,(19R−13)s/12+7/4]<2A, and r+x<A, giving U∈[0,2]. Thus ξ=y−L∈[−L−2,0]. Modulo s,
```
4q ≡ 12ξ+4−c.
```
The RHS lies in [−12L−31,17]. The s inequality forces the nonnegative representative equal exactly; c divisible by four and q=3ξ+1−c/4. Substitution into the real equation gives N−(RL−1)=Rξ+μ/4.

All actual c divisible by four are 4,0,−4,−8. For c=4,0,−4 the nonnegative q forces ξ=0, then μ positive except the zero start; for it q1. For c=−8 the only starts are h,i1,k2 and −x,i1,k3. The only possibly cheaper ξ=−1 yields q0 and μ/4=(7R−4)/6≥R. At equality R4 their actual start cost is >B, so neither ties. This proves uniqueness through all 24 physical starts in every original phase. Removing an original triple of b would introduce at least three B letters, inconsistent with the single B of the unique winner, and twice u would introduce m. Therefore original, not merely normalized, factorization uniqueness holds.

In the largest explicit example R4,s22061,L100, phase1 true Y=27,258,894,433, original F=29,380,786,964, g=14,694,310,363, W=44,051,596,045. Retaining true physical prices but restricting to wrap 0,1 or the old modulo-one later choice s−t' overprices it at 29,481,861,705 (above the entire true original maximum). Requiring B-free later words gives ≥27,310,427,177. A separate fictitious carry price obtained from the old formula also fails. These are actual semigroup obstructions to the shortcut, not Wilf counterexamples.

## Admissibility falsifiers and exact controls

At R4,s5 the raw congruence still holds, but d=0 and b=5a literally collapses the original generator list. At genuine R4,s13, taking the forbidden even T=16=8d makes p=5B=1965 an actual old member and makes quotient generator b=a+4p=9829 reducible; no such late case is covered by the rank-six proof. Exact source conditions matter.

## 3. High-aspect analytic proof

### True normalization and two exact price inequalities

Let α=sB, β=w, m_0=min(α,β), m_1=max(α,β). The physical start normalizer gives raw R'=((ν j+2i)s+c)/4, ν=(R−1)/3, j=3k+6i+c_f and c=γ−4i−3k, γ=0,2,4,7,5 as f=0,h,2h,p,−x. Raw bounds give U∈[−1,2], and the actual correction δ=−3U−c/4 has the sharper limits
```
−21/4≤δ≤5/2.
```
If U=−1 its only possible raw negative start is −x, c=5, giving δ=7/4. At U0, c≤−11 forces one of f0,i1,k3 or h,i1,k3, with raw index>A, impossible. At U2, c≥−2 forces j≤10 by the carrier list, and raw ≤(10R−4)s/12+7/4<A, impossible; thus c≤−3. Other U obey the bounds directly. This is a true correlation of origin and normalization, not free shift variables.

In actual r=qs+t, write p_0=floor(v/s), t'=v mod s. Its coarse residual differs from q−jR/12 modulo R by E_c=(t−t')/s+(3k+c_f)/12+δ/s. Thus |E_c|<4 for s≥3 and <3 for s≥101. Real start price in [−x,5a+u] lies below 1.5β. For s≥3 the true negative ray prices always satisfy
```
d(p_0)−β ≤ P(v) ≤ d(p_0)+α,
d(z)=min(α[z]_R,β[−z]_R).
```
Pure B and the real first wrap give the upper. For all z≥1 the actual N_z=Rz−p_0−floor((t'+3z)/s)≥(R−1)z−p_0, giving the lower. At every s≥1 a genuine wrapped alternative costs at least β(R−p_0−3), by floor((t'+3z)/s)≤3z. These inequalities permit actual last fine positions rather than excluding them.

## Moderate w≤8sB, s≤99

Because w>12B, moderate cannot occur at s1; use s≥3 above. Model only the 12 evenly spaced coarse ideal positions (every actual phase has all of them), spacing C=R/12, using d. The continuous ideal height H_c=Cαβ/(α+β), mean H_c/2. An actual slow fallback in the proper direction is always available with ideal distance between 5 and C+5, costing at most (C+9)m_0 extra. At most 132 integer q are within distance four or five of those twelve positions; counting all within five gives at most 132, physical proportion <133/R. Their average charge is ≤12m_0. Good slow winners charge ≤4m_0. A fast ideal winner lies in one of 12 directed intervals of length C m_0/m_1, as the ideal slow alternative costs ≤C m_0. Its mean charge is <6m_0 from at most 12(C m_0/m_1+1) integers and the clipped excess min(4m_1,(C+9)m_0). Unit-box rounding (integrate on the slow side) and the at most three omitted actual samples add ≤2m_0 (since 3H_c/A<m_0). Thus actual phase mean ≤H_c/2+24m_0+α+1.5β.

Use literal q=floor(q*)−4 for slow forward or ceil(q*)+4 for slow backward, q*=βC/(α+β) in the first coarse interval; t=0 is physical. The directed triangle inequality and |E_c|<4 lose at most 9m_0 at every true start; Q≥H_c−9m_0−β−x without any fine-seam condition. Hence W≥10.5a+12H_c−1248m_0−40α−92β−32x−12A+1.5. Since α≤9m_0 (s≤99, β>12B), β≤8m_0 and H_c≥R m_0/24, net coarse charge ≤2344m_0. For R≥4822, that leaves ample positive margin even at s3. In fact this same part works for R≥4456,s≤65 because α≤6m_0 decreases the net charge to 2224m_0.

## Moderate w≤8sB, s≥101

Use the original 24-start paired ideal model, with coarse spacing C=R/12 and fine quarter D=s/4. Each coarse index j supplies two opposite fine slots of parity j (because ν=(R−1)/3 is odd). Write V=DB, Ω=Cαβ/(α+β). In a fixed fine interval, matching coarse centers cost 0 plus fine progress and opposite centers V plus it. If V≥Cm_0, the opposite centers are dominated and coarse height/mean are 2Ω,Ω. Otherwise alternating 0,V centers give coarse peaks Ω+αV/(α+β) and Ω+βV/(α+β); elementary interval areas give mean Ω/2+V/2−V²/[2C(α+β)]. Add fine head V and mean V/2. In both regimes their true paired-model H,µ_G satisfy 32H−40µ_G≥(R/2)m_0+8V and H≤2Cm_0+V.

For the actual upper compare fine t−6, bringing physical fine drift into [3/4,17/2]; the real first wrap increases the model term by at most 3B (if it wraps internally the first term only gets smaller than this upper). For the actual coarse comparison use the same matched slow fallback at distance [4,2C+4]. At most 108 bad indices within four of the 12 centers occupy <110/R of the original rows and contribute ≤26m_0. On good rows a slow winner loses ≤3m_0; a fast winner's ideal distance ≤2Cm_0/m_1 by matching slow fallback, so at most 12(2Cm_0/m_1+1) integers are eligible; charged ≤min(3m_1,(2C+7)m_0) yields <9m_0. One-sided error integrates q,t for ≤m_0+B; omitting three points adds at most 3H/A<m_0+B. Including true start cost the reduced mean is ≤µ_G+40m_0+14B+1.5β≤µ_G+52m_0+14B.

For a literal Q peak use the earlier slow-side q cushion of 3, losing ≤8m_0 by |E_c|<3, and fine t=floor(D)−b_0 with b_0=6+ceil(3H/(Rβ)). Since 3H/(Rβ)≤1/2+3V/(Rβ) and s≥101, every ideal fine distance stays in its correct actual strip under δ∈[−21/4,5/2]. The right clearance s−t'≥b_0−5/2≥3+3H/(Rβ). Thus the actual first term has no internal fine wrap at the probe and is ≥its corresponding ideal term after physical displacement; the true later seam is ≥Rβ((s−t')/3−1)≥H. The fine lower loss ≤(b_0+7)B≤15B+V/24, and the actual start can cost at least −x. So reduced Q≥H−8m_0−15B−V/24−x. The original W bound is
```
W ≥10.5a+(R/2−2336)m_0+((5/3)s−1040)B−32x−12A+1.5.
```
Since R≥4822 gives R/2−2336≥75, m_0>12B, and s≥101, the sum of the two coarse/fine terms is ≥(900+505/3−1040)B>28B>44A. This is strictly positive; the cutoff can use R≥4822 even when the actual fast slope is much steeper.

## Heavy w≥8sB, all s≥1

Take the weighted ideal 12-slot forward grid with positions jA/12, actual phase weight multipliers K=(0,3,1,1,2,2), P=(0,1,1,1,2,2), Q=(0,1,1,1,2,0) repeating every six. True price errors [−2x,u], position error ≤E=ceil(13s/12+8) by the exact raw indices. Put D_0=BA/12, λ_0=a/D_0<2 by p-gap. The ideal Q lower at slot4 right limit is H_Q=D_0(1+min(2λ_0,λ_0+1)); ideal original upper mean ≤D_0(4+12.5λ_0) using the same-slot origin. Their ideal margin is ≥D_0(12+29.5λ_0) for λ_0≤1 or D_0(44−2.5λ_0) for λ_0≥1.

Use r−E for the upper (actual pure B allowed, add 8[(2E+1)B+u] in original mean). For actual lower use r=floor(5A/12)−E−g with g=ceil(s(H_Q/w+3))≤A/24+3s+1. Since A/12>2E+g+1, the true forward price stays ≥H_Q−(2E+g+1)B−2x, and all real residuals ≤A−g. Hence every genuine nonzero wrap costs at least w(R−p_0−3)≥w(g/s−3)≥H_Q before its start, even at s=1. With γ=w/(sB)≥8, Bg≤H_Q/γ+(3s+1)B. Subtracting 32H_Q/γ leaves at least 8D_0 ideal margin. Thus W≥(2/3)BA−(144E+96s+104)B−64x−40u−12A+1.5>0: subtracted divided by sB is ≤1706.5, while (2/3)A/s≥(2/3)(4822−3)>3212. The same heavy bound works whenever its inequality and coarse clearance hold (in particular R≥4456 for every s). This closes the real w=8sB seam along with both moderate regimes. It uses no new small-s computational assumption.

The paired-grid inequality uses no numerical inference. When \(V\ge C m_0\), \(32H-40\mu_G=24\Omega+12V\). Otherwise, with \(\theta=\max(\alpha,\beta)/(\alpha+\beta)\), the gap is \(12\Omega+(32\theta-8)V+20V^2/(C(\alpha+\beta))\). Since \(\Omega\ge C m_0/2\) and \(\theta\ge1/2\), both expressions dominate \((R/2)m_0+8V\). In the heavy 12-slot grid the average weight multipliers in the three groups are \(3/2,7/6,5/6\); with physical phase counts \(2,3,3\), the weighted starts and phase contributions total \(12.5a\). The within-slot average contributes \(4D_0\). On the ideal Q right limit after slot four, the two nearest relevant predecessors give \(D_0+2a\) and \(2D_0+a\); other positive-weight predecessors are dominated, weight-zero predecessors are farther and \(\lambda_0<2\). These compute the ideal inequalities used above.

### Short-width bridge, R≥3322 and s≤65

The moderate coarse proof above also works for w≤4sB at these s. If β≥α then α=m_0 and β≤4m_0, so net coarse charge is at most (1248+40+4·92)m_0=1656m_0. If β≤α then α≤6m_0, giving at most 1580m_0. The gap R/2−1656≥5 and m_0≥3B at physical moderate s≥3 imply strict positivity. s1 is always in the old heavy w≥8sB domain (w>12B), whose original bound works at R≥3322.

For heavy w≥4sB and s≥3, the same weighted forward ideal head and exact coarse barrier work. Put γ=w/(sB). Since λ_0=3γs/A, the more accurate clearance g=ceil(s(H_Q/w+3)) obeys g≤A/(12γ)+(7/2)s+1≤A/48+(7/2)s+1, even when γ is near 4: use H_Q≤D_0(1+2λ_0). Thus A/12>2E+g+1 is still true. Deducting 32H_Q/γ from the ideal margin now leaves ≥4D_0 (below λ_0=1 the residual is ≥D_0(4+13.5λ_0), above ≥D_0(28−10.5λ_0)). The same real-source remainder costs (144E+96s+104)B+64x+40u+12A are divided by sB at most 252+(1296+104+54.5)/3<737, whereas (1/3)A/s≥(3322−1)/3=1107. Strict positivity follows above w=4sB with overlap at the true seam. No numerical cutoff on T or subtle last fine position is used. This fills all physical s≤65 at R≥3322.

## 4. Exact intermediate quarter model and physical transfer

### Ideal score: correct deduction for the negative three-fold seam

The true 24 starts in each phase have leading quarter positions μ=ν(3k+6i+c_f)+2i modulo4R and ideal price (ℓ_f+k)a, ν=(R−1)/3. The exact raw correction differs (c=γ−4i−3k with γ=0,2,4,7,5), but the leading weighted quarter chart has normalized λ=w/(sB) and base min(p_0,λ(R−p_0))+t'/s. On each ideal coarse q strip, where no actual leading origin residue wraps, the full 24-start model is min(4q+U(λ),−4λ q+D(λ)) in fourfold scale, each strip intercept a lower envelope of explicit affine lines. Record all rational events of exact integer crossing floor((D−U)/(4(1+λ))), then sum the two progressions and test one fixed real head line at both endpoints of each common interval. This is an exact price forest, not numerical sampling.

For the ideal right height h_{ij} and mean µ_id in sB units, the tested score is
```
4(t_i λ/4+8h_{ij})−5µ_id−8 h_{ij}/R.
```
The entire model 0≤λ≤(R−1)/3+1 is certified at least 5/2 at R4, and at least 2+(R/4)min(λ,1) for every R=10,16,…,4822. All 804 aspects, 650,032 rational pieces and 23,611,252 local strip pieces passed, with 108 independent all-start sums and candidate heads.

## Actual physical transfer and seam guard

With the original raw normalization v=r−R'+U A, exact residue correction is δ=−3U−c/4. The **correlated** bound −21/4≤δ≤5/2 follows the actual label proof in §3, and also applies throughout this transfer domain R≥10,s≥67 or R4,s≥429: real raw inequalities R'<2A and c≥−2⇒j≤10 ⇒ R'<A hold at these values, and c≤−11 ⇒ j≥15 ⇒ R'>A. Thus U2 only c≤−3; U0 only c≥−10; U−1 only raw −x with c5. Both sharp physical endpoints are checked at R334,s67.

For actual upper means use ideal r−6; forward drift is in [3/4,17/2] while the real first wrap adds at most 3B to its corresponding ideal first term (an internal fine wrap makes it less, not greater). All normalized model prices grow at most B per unit including across the downward jumps. Add u, unit-box rounding B and the three omitted physical samples by 3H/A≤3.25B because the zero origin gives H≤RsB. Each reduced mean increases by at most 16B+u.

For a chosen ideal reduced head H at edge=(j+1)s/4, probe exactly r=floor(edge−11/2−3H/(Rw)). The zero ideal origin gives H/(Rw)≤1/(1+λ)+1/(Rλ)≤1+s/(12R). Therefore retreat plus the maximum behind correction is <11.75+3H/(Rw)≤14.75+s/(4R), strictly less than s/4 at R≥10,s≥67 and at R4,s≥429. The right clearance after δ is ≥3+3H/(Rw)>3, so v remains in [0,Rs−3); the true first wrap does not internally wrap its B filler. The actual extra later seam costs ≥w(R ceil((s−t')/3)−p_0−1)≥Rw((s−t')/3−1)≥H before its start. The genuine reduced rising lower loses ≤B(12+3H/(Rw))+2x. Since 64x+40u+12A<380A≤47.5B, the entire physical lower bound is
```
W ≥ sB [chosen tested score] −1072B +1.5.
```
The 8h/R deduction actually covers 32·3h/(R (w/B)) since w>12B. The old p-gap gives λ<(R−1)/3+7/s+8d/(sB)<(R−1)/3+1. Thus R4,s≥429 closes all prices, and R≥10,s≥67 with 2s+3R>1072 closes all prices. The full exact score can additionally certify individual price intervals where this coarse scalar bound is conservative.

Exact finite complement: R4 with actual s≤428, and R=10,16,…,3316 with s≤max(65,floor((1072−3R)/2)). For R≥3322, every s≤65 is already analytical (the literal w=4sB short-s bridge), and s≥67 through R4822 follows immediately here. Larger R are all-s analytical. Odd physical s make 65/67 the exact join.

## 5. Disjoint coverage seams

| Actual congruent aspect | Actual odd \(s\) | Certificate |
|---|---|---|
| \(R=4\) | \(s\le428\) | finite below |
| \(R=4\) | \(s\ge429\) | weighted-quarter transfer, \(W\ge(5s/2-1072)B+1.5>0\) |
| \(10\le R\le3316\) | \(s\le\max(65,\lfloor(1072-3R)/2\rfloor)\) | finite below: exact score plus disjoint literal price intervals |
| \(10\le R\le3316\) | all remaining \(s\) | weighted-quarter transfer and \(2s+3R>1072\) |
| \(3322\le R<4822\) | \(s\le65\) | analytical short-s (moderate/heavy seam \(w=4sB\)) |
| \(3322\le R<4822\) | \(s\ge67\) | weighted-quarter transfer |
| \(R\ge4822\) | all \(s\) | all-price analytical large aspect (seam \(w=8sB\)) |

No uncovered residue class of aspect or width lies between 3316/3322, 65/67, or 4816/4822. Within the finite domain the true cut \(d\ge1\) is exactly \((R-1)s\ge27\).

## 6. Exact finite complement

For each row \((R,s)\), write \(T=2j\), \(0\le j\le4d-1\). At \(s\ge67,R\ge10\), each rational ideal interval has its complete set of actual score-head lines. Substituting the physical \(\lambda=(w_0+8Aj)/(sB)\), intersect the exact integer interval with every affine closed half-line where the head score is at most \(1072B\) in physical units. Their union is what the ideal transfer does **not** already certify strictly. All interval endpoints and divisions here use signed exact BigInt; excluded prices are analytically transferred only, not counted as original endpoint tests. All prices are sent to direct checking for \(R=4\) or \(s\le65\).

The genuine reduced price at each of the three source phase groups uses all 24 original starts, each with pure B, actual first wind and actual first fine-block change, with actual B fillers. Fix fine \(t'\) and cut the coarse progression at all original-residual wraps, or for wide \(s\) cut each stride-three progression at every actual coarse/fine boundary and first-wind seam \(t'=s-3\). On each resulting strip the pure B and first/late wind prices are two groups with common slopes: \(+sB,-w\) for the coarse strips, and \(+3B,-Rw\) for stride three, where the first alternative belongs to the increasing group only in the latter. At an initial point each group intercept is the minimum of physical affine prices in \(a\); discard only coordinatewise dominated slopes/intercepts. One exact integer crossing gives both the weighted sums and actual phase maxima. The odd-count representative multiplicities are 2/3/3 and maximum phase indices 1/4/7. Compare with independent Dijkstra on original \(\langle8A,8B,8u,a,b\rangle\), not with another copy of the phase computation.

The finite wrapper bounds every candidate integer below \(2^{53}\) (worst row candidate cap 8,938,225,912,574,284); strip sums are exact since the chosen reduced price never exceeds \(AB\) via the actual zero start and the lengths are at most \(\max(R,\lceil s/3\rceil)\). Here \(R\le3316,A<216,000,s<540\), so each strip sum is below \(1.24\cdot10^{15}\); accumulation uses guarded small chunks and BigInt. Exact rational ideal line comparisons fit integer precision on this finite scope, and the integer price-half-line computation is independently BigInt.

For fixed \((R,s)\), every actual menu source has index independent of \(T\) and a nonnegative slope; hence every reduced phase head, original \(F\), and original genus \(g\) is nondecreasing in \(T\). **Wilf itself is not monotone.** An interval \([T_l,T_u]\) therefore certifies all its prices only when the exact cross margin \(4(F(T_l)+1)-5g(T_u)>0\); otherwise bisect, rejecting an uncertified singleton. At \((R,s)=(334,67)\), original Wilf falls from 2,134,715,692 to 2,111,787,327 when \(T=108\) becomes 110, despite both \(F\) and \(g\) increasing. The proof retains that real foil.

### Exact ledger and independent original controls

| R values (step 6) | physical rows | direct prices | transferred prices | intervals | evals | smallest cross-end lower bound |
|---|---:|---:|---:|---:|---:|---:|
| 4–4 | 52 | 11024 | 0 | 238 | 476 | 6863 |
| 10–34 | 313 | 10425 | 530263 | 338 | 670 | 8452 |
| 40–64 | 287 | 23457 | 1082007 | 311 | 617 | 4725 |
| 70–154 | 691 | 149825 | 4383359 | 1023 | 2045 | 3006 |
| 160–304 | 589 | 525336 | 3696720 | 1929 | 3858 | 12653 |
| 310–604 | 413 | 2062512 | 6896 | 4225 | 8450 | 1209 |
| 610–904 | 413 | 3436888 | 0 | 4513 | 9026 | 2482 |
| 910–1204 | 412 | 4778512 | 0 | 4682 | 9364 | 10008 |
| 1210–1504 | 413 | 6165888 | 0 | 4864 | 9728 | 2664627 |
| 1510–1804 | 412 | 7494512 | 0 | 4933 | 9866 | 4177646 |
| 1810–2104 | 413 | 8894888 | 0 | 5031 | 10062 | 5704568 |
| 2110–2404 | 412 | 10210512 | 0 | 5078 | 10156 | 7456546 |
| 2410–2704 | 413 | 11623888 | 0 | 5171 | 10342 | 9432540 |
| 2710–3004 | 412 | 12926512 | 0 | 5229 | 10458 | 1135358 |
| 3010–3316 | 429 | 14918072 | 0 | 5492 | 10984 | 3332826 |

The 6,074 rows contain **92,931,496** actual parameter prices: **83,232,251** via **53,057** direct covering intervals and **106,102** distinct cached row-endpoint evaluations; the other **9,699,245** have an exact half-line model transfer. No negative or zero cross-margin interval was accepted; the smallest accepted cross margin is 1,209 at \((R,s,T_l,T_u)=(382,3,376,750)\). In addition to the successful full finite run, the independent original Dijkstra matched all 15 batch-minimum cross margins and 17 other explicit phase/price controls, including the stride switch and literal short/large-s joins. No expected output in the JS is used to establish a bound; it checks deterministic coverage from the exact replay.

## 7. Standalone offline replay

The only files needed are this theorem, `negative-remainder-three-master.js`, and `SHA256SUMS`. The runner uses original integer prices and exact signed rational/BigInt comparisons. It has no external modules, network, or precomputed lookup input. Run:

```sh
sha256sum -c SHA256SUMS
node negative-remainder-three-master.js --quick
node negative-remainder-three-master.js --full
```

The full run regenerates the exact ideal ledger (804 aspects, 650,032 rational intervals, 23,611,252 local pieces, 108 independent literal ideal checks) and the disjoint finite price ledger in §6. `--ideal` and `--finite` rerun those complete stages; `--batch=N` reruns one of the 15 finite batches, zero-indexed. `--controls` reruns five growing winding cases and six complete small Apéry graphs, two actual admissibility failures, 15 exact analytical seam checks, eight physical transfer cases, 17 finite/stride comparisons and all 15 independent batch-minimum cross margins. The controls include w=sB, the short analytic switch w=4sB, the high-aspect switch w=8sB, and the genuine nonmonotone-W case. The finite replay computes the batch counters rather than using them as inputs.
