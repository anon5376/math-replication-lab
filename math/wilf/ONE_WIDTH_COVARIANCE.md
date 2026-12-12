# Appendix: one-width generators without a narrow core

**Theorem.** Let $S$ be a numerical semigroup of multiplicity $m$, conductor $c$, and embedding dimension $e=d+1$. Let $D$ be its true canonical Apéry section obtained by minimum weight and an additive lexicographic tie rule. Write $\mu=\mathbb E_D|X|$, $Q=c/m$, and $W=en-c$, where $n=|S\cap[0,c)|$. Suppose
$$
 \mu\ge10^8,\qquad Q\ge10^8\mu^{3/2},\qquad e>Q/400,\qquad
 \max_i a_i-\min_i a_i\le m ,
$$
where the $a_i$ are the nonmultiplicity generators. Then $W\ge0$. There is no restriction on how the generators are distributed within that width, and no assumption about the existence of a narrower core. The theorem does not show that arbitrary potential counterexamples have this weight span.

## 1. Mark and rank prerequisites without any core

Use the exact integer rounding identity in §1.1 and the reversible heat-bath argument in §2.1 of [the baseline proof](ORDINARY_WIDTH_SPARSE_CORE.md). Neither input uses the baseline’s narrow-core condition; the heat-bath comparison applies separately at each true rank. Here all $d=e-1$ nonmultiplicity labels are used. Assume $W<0$, set $s=\sqrt\mu,\ \theta=\mu/e<4\cdot10^{-6}/s,\ H=c+m-1$, and write $w(x)=\sum_i a_i x_i$, $t_x=\lfloor(H-w(x))/m\rfloor$, $f_x=(H-w(x))/m-t_x$, $K=\max_{x\in D}|x|$, $G=\min_i a_i/m$, $L=\lfloor G\rfloor$, and $\Psi=\mathbb E_D[t_X\sum_{i:X+e_i\notin D}(1+X_i)]$. For clarity, $n/m=\mathbb E t_X<Q/e$ and the uniform exact f-grid give $\mathbb E w/m>Q(1-1/e)$. Its upper bound $(G+1)\mu$ gives $G\ge.999Q/\mu$, $L\ge.998Q/\mu$, and $K\le(Q+1)/G\le1.002\mu$. The integer identity gives $\Psi<\mu$; accepted out-degrees sum to the support counts, hence $d\beta\le\Psi+\mu$. In summary
$$
 G\ge.999 Q/\mu,\ L\ge.998Q/\mu,\ K\le1.002\mu,\ \Psi<\mu,\ 
 \beta=\Pr_D(t_X>0)<2.001\theta .
$$
Let $A$ be the arithmetic mean of the entire generator list, $\alpha=A/m$, $\delta_i=a_i/m-\alpha$, $\sigma^2=d^{-1}\sum\delta_i^2$, and $Z(x)=\sum_i\delta_i x_i$. The centered labels have span at most 1, and uniform $\sigma\le.5$ by comparing with the interval midpoint.

Use the actual rejected heat bath at every true rank r with a 1-Lipschitz test $h(x)=|Z(x)|$ in the graph of one-occurrence replacements. The established proof gives, after multiplication by true rank mass $p_r$,
$$
 p_r\big|\mathbb E_{\nu_r}h-\mathbb E_{\pi_r}h\big|
 \le (1+(r-1)/d)\Psi_{r-1}/L,
$$
where $\Psi_{r-1}$ is only the true mark at parent degree $r-1$; these budgets are disjoint. The pure rank-r uniform composition residual has mean zero and variance $r(1+(r-1)/(d+1))\sigma^2$ by the simplex mixture. Summing the paid bounds yields
$$
 {\cal A}:=\mathbb E|Z(X)|\le1.01(s\sigma+\Psi/L)\le.51s,\qquad
 |\mathbb E Z(X)|\le(1+K/d)\Psi/L . \tag{1}
$$
The signed bound uses the same rank transport with h replaced by Z, whose comparison mean is zero.

Choose a genuine literal terminal word $x_0$ with $|Z(x_0)|\le2{\cal A}$; Markov and $\beta<.001$ ensure existence (if ${\cal A}=0$, choose any literal word). Let $R=|x_0|$. Its weight identity gives $|Q-\alpha R|\le 1+2{\cal A}$. Every actual weight is its exact literal lift $Q+u_x$, $0\le u_x<1$, minus $t_x$ in units m; therefore
$$
 \Pr(|X|\ne R)\le \mathbb E\bigl||X|-R\bigr|
 \le\frac{2+3.03(s\sigma+\Psi/L)}{\alpha}+1.002\theta<1.6\cdot10^{-8}. \tag{2}
$$
For the last margin, first use ${\cal A}\le.51s$ in the numerator (before using its finer bound), $s\ge10^4$, $\alpha\ge.999\cdot10^8s$, and $Q/(e\alpha)\le1.002\theta$. In particular $R\ge.999\mu,\ R/d\le1.003\theta$, and the **actual literal rank-R** slice has mass $p=\Pr(t_X=0, |X|=R)>.99999998$.

## 2. Exact literal-deletion covariance

Draw X uniformly on this true literal rank-R slice, delete one occurrence I with probability $X_i/R$, and let Y be its true predecessor. Put $U=w(X)/m-Q\in[0,1)$ and $v=w(Y)/m+\alpha-Q$; then $U=v+\delta_I$, and the actual parent v has range length at most 2. Conditional on Y, the law of I is precisely $(1+Y_i)/(d+R-1)$ conditioned on the candidate actually belonging to the literal rank-R slice (reindex the true deletion incidences). Let $\epsilon$ be the TV between this joint law of $(Y,I)$ and the law with the same Y and **unrestricted** Pólya birth. It is the mean total conditional rejected probability.

Missing canonical children cost at most $\Psi/(pRL)$ as in the paid heat bath. A genuine but nonliteral child has weight in $[c-m,c)$, since the source was literal and all physical weights span at most m. It has exact $t=1$ and **all d births missing**, since $L\ge2$. Its own original mark is at least d. Counting incoming candidate weights to those actual children gives a rejection probability at most $\Psi/(pd)$: at each Y the incoming literal-parent factor is at most $d+R-1$, while summing the potential birth weights for a fixed actual nonliteral child contributes at most its degree R. Consequently, with $P=\Psi/\mu$,
$$
 \epsilon\le\frac{\Psi}{p}\left(\frac1{RL}+\frac1d\right)
 <4.03\cdot10^{-6}P/s . \tag{3}
$$

The true occurrence average gives $\operatorname{Cov}_{\mathrm{true}}(\delta_I,U)=\operatorname{Var}(U)/R\le1/(4R)$, because $\mathbb E(\delta_I\mid X)=(U+Q-\alpha R)/R$. Under unrestricted birth, $\mathbb E(\delta_I\mid Y)=Z(Y)/(d+R-1)$, with $Z(Y)-v$ constant. Hence its covariance with v is $\operatorname{Var}(v)/(d+R-1)\ge0$. The true covariance is at least $-2\epsilon$: both laws have the same parent, conditional expectation changes by at most the rejected probability times the label span 1, and $|v-\mathbb E v|\le2$. Unrestricted marginal label variance is at least $d\sigma^2/(d+R-1)$, from the uniform-prior mixture component. The true variance is no smaller than this minus $\epsilon$, by evaluating the bounded squared deviation from its own true mean under both laws, and minimizing under the unrestricted law. Thus
$$
 \frac d{d+R-1}\sigma^2\le\frac1{4R}+3\epsilon,\qquad
 \sigma^2\le .252/s^2+1.22\cdot10^{-5}P/s . \tag{4}
$$

## 3. Price the rounding jumps at genuine deleted parents

In the exact mark identity, subtract the common baseline $b(f)=\alpha-\lfloor f+\alpha\rfloor$. Its uniform exact-grid mean is in $[0,1/m)$, absolute value at most one, so its weighted contribution is at most $K/m+\mathbb E\bigl||X|-R\bigr|$. The signed offset contribution is $\mathbb E Z(X)$ from (1). Remains the jump
$$
 \sum_i X_i\big[\lfloor f_X+\alpha\rfloor-\lfloor f_X+\alpha+\delta_i\rfloor\big].
$$
For $\delta_i\ge0$ it is nonpositive. For $\delta_i<0$ the positive jump is exactly the test $f_{X-e_i}\in[1+\delta_i,1)$: if the fractional part of $f_X+\alpha$ is $v'$, the jump equals one iff $0\le v'<-\delta_i$, and then the true deleted parent's fraction is $1+v'+\delta_i$. Here the physical span guarantees $|\delta_i|\le1$. On the complement of the literal rank-R slice this costs at most $K(\beta+\Pr(|X|\ne R))$.

For any true parent-fraction circular interval B of length $\ell$, put $b=2\sigma$. At least 3/4 of uniform labels have $|\delta_i|\le b$. Under the unrestricted birth, at least $.75\lambda\,\Pr(f_Y\in B)$ has both parent in B and such a label, where $\lambda=d/(d+R-1)$ is the exact uniform-prior mass. Passing to the actual joint law loses at most $\epsilon$. For the actual births counted, $f_X$ is in the circular enlargement $B-\alpha+[-b,b]$; a true literal rank-R grid subset of mass p puts probability at most $(\ell+2b+2/m)/p$ there. Thus
$$
 \Pr(f_Y\in B)\le \frac{(\ell+4\sigma+2/m)/p+\epsilon}{.75\lambda}. \tag{5}
$$
When $\sigma=0$ there are no positive jumps and this inequality need not be used.

Apply (5) to the actual jump test intervals $[1+\delta_i,1)$ for negative labels, and average uniformly over i. Their average length is $\mathbb E_i(-\delta_i)_+\le\sigma/2$ by zero mean. In the unrestricted birth, multiply the uniform average by $\lambda$ and pay the empirical padding component with its total mass $(R-1)/(d+R-1)$; returning to the actual law costs another $\epsilon$. Multiplying by pR to express degree-weighted mass over full D, the jump cost on the true literal rank-R slice is at most
$$
 6R\sigma+8R/(3m)+(7/3)pR\epsilon+pR^2/d . \tag{6}
$$
No uniform distribution of actual parents or same-rank letters was assumed; the partial parent interval bound is a consequence of the actual full grid and the true conditional deletion.

Insert (1)–(3) and (6) into the exact mark identity, dropping its negative $W/m-(m-1)/(2m)$. For reproducibility, the two off-slice bounds are
$$
 K\beta\le2.006\mu\theta,\quad
 K\Pr(|X|\ne R)\le1.005\mu\theta+2.01\cdot10^{-8}s
  +3.04\cdot10^{-8}\mu\sigma+3.06\cdot10^{-16}\Psi .
$$
Also $pR^2/d\le1.005\mu\theta$, $K/m+8R/(3m)+\mathbb E\bigl||X|-R\bigr||<3\cdot10^{-12}s$, and $(7/3)pR\epsilon\le (7/3)(1/L+R/d)\Psi$. The total coefficient of $\Psi$ on the right is $<10^{-9}$ (including $\mathbb E D$), and the other terms give
$$
 \Psi<6.02\mu\sigma+2\cdot10^{-5}s+10^{-9}\Psi,\qquad
 P<6.03\sigma+4\cdot10^{-5}/s. \tag{7}
$$
Combining with (4), $x=s\sigma$ satisfies $x^2\le .252+1.22\cdot10^{-5}(6.03x+4\cdot10^{-5})$, so $x<.503$ and $\Psi<3.04s$.

## 4. Contradiction and verification

The paid heat-bath TV on the whole actual rank $R$ is at most $(1+(R-1)/d)\Psi/(p_R L)<3.05\cdot10^{-8}$, where $p_R=\Pr(|X|=R)>1-1.6\cdot10^{-8}$. Thus the complete actual Apéry weight law is within $4.7\cdot10^{-8}$ in TV of the uniform weak-composition weight law. The actual characteristic at $2\pi$ is zero by exact residue coverage. At $\pi$ its modulus is at least $2/\pi-2\beta$: the mean of the consecutive literal terminal phases has modulus $1/[m\sin(\pi/(2m))]$, and replacing each by its actual Apéry weight changes only the mass $\beta$.

For either frequency let $z_i$ be the generator phases and $\bar z=d^{-1}\sum_i z_i$. Under uniform probability-simplex weights $P$, the weak-composition characteristic equals $\mathbb E(\sum_i P_i z_i)^R$; the iid characteristic equals $\bar z^R$. The simplex variance of $\sum P_i z_i$ is $(1-|\bar z|^2)/(d+1)$. Write $D_*=R(1-|\bar z|)$. When $D_*\le20$, centered Taylor gives absolute difference $\le20R/(d+1)$. Otherwise the variance bound gives absolute difference at most $e^{-D_*/2}+e^{-D_*}+8R/[(d+1)D_*]$, by separating $|\sum P_i z_i-\bar z|>(1-|\bar z|)/2$. Both bounds are below $.000046$ at the stated scales.

Thus iid has $|\phi(2\pi)|<.000047$ but $|\phi(\pi)|>.63656$. For one unit phase $B$ at $\pi$, Jensen on its rotated real part gives $|\mathbb E B|^2\le (1+|\mathbb E B^2|)/2$. Raising to $R/2\ge1$ and using convexity gives $|\phi(\pi)|\le(1+\sqrt{|\phi(2\pi)|})/2<.504$, a contradiction.

## Reproducible exact checks

Save the following as `verify_literal_covariance.js` and run `node verify_literal_covariance.js`. It checks rational numerical margins as well as both covariance identities, the two true rejection counts, and the parent-fraction jump identity on actual Apéry sections. The five finite semigroups are bookkeeping controls, not examples to which the large-scale hypotheses apply.

```js
// Save as verify_literal_covariance.js; run with Node.js.
"use strict";
function exact(cond, message) { if (!cond) throw Error(message); }
function apery(m, a) {
  const d = a.length, best = Array(m).fill(null), done = new Uint8Array(m);
  best[0] = { w: 0, x: Array(d).fill(0) };
  function lexLess(x, y) {
    for (let i = 0; i < d; ++i) if (x[i] !== y[i]) return x[i] < y[i];
    return false;
  }
  for (let t = 0; t < m; ++t) {
    let r = -1;
    for (let s = 0; s < m; ++s)
      if (!done[s] && best[s] && (r < 0 || best[s].w < best[r].w)) r = s;
    exact(r >= 0, "unreachable residue");
    done[r] = 1;
    for (let i = 0; i < d; ++i) {
      const w = best[r].w + a[i], s = w % m, x = best[r].x.slice();
      ++x[i];
      if (!best[s] || w < best[s].w || (w === best[s].w && lexLess(x, best[s].x)))
        best[s] = { w, x };
    }
  }
  return best;
}

function checkCovariance(m, a) {
  const D = apery(m, a), d0 = a.length, d = BigInt(d0), M = BigInt(m);
  const A = a.reduce((sum, x) => sum + BigInt(x), 0n);
  const H = Math.max(...D.map(o => o.w)), c = H - m + 1;
  const L = Math.floor(Math.min(...a) / m);
  const words = new Map(D.map(o => [o.x.join(","), o]));
  const delta = a.map(x => d * BigInt(x) - A);
  const marked = x => Math.floor((H - x.w) / m);
  const slices = new Map();
  let totalMark = 0n, tests = 0, jumpCount = 0;
  for (const x of D) {
    for (let i = 0; i < d0; ++i) {
      const z = x.x.slice(); ++z[i];
      if (!words.has(z.join(",")))
        totalMark += BigInt((1 + x.x[i]) * marked(x));
    }
    if (x.w >= c) {
      const R = x.x.reduce((sum, v) => sum + v, 0);
      if (R) {
        if (!slices.has(R)) slices.set(R, []);
        slices.get(R).push(x);
      }
    }
  }
  for (const [r, xs] of slices) {
    ++tests;
    const R = BigInt(r), den = d + R - 1n, N = BigInt(xs.length) * R;
    const parents = new Map();
    let DU = 0n, Sd = 0n, Su = 0n, Suu = 0n;
    for (const x of xs) for (let i = 0; i < d0; ++i) if (x.x[i]) {
      const y0 = x.x.slice(); --y0[i];
      const key = y0.join(","), y = words.get(key), q = BigInt(x.x[i]);
      exact(!!y, "actual hereditary parent");
      if (!parents.has(key)) parents.set(key, { y, q: 0n });
      parents.get(key).q += q;
      const U = d * BigInt(x.w - c);
      DU += q * delta[i] * U; Sd += q * delta[i]; Su += q * U;
      Suu += q * U * U;
      const f = (H - x.w) % m, fy = (H - y.w) % m;
      const jump = (d * BigInt(f) + A) / (d * M)
        - BigInt(Math.floor((f + a[i]) / m));
      exact((jump > 0n) === (delta[i] < 0n && d * BigInt(fy) >= d * M + delta[i]),
        "parent-fraction rounding jump");
      ++jumpCount;
    }
    exact(R * (N * DU - Sd * Su) === N * Suu - Su * Su, "true covariance");
    let Sv = 0n, Svv = 0n, fullD = 0n, fullDV = 0n, missing = 0n, shallow = 0n;
    for (const { y, q } of parents.values()) {
      const V = d * BigInt(y.w - c) + A;
      Sv += q * V; Svv += q * V * V;
      for (let i = 0; i < d0; ++i) {
        const z = y.x.slice(); ++z[i];
        const x = words.get(z.join(",")), weight = q * BigInt(1 + y.x[i]);
        fullD += weight * delta[i]; fullDV += weight * delta[i] * V;
        if (!x) missing += weight;
        else if (x.w < c) {
          exact(marked(x) === 1, "actual shallow child");
          shallow += weight;
        }
      }
    }
    exact(N * fullDV - fullD * Sv === N * Svv - Sv * Sv, "full covariance");
    exact(missing * BigInt(L) <= den * totalMark, "missing-edge numerator");
    exact(shallow * d <= R * den * totalMark, "shallow-child numerator");
  }
  return { m, testedLiteralRankSlices: tests, testedJumps: jumpCount };
}

// Exact nonnegative rational arithmetic for the numerical margins.
const num = t => {
  const [u, v = ""] = String(t).split(".");
  return [BigInt(u + v), 10n ** BigInt(v.length)];
};
const add=(x,y)=>[x[0]*y[1]+y[0]*x[1],x[1]*y[1]];
const sub=(x,y)=>[x[0]*y[1]-y[0]*x[1],x[1]*y[1]];
const mul=(x,y)=>[x[0]*y[0],x[1]*y[1]];
const div=(x,y)=>[x[0]*y[1],x[1]*y[0]];
const lt=(x,y)=>x[0]*y[1]<y[0]*x[1];
function checkConstants() {
  const one=num("1"), s=num("10000"), base=num("100000000");
  const ratio=add(div(add(div(num("2"),s),num("1.53")),mul(num(".999"),base)),
                  div(mul(num("1.002"),num(".000004")),s));
  exact(lt(ratio,num(".000000016")), "rank bad mass");
  const eps=div(add(div(one,mul(mul(num(".999"),num(".998")),base)),
                    mul(num(".000004"),num("1.0000001"))),num(".99999998"));
  exact(lt(eps,num(".00000403")), "literal rejection");
  const x=num(".503"), rhs=add(num(".252"),mul(num(".0000122"),
    add(mul(num("6.03"),x),num(".00004"))));
  exact(lt(rhs,mul(x,x)), "variance fixed point");
  exact(lt(add(mul(num("6.03"),x),num(".00004")),num("3.04")), "mark bound");
  const tv0=div(mul(add(one,num(".000000000402")),num("3.04")),
    mul(mul(num(".999999984"),num(".998")),base));
  exact(lt(tv0,num(".0000000305")), "rank TV");
  const tv=add(tv0,num(".000000016"));
  exact(lt(tv,num(".000000047")), "full TV");
  let exp10=one, power=one;
  for(let j=1;j<=40;++j) { power=div(mul(power,num("10")),num(j)); exp10=add(exp10,power); }
  const inv=div(one,exp10);
  const mix=add(add(inv,mul(inv,inv)),mul(num(".4"),num(".000000000402")));
  exact(lt(mix,num(".000046")), "simplex/iid maximum difference");
  // Machin's formula and alternating bounds give pi < 3.1416.
  function arctan(x,n) { let sum=num("0"),pow=x; for (let k=0;k<n;++k) {
    const term=div(pow,num(2*k+1));
    sum=k%2?sub(sum,term):add(sum,term); pow=mul(pow,mul(x,x));
  } return sum; }
  const piUpper=sub(mul(num("16"),arctan(div(one,num("5")),7)),
                    mul(num("4"),arctan(div(one,num("239")),2)));
  exact(lt(piUpper,num("3.1416")), "pi bound");
  exact(lt(add(mul(num("2"),tv),mix),num(".000047")), "full harmonic bound");
  const lowerPi=sub(sub(div(num("2"),piUpper),mul(num("2"),tv)),
    add(mix,mul(num("2"),num(".0000000008004"))));
  exact(lt(num(".63656"),lowerPi), "half harmonic lower");
  exact(lt(num(".000047"),mul(num(".008"),num(".008"))), "iid contradiction");
}
checkConstants();
for (const [m, a] of [
  [20, [44, 45, 61]],
  [105, [1514, 1518, 1519, 1522, 1473, 1476, 1534, 1548]],
  [108, [1643, 1644, 1645, 1651, 1634, 1636, 1663, 1683]],
  [401, [3200, 3600, 3205]],
  [3844, [63363, 63487, 63365, 63489, 62868, 63364, 63612, 63860]]
]) console.log(checkCovariance(m, a));

```
