# Appendix: a linear generator-span criterion for Wilf's conjecture

**Theorem.** Let a numerical semigroup $S$ have multiplicity $m$, embedding dimension $e=d+1$, conductor $c$, and nonmultiplicity generators $a_1,\ldots,a_d$. Let $D$ be its canonical Apéry section formed by minimum weight and an additive lexicographic tie rule. Put
$$
 \mu=\mathbb E_D|X|,\quad Q=c/m,\quad
 B=\max\!\left(1,\frac{\max_i a_i-\min_i a_i}{m}\right).
$$
If
$$
 \mu\ge10^8,\qquad Q\ge3000B\mu^{3/2},\qquad e\ge8B\mu^{3/2},
 \tag{1}
$$
then $en\ge c$, where $n=|S\cap[0,c)|$.

The clipping at $B=1$ includes every span up to $m$, even a formally zero span. The hypotheses require $d\ge2$, so a generator list consisting of zero or one nonmultiplicity generator never needs a span convention here. The normalized span above $m$ may be arbitrarily large, with the linear penalty in (1). The theorem imposes no relation $e>Q/400$ and no narrower-core or exceptional-label hypothesis. It does not assert that an arbitrary counterexample must satisfy (1).

Write $w(x)=\sum_i a_ix_i$, $H=c+m-1$, and $W=en-c$. The proof supposes $W<0$. All probabilities not otherwise indicated are uniform on the actual canonical section.

## 1. Rescaled genuine rank and deletion estimates

Use the integer rounding identity and rank heat bath from [the baseline proof](ORDINARY_WIDTH_SPARSE_CORE.md). Use the reindexed literal-deletion law and covariance identities from [the one-width argument](ONE_WIDTH_COVARIANCE.md). The changes for a wider span are the nonterminal-child charge, the covariance error, and the decomposition of rounding jumps. Write $t_x=\lfloor(H-w(x))/m\rfloor$, $f_x=(H-w(x))/m-t_x$, and $\Psi=\mathbb E_D[t_X\sum_{i:X+e_i\notin D}(1+X_i)]$. Let $s=\sqrt\mu,\ \theta=\mu/e\le.125/(B s),\ P=\Psi/\mu,\ G=\min_i a_i/m,\ L=\lfloor G\rfloor,\ K=\max_D|X|$. Uniform residue fractions and true endpoint counting give $\Psi<\mu,\ \beta=\Pr(t_X>0)<2.001\theta$, and $G>Q(1-1/e)/\mu-B$ since $\mathbb E[w(X)]/m>(1-1/e)Q$. Hence $G\ge.999Q/\mu,\ L\ge.998Q/\mu,\ K\le1.002\mu,\ e/d\le1.0000001$. True i-fibre reflection gives $\mathbb E X_i\le1.003\theta$.

Center on the entire generator mean $A/m=\alpha$; write $\delta_i=a_i/m-\alpha,\ \sigma^2=d^{-1}\sum\delta_i^2,\ Z(x)=\sum_i\delta_i x_i$. The graph Lipschitz seminorm of $Z$ or $|Z|$ is at most $B$. By the true heat bath separately at each rank, with disjoint integer parent marks,
$$
 {\cal A}=\mathbb E|Z(X)|\le1.01(s\sigma+B\Psi/L)\le.51Bs,\qquad
 |\mathbb E Z(X)|\le(1+K/d)B\Psi/L .
$$
The final absolute estimate uses $\sigma\le B/2$ and $B\Psi/L\le s/2994$. A true literal word with $|Z|\le2{\cal A}$ exists and defines $R$. It gives $|Q-\alpha R|\le 1+2{\cal A}$; comparison with an arbitrary true word's literal lift minus its integer coheight gives
$$
 \Pr(|X|\ne R)\le\mathbb E\bigl||X|-R\bigr|
 \le(2+3.03(s\sigma+B\Psi/L))/\alpha+1.002\theta<.000524 .
$$
The last margin uses $(2/s+1.53B)/(2997 B)+1.002(.125/(B s))<.000524$, at $s\ge10^4,B\ge1$. Thus $R\ge.999\mu,\ R/d\le1.003\theta$, and the true literal rank-$R$ slice mass is $p=\Pr(|X|=R,t_X=0)>.99945$.

In a real delete-one/reinsert step from the literal rank-R slice, any actual nonliteral child has weight at least $c-Bm$, hence integer coheight $1\le t\le\lceil B\rceil$. Its height need not be one, but $L>\lceil B\rceil$ ensures that **all** $d$ births are above $H$. Its original mark costs at least d. Thus the same actual incoming normalization proves that the average rejected probability of the full Pólya birth is
$$
 \epsilon\le\frac{\Psi}{p}\left(\frac1{RL}+\frac1d\right)<.126 P/(Bs).
$$
The true conditioned covariance of the deleted label with final literal position is exactly $\operatorname{Var}(U)/R\le1/(4R)$. The unrestricted parent covariance is still $\operatorname{Var}(v)/(d+R-1)\ge0$, since the conditional mean centered generator is the centered parent weight divided by $d+R-1$. TV changes the variance of the label by at most $B^2\epsilon$ and the covariance with parent position, of span $\le B+1$, by at most $B(B+1)\epsilon$. The true uniform-prior mixture variance therefore gives
$$
 \sigma^2\le .252/s^2+.127(2B+1)P/s . \tag{2}
$$

## 2. Integer and fractional rounding jumps

For negative $\delta_i$, write $-\delta_i=q_i+r_i$, $q_i\in\mathbb Z_{\ge0},\ 0\le r_i<1$. The endpoint rounding jump relative to $\alpha$ is $q_i+1_{\{f+\alpha\}<r_i}$. The integer part costs at most $\sum_i(-\delta_i)_+\mathbb E X_i\le .502\mu\sigma$, by the actual fibre bound and centered list. The fractional part occurs exactly when the genuine deleted-parent fraction lies in $[1-r_i,1)$. Its average test interval length over uniform labels is $\le\sigma/2$. The same true parent interval bound, using a $2\sigma$ enlargement and actual rejection error, gives the **literal R** fractional cost at most
$$
 6R\sigma+8R/(3m)+(7/3)pR\epsilon+pR^2/d .
$$
This estimate remains valid when the enlarged interval exceeds the circle and its stated upper is merely loose. The remaining fractional cost is at most $K(\beta+\Pr(|X|\ne R))$. The common rounding base costs $K/m+\mathbb E\bigl||X|-R\bigr|$, and the signed part costs at most the displayed $|\mathbb E Z(X)|$.

The $\sigma$ terms now have coefficient at most $6.012+.502+3.041/(3000B)<6.516$ times $\mu\sigma$. The $\Psi$ terms have coefficient at most
$$
 [(1+K/d)B+7/3]/L+7R/(3d)+3.03KB/(\alpha L)<.00003
$$
using $s\ge10^4,\ L\ge2994 Bs,\ R/d\le1.003\theta,\ \alpha\ge2997 Bs$. Remaining $s$-scale contributions are below $.504s$: combined beta, $Q/e$ and padding cost $4.016\mu\theta\le.502s/B$; the constant in the off-rank bound costs at most $2K/\alpha<.000669s/B$; and direct $K/m+8R/(3m)+\mathbb E\bigl||X|-R\bigr||$ sum to $<.000571$ in absolute units. Dropping the negative $W/m-(m-1)/(2m)$ in the true integer identity gives
$$
 P<6.53\sigma+.51/s .
$$
Combine (2) to get $x=s\sigma$ satisfying $x^2\le.252+.127(2B+1)(6.53x+.51)$. At $x=3B$ the right divided by $B^2$ is at most $.252+.127\cdot3(19.59+.51)=7.9101<9$. The derivative of left minus right is positive past $3B$, so $x<3B$ and $\Psi<20.1 Bs$.

## 3. Finite contradiction

The actual rank-R heat-bath bound $(1+(R-1)/d)\Psi/(p_RL)$, plus outside-rank probability, where $p_R=\Pr(|X|=R)$, gives full actual-to-composition TV $<.0073$; the displayed numeric bound is .00724104. For the Dirichlet vs iid comparison at cutoff $R(1-|\bar z|)=20$, the small case is $20R/(d+1)\le.00025075$, and the large case is $<e^{-10}+e^{-20}+(8/20)R/(d+1)<.000051$. Thus iid has $|\phi(2\pi)|<.0149$ and $|\phi(\pi)|>.6217$, using exact literal phase lower $2/\pi-2\beta$ and $\beta\le.0000250125$. The iid half/full inequality gives modulus at half $<(1+\sqrt{.0149})/2<.562$, a contradiction.


## A broad-span control

At $m=43$ the nonmultiplicity list
$$
 580,652,504,582,472,460,466,612,434,640
$$
has $H=1666$ and $c=1624$. The true literal word $582+472+612$ deletes 612 to the true parent 1054. Inserting 466 gives the genuine nonterminal child 1520, with integer coheight 3. Deleting 472 instead gives parent 1194 and fractional coheight $42/43$. The centered size of the removed generator is $-\delta_i=341/215=1+126/215$, so its rounding jump is exactly two, with one integer and one fractional part.

## Reproducible exact checks

Save the following as `verify_linear_span.js` and run `node verify_linear_span.js`. It verifies the rational numerical margins and replays the literal covariance and split-jump identities on genuine Apéry sections. The controls include widths greater than $m$, actual accepted children of height three, and rounding jumps with both parts nonzero. The five finite semigroups are bookkeeping controls, not instances of the large-scale hypotheses.

```js
// Save as verify_linear_span.js; run with Node.js.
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
  let totalMark = 0n, tests = 0, jumpCount = 0, deepest = 0, mixed = 0;
  const ceilSpan = Math.ceil((Math.max(...a) - Math.min(...a)) / m);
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
      if (delta[i] < 0n) {
        const integer = (-delta[i]) / (d * M), remainder = (-delta[i]) % (d * M);
        const fractional = d * BigInt(fy) >= d * M - remainder ? 1n : 0n;
        exact(jump === integer + fractional, "integer/fractional parent jump");
        if (integer && fractional) ++mixed;
      } else {
        exact(jump <= 0n, "nonpositive jump");
      }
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
          const t = marked(x);
          exact(t >= 1 && t <= ceilSpan && x.w + Math.min(...a) > H,
                "actual paid nonterminal child");
          deepest = Math.max(deepest, t);
          shallow += weight;
        }
      }
    }
    exact(N * fullDV - fullD * Sv === N * Svv - Sv * Sv, "full covariance");
    exact(missing * BigInt(L) <= den * totalMark, "missing-edge numerator");
    exact(shallow * d <= R * den * totalMark, "shallow-child numerator");
  }
  return { m, testedLiteralRankSlices: tests, testedJumps: jumpCount, deepest, mixed };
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
  const n=num, o=n("1"), s=n("10000"), theta=div(n(".125"),s),
        rho=mul(n("1.003"),theta), alpha=n("2997"), L=mul(n("2994"),s);
  const beta=mul(n("2.001"),theta);
  const rank=add(div(add(div(n("2"),s),n("1.53")),alpha),mul(n("1.002"),theta));
  exact(lt(rank,n(".000524")), "rank exception");
  exact(lt(add(rank,beta),n(".00055")), "literal rank mass");
  const eps=div(add(div(o,mul(n(".999"),n("2994"))),
                    mul(n(".125"),n("1.0000001"))),n(".99945"));
  exact(lt(eps,n(".126")), "conditional rejection coefficient");
  exact(lt(mul(add(o,rho),n(".126")),n(".127")), "covariance coefficient");
  exact(lt(div(add(o,rho),mul(n("4"),n(".999"))),n(".252")), "covariance intercept");
  const markCoeff=add(add(div(add(add(o,rho),div(n("7"),n("3"))),L),
                         mul(div(n("7"),n("3")),rho)),
                      div(mul(n("3.03"),n("1.002")),mul(n("2997"),n("2994"))));
  exact(lt(markCoeff,n(".00003")), "mark absorption");
  const sigCoeff=add(n("6.514"),div(n("3.041"),n("3000")));
  exact(lt(sigCoeff,n("6.516")), "rounding sigma coefficient");
  exact(lt(div(sigCoeff,sub(o,n(".00003"))),n("6.53")), "absorbed sigma coefficient");
  exact(lt(add(add(n(".502"),n(".000669")),div(n(".000571"),s)),n(".504")),
        "rounding constant");
  exact(lt(div(n(".504"),sub(o,n(".00003"))),n(".51")), "absorbed constant");
  const rhs=add(n(".252"),mul(mul(n(".127"),n("3")),add(n("19.59"),n(".51"))));
  exact(lt(rhs,n("9")), "variance fixed point at 3B");
  exact(lt(mul(mul(n(".127"),n("3")),n("6.53")),n("6")), "fixed point monotonicity");
  const tv=add(div(mul(add(o,rho),n("20.1")),mul(n(".999476"),n("2994"))),n(".000524"));
  exact(lt(tv,n(".0073")), "full TV");
  let exp10=o, power=o;
  for(let j=1;j<=40;++j){power=div(mul(power,n("10")),n(j)); exp10=add(exp10,power);}
  const inv=div(o,exp10), mix=n(".000251");
  exact(lt(mul(n("20"),rho),mix), "small simplex/iid case");
  exact(lt(add(add(inv,mul(inv,inv)),mul(n(".4"),rho)),mix), "large simplex/iid case");
  // Machin's formula and alternating series give pi < 3.1416.
  function atan(z,N){let v=n("0"),w=z;for(let i=0;i<N;++i){const a=div(w,n(2*i+1));v=i%2?sub(v,a):add(v,a);w=mul(w,mul(z,z));}return v;}
  const pi=sub(mul(n("16"),atan(div(o,n("5")),7)),mul(n("4"),atan(div(o,n("239")),2)));
  exact(lt(pi,n("3.1416")), "pi upper");
  const full=add(mul(n("2"),n(".0073")),mix);
  const half=sub(sub(div(n("2"),pi),full),mul(n("2"),beta));
  exact(lt(full,n(".0149")), "full harmonic upper");
  exact(lt(n(".6217"),half), "half harmonic lower");
  exact(lt(n(".0149"),mul(n(".124"),n(".124"))), "half harmonic contradiction");
}
checkConstants();
const cases=[
 [43,[580,652,504,582,472,460,466,612,434,640]],
 [37,[540,538,580,508,378,372,472,552,512,568]],
 [43,[506,492,652,494,490,598,682,562,628]],
 [108,[1643,1644,1645,1651,1634,1636,1663,1683]],
 [3844,[63363,63487,63365,63489,62868,63364,63612,63860]]
];
let seenHeight=false, seenMixed=false;
for(const [m,a] of cases) {
  const result=checkCovariance(m,a);
  console.log(result);
  seenHeight ||= result.deepest>=3;
  seenMixed ||= result.mixed>0;
}
exact(seenHeight && seenMixed, "broad-span control coverage");

```
