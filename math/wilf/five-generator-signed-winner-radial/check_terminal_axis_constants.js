
const ck=(v,s)=>{if(!v)throw Error(s);};
function g(a,b){if(a<0n)a=-a;while(b){[a,b]=[b,a%b];}return a;}
function q(a,b=1n){if(b<0n){a=-a;b=-b;}const z=g(a,b);return [a/z,b/z];}
const add=(a,b)=>q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),pow=(a,j)=>q(a[0]**BigInt(j),a[1]**BigInt(j));
const gt=(a,b)=>a[0]*b[1]>b[0]*a[1],le=(a,b)=>!gt(a,b),maximum=(a,b)=>gt(a,b)?a:b,minimum=(a,b)=>le(a,b)?a:b,one=q(1n);
function C(n,k){if(n<k)return 0n;let r=1n;for(let j=1n;j<=k;j++)r=r*(n-j+1n)/j;return r;}
const M=q(262n), s=q(3n,2n),alpha=q(207n,500n),th=q(343n,264n);
const cut=65n,H0=q(cut),U=add(one,div(add(s,div(q(15n,4n),M)),alpha)),U3=sub(U,one);
const N=div(pow(sub(mul(q(63n,200n),H0),U3),3),mul(q(6n),pow(div(U3,q(3n)),3)));
ck(gt(N,q(1n,4n))&&gt(mul(q(37n,100n),H0),one),"actual shell disjoint-dominance domain");
const geometric=mul(mul(mul(th,q(4n)),sub(one,div(q(1n,4n),N))),div(
 mul(sub(q(17n,200n),div(q(12n,5n),mul(M,H0))),pow(sub(q(63n,200n),div(U3,H0)),3)),
 pow(add(one,div(U,H0)),4)));
ck(gt(geometric,div(s,M)),"high-H/A transverse shell contradicts negative tau");

function max(a,b){return gt(a,b)?a:b;}
function min(a,b){return gt(a,b)?b:a;}
let peak=q(0n),worst=null,pairs=0;
const t=q(91939n,1000000n);
for(let r=2n;r<cut;r++){
 const cover=div(pow(q(r+4n),4),mul(q(24n),th));const cb=cover[0]/cover[1],wc=C(r+4n,4n),bin=cb<wc?cb:wc;
 const hmin=1n+(2n*r+4n)/5n;
 ck(gt(q(2n,5n),div(mul(s,q(r+1n)),M)),"paid head allocation's monotone denominator");
 const den=sub(q(2n,5n),div(q(3n),mul(q(r),M)));
 const rr=sub(mul(t,q(r+4n)),q(6n));
 const patterns=[];
 for(let h=hmin;h<=r;h++){
  let a=h*(r-h+1n);
  for(let L=3n;L<h;L++){const p=(C(L,3n)-1n)*(h-L);if(p>a)a=p;}
  const top=[0n];
  for(let b=1n;b<=r;b++)top.push(top.at(-1)+(b<=h?(h-b+1n)*C(b+1n,2n):0n));
  patterns.push({a,top});
 }
 for(let b=0n;b<=r;b++){
  let core=null;
  for(const {a,top} of patterns){const L=a>top[Number(b)]?a:top[Number(b)];if(core===null||L<core)core=L;}
  const tauR=max(rr,min(q(1n,10n),q(core,bin)));
  ck(gt(tauR,q(0n)),"positive rank charge");
  const bound=add(div(mul(q(b>0n?b-1n:0n),s),den),div(s,tauR));
  ck(gt(M,bound),"low-H/A exact rank/terminal-axis paid transport");pairs++;
  if(gt(bound,peak))peak=bound,worst={r:Number(r),b:Number(b)};
 }
}
const k=sub(div(s,t),one);
const hh=add(div(s,t),mul(k,add(mul(add(one,div(s,alpha)),M),div(q(15n,4n),alpha))));
ck(gt(q(18706n),add(sub(hh,one),q(1n,5n))),"linear conductor with m>=5");
const fixed=(z,k)=>Number(z[0]*10n**BigInt(k)/z[1])/10**k;
console.log(JSON.stringify({U:fixed(U,9),N:fixed(N,9),shellTauA:fixed(geometric,12),worstSmallA:fixed(peak,9),pairs,worst,conductorOverM:fixed(add(sub(hh,one),q(1n,5n)),9)}));
