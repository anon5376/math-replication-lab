
const ck=(v,s)=>{if(!v)throw Error(s);};
function g(a,b){if(a<0n)a=-a;while(b){[a,b]=[b,a%b];}return a;}
function q(a,b=1n){if(b<0n){a=-a;b=-b;}const z=g(a,b);return [a/z,b/z];}
const add=(a,b)=>q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),pow=(a,j)=>q(a[0]**BigInt(j),a[1]**BigInt(j));
const gt=(a,b)=>a[0]*b[1]>b[0]*a[1],le=(a,b)=>!gt(a,b),maximum=(a,b)=>gt(a,b)?a:b,minimum=(a,b)=>le(a,b)?a:b,one=q(1n);
function C(n,k){if(n<k)return 0n;let r=1n;for(let j=1n;j<=k;j++)r=r*(n-j+1n)/j;return r;}
const M=q(420n), s=q(3n,2n),alpha=q(207n,500n),th=q(343n,264n);
const cut=43n,H0=q(cut),U=add(one,div(add(s,div(q(15n,4n),M)),alpha)),U3=sub(U,one);
const N=div(pow(sub(mul(q(8n,25n),H0),U3),3),mul(q(6n),pow(div(U3,q(3n)),3)));
ck(gt(N,q(1n,4n))&&gt(mul(q(9n,25n),H0),one),"actual shell disjoint-dominance domain");
const geometric=mul(mul(mul(th,q(4n)),sub(one,div(q(1n,4n),N))),div(
 mul(sub(q(2n,25n),div(q(12n,5n),mul(M,H0))),pow(sub(q(8n,25n),div(U3,H0)),3)),
 pow(add(one,div(U,H0)),4)));
ck(gt(geometric,div(s,M)),"high-H/A transverse shell contradicts negative tau");
let peak=q(0n),where=0;
for(let r=2n;r<cut;r++){
 const cover=div(pow(q(r+4n),4),mul(q(24n),th));const cb=cover[0]/cover[1];const wc=C(r+4n,4n),bin=cb<wc?cb:wc,hmin=1n+(2n*r+4n)/5n;let lo=q(r,bin);
 for(let L=3n;L<hmin;L++) lo=maximum(lo,q((C(L,3n)-1n)*(hmin-L),bin));
 lo=minimum(lo,q(1n,100n));
 const den=sub(q(2n,5n),div(add(q(12n,5n),mul(s,q(r+1n))),M));
 ck(gt(den,q(0n)),"positive span denominator");
 const bound=add(div(mul(q(r),s),den),div(s,lo));
 ck(gt(M,bound),"low-H/A exact rank-specific paid transport");
 if(gt(bound,peak))peak=bound,where=Number(r);
}
const t=q(221n,10000n),k=sub(div(s,t),one);
const hh=add(div(s,t),mul(k,add(mul(add(one,div(s,alpha)),M),div(q(15n,4n),alpha))));
ck(gt(q(130524n),add(sub(hh,one),q(1n,5n))),"linear conductor with m>=5");
const fixed=(z,k)=>Number(z[0]*10n**BigInt(k)/z[1])/10**k;
console.log(JSON.stringify({U:fixed(U,9),N:fixed(N,9),shellTauA:fixed(geometric,12),worstSmallA:fixed(peak,9),where,conductorOverM:fixed(add(sub(hh,one),q(1n,5n)),9)}));
