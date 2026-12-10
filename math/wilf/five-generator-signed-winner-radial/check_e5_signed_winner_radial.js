"use strict";
const ck=(ok,s)=>{if(!ok)throw Error(s);};
function gcd(a,b){if(a<0n)a=-a;while(b){const t=a%b;a=b;b=t;}return a;}
function Q(a,b=1n){if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return [a/g,b/g];}
const add=(a,b)=>Q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);
const neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),pow=(a,n)=>Q(a[0]**BigInt(n),a[1]**BigInt(n));
const gt=(a,b)=>a[0]*b[1]>b[0]*a[1],ge=(a,b)=>a[0]*b[1]>=b[0]*a[1];
const zero=Q(0n),one=Q(1n),two=Q(2n);
const binom=(n,k)=>{if(k<0||k>n)return 0n;let b=1n;for(let i=1;i<=k;i++)b=b*BigInt(n-i+1)/BigInt(i);return b;};
function mon(i,j,c=one){return c[0]===0n?new Map():new Map([[i+","+j,c]]);}
const C=a=>mon(0,0,a);
function padd(a,b){const p=new Map(a);for(const[k,c]of b){const d=add(p.get(k)||zero,c);if(d[0]===0n)p.delete(k);else p.set(k,d);}return p;}
function pscale(a,b){let p=new Map();for(const[k,c]of a){const d=mul(b,c);if(d[0]!==0n)p.set(k,d);}return p;}
function pmul(a,b){let p=new Map();for(const[k,c]of a){const [i,j]=k.split(",").map(Number);for(const[l,d]of b){const [s,t]=l.split(",").map(Number),id=(i+s)+","+(j+t),v=add(p.get(id)||zero,mul(c,d));if(v[0]===0n)p.delete(id);else p.set(id,v);}}return p;}
function certificate(p,emax,xmax){
 const v=Array.from(p).map(([k,c])=>[...k.split(",").map(Number),c]);
 const n=Math.max(0,...v.map(a=>a[0])),m=Math.max(0,...v.map(a=>a[1]));
 const B=Array.from({length:n+1},(_,i)=>Array.from({length:m+1},(_,j)=>{
  let r=zero;for(const [k,l,c]of v)if(k<=i&&l<=j){const numerator=binom(i,k)*binom(j,l),denominator=binom(n,k)*binom(m,l);
   r=add(r,mul(c,mul(Q(numerator,denominator),mul(pow(emax,k),pow(xmax,l)))));
  }return r;
 }));
 function split(b,axis){
  if(axis===0){
   let L=[],R=[],v=b.map(row=>row.slice());
   while(v.length){L.push(v[0]);R.unshift(v.at(-1));v=v.slice(0,-1).map((row,i)=>row.map((x,j)=>div(add(x,v[i+1][j]),two)));}
   return [L,R];
  }
  const T=z=>z[0].map((_,j)=>z.map(row=>row[j]));
  return split(T(b),0).map(T);
 }
 let stack=[[B,0]],nodes=0,maxD=0;
 while(stack.length){
  const [z,d]=stack.pop();nodes++;maxD=Math.max(maxD,d);
  if(z.every(row=>row.every(c=>c[0]>=0n)))continue;
  ck(d<=24,"unproved Bernstein box");
  const axis=n&&m?d%2:n?0:1;
  for(const w of split(z,axis))stack.push([w,d+1]);
 }
 return [nodes,maxD,n,m];
}
const risk=Q(9n,10n),nDegree=10;
const A=[new Map(),C(one)],B=[new Map(),new Map()],F=[C(one)];
for(let j=0;j<nDegree;j++){
 const x=padd(mon(0,1),mon(1,0,Q(-BigInt(j))));F.push(pmul(F[j],x));
 if(j===0)continue;
 const d=padd(C(one),mon(1,0,Q(-BigInt(j)))),s=Q(BigInt(j+2),BigInt(j+5));
 A[j+1]=pscale(pmul(d,A[j]),s);
 B[j+1]=pscale(padd(pmul(d,B[j]),pscale(F[j],Q(BigInt(j+1)))),s);
}
const st=[[1n]];
for(let i=1;i<=nDegree;i++){st[i]=Array(i+1).fill(0n);for(let j=1;j<=i;j++)st[i][j]=(st[i-1][j-1]||0n)+BigInt(j)*(st[i-1][j]||0n);}
let ap=new Map(),bp=new Map();
for(let i=1;i<=nDegree;i++){
 const c=i===1?add(sub(one,risk),mul(risk,Q(BigInt(nDegree)))):mul(risk,Q((-1n)**BigInt(i+1)*binom(nDegree,i)));
 for(let j=1;j<=i;j++){
   const factor=mon(i-j,0,mul(c,Q(st[i][j])));
   ap=padd(ap,pmul(factor,A[j]));bp=padd(bp,pmul(factor,B[j]));
 }
}
const ab=Q(215n,100n),bb=Q(101n,100n),em=Q(1n,26n);
const upper=new Map(Array.from(bp).map(([k,c])=>{const [i,j]=k.split(",").map(Number);ck(j>=1,"divide by X");return [i+","+(j-1),neg(c)];}));
const minA=certificate(padd(ap,C(neg(ab))),em,one),minB=certificate(padd(bp,C(bb)),em,one),maxB=certificate(upper,em,one);
let best=one;
for(let i=0n;i<1000n;i++){
 const lo=Q(i,1000n),hi=Q(i+1n,1000n),fac=add(sub(one,risk),mul(risk,pow(sub(one,hi),nDegree-1)));
 const scale=mul(Q(13n),lo),p=mul(fac,gt(scale,one)?scale:one);
 ck(ge(p,Q(13n,25n)),"long remainder pointwise polynomial envelope");
 if(gt(best,p))best=p;
}
console.log(JSON.stringify({minA,minB,maxB,envelopeLower:Number(best[0]*1000000n/best[1])/1e6}));

const T0=Q(887n,50000n),T1=Q(221n,10000n),th=Q(343n,264n),kap=Q(6003n);
const three=Q(3n),four=Q(4n),thetaMinus=sub(th,one),r15=Q(3n,2n);
const alpha=Q(207n,500n),U0=Q(2832n,207n),C0=sub(U0,three);
const capSimple=div(pow(mul(r15,add(U0,one)),4),C0);
const t0u=mul(Q(2n,5n),sub(one,T0));
function cut(u){return div(pow(u,4),add(add(one,u),add(pow(u,2),pow(u,3))));}
ck(gt(mul(mul(four,thetaMinus),cut(t0u)),T0),"base radial threshold");
ck(gt(capSimple,pow(mul(r15,Q(5n)),4)),"maximum at the U0 endpoint");
ck(div(capSimple,mul(mul(Q(24n),th),pow(T0,4)))[0]/div(capSimple,mul(mul(Q(24n),th),pow(T0,4)))[1]===7129714849n,"basic cutoff");
const m0=10000000n;
ck(gt(Q(24n*m0),mul(Q(17n**4n),pow(C0,3))),"R/C>17, H/C>13");
ck(24n*m0>104n**4n,"H/A, H/m >100 by rank count");
const budget=Q(7n,4n),hard=Q(51n,104n),Rho=Q(2n,5n),sBound=Q(3n,2n),Hinv=Q(1n,100n);
const mBase=mul(ab,Rho),mSlope=sub(mBase,bb),denMin=add(mBase,mul(mul(mSlope,sBound),Hinv));
ck(gt(zero,mSlope)&&gt(mul(budget,denMin),sBound),"optimized heavy-aspect sum");
ck(gt(mul(ab,sub(Rho,mul(mul(Q(8n,5n),sBound),Hinv))),zero),"denominator positive at h1=s");
let KQ=zero, KQwhere=null;const X=[];
for(let k=0n;k<=3n;k++)for(let j=0n;j<=3n-k;j++){
 const ksum=k===0n?zero:div(add(mul(Q(k),Q(1n,2n)),budget),hard);
 const kmin=mul(two,Q(k));
 for(const ell of k===0n?[zero]:[kmin,ksum]){
  ck(ge(ell,kmin),"heavy sum feasibility");
  const prod=mul(pow(two,Number(j)),k===0n?one:mul(pow(two,Number(k-1n)),sub(ell,mul(two,Q(k-1n)))));
  const U=add(Q(4n-k+j),ell),v=div(pow(mul(r15,add(U,one)),4),prod);
  ck(gt(kap,v),"corner of exact aspect box");
  if(gt(v,KQ))KQ=v,KQwhere=[String(k),String(j),String(ell[0]),String(ell[1])];
  X.push([Number(k),Number(j),Number(v[0]*1000n/v[1])/1000]);
 }
}
const u=mul(Q(2n,5n),sub(one,T1)),u4=pow(u,4);
const den=add(add(one,u),add(pow(u,2),pow(u,3)));
const cp=sub(one,div(add(add(one,mul(two,u)),mul(three,pow(u,2))),pow(den,2)));
ck(gt(cp,zero),"positive derivative");
let integral=zero,positive=0;const h=Q(1n,5000n),jmax=250n;
for(let j=1n;j<=jmax;j++){
 const delta=mul(h,Q(j)),v=add(u,delta),eps=div(delta,v),gap=sub(div(u,three),delta);
 ck(gt(gap,zero)&&gt(Q(1n,3n),eps),"positive spacing, exact pair-angle domain");
 const ratio=div(v,gap),N3=12n*(ratio[0]/ratio[1]+1n),eps3=pow(eps,3);
 const B=add(mul(Q(18n),pow(eps,2)),mul(Q(N3-29n),eps3));
 const loss=mul(B,sub(one,u4)),L=sub(thetaMinus,mul(th,loss));
 if(gt(L,zero)){ck(gt(one,loss),"positive layer can use theta>=theta0");integral=add(integral,mul(h,L));positive++;}
}
const loss=mul(four,add(mul(thetaMinus,cut(u)),mul(cp,integral)));
const maxm=div(kap,mul(mul(Q(24n),th),pow(T1,4))),bound=maxm[0]/maxm[1];
ck(gt(loss,T1),"winner-spacing radial threshold");
ck(bound===807045116n,"sharp explicit integer threshold from rounded constants");
console.log(JSON.stringify({basicBound:7129714849,bound:Number(bound),KQwhere,K4:Number(KQ[0]*1_000_000n/KQ[1])/1e6,positive,radialLower:Number(loss[0]*1_000_000_000n/loss[1])/1e9}));
