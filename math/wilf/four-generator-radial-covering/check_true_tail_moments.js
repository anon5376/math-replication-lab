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
 const d=padd(C(one),mon(1,0,Q(-BigInt(j)))),s=Q(BigInt(j+2),BigInt(j+4));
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
const ab=Q(1807n,1000n),bb=Q(101n,100n),em=Q(1n,26n);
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

const th=Q(25n,18n),s0=Q(698074n,10000000n),s1=Q(7561n,100000n);
const KK=Q(4228n,1000n),kk=Q(5n,8n),gC=Q(51n,104n),cap=Q(111n,100n);
ck(500000n*207n**2n>3n*16n**3n*1293n**2n && 49n**3n<120000n,"H/C>13, H/m>46 for m>=20000");
const emax=Q(1n,46n),D=add(div(ab,two),mul(sub(div(ab,two),bb),emax));
ck(gt(sub(mul(ab,sub(div(one,two),mul(Q(3n,2n),emax))),mul(bb,emax)),zero)&&gt(mul(cap,D),one),"ratio optimized at zero first head");
const amax=div(add(div(one,two),cap),gC),both=div(add(one,cap),gC),K3=pow(KK,3);
for(const r of [one,two])for(const s of [one,two,amax]){
 ck(gt(K3,div(pow(add(two,add(r,s)),3),mul(r,s))),"actual ratio maximum on corner");
}
ck(gt(K3,div(pow(add(two,both),3),mul(two,sub(both,two)))),"two large generator ratios");
ck(gt(kk,div(amax,add(two,amax))),"bound C/S");
const u=div(sub(one,s1),two),u2=pow(u,2),u3=pow(u,3),du=add(one,add(u,u2));
const c=div(u3,du),cp=sub(one,div(add(one,mul(two,u)),pow(du,2)));
const base=mul(sub(th,one),c),coef=div(mul(kk,K3),mul(Q(24n),s0));
let total=zero,positive=0;
for(let j=1n;j<=120n;j++){
 const eta=Q(j,4000n),v=add(u,eta);
 const B=div(mul(coef,pow(eta,2)),mul(mul(u,add(sub(u,eta),mul(kk,s0))),pow(v,2)));
 const value=sub(sub(th,one),mul(B,sub(one,u3))),mass=gt(value,zero)?value:zero;
 if(mass[0]>0n)positive++;
 total=add(total,mul(Q(1n,4000n),mass));
}
const lower=mul(Q(3n),add(base,mul(cp,total)));
ck(gt(lower,s1),"120 actual angular charges force t>.07561");
const bound=div(K3,mul(mul(Q(6n),th),pow(s1,3))),floor=bound[0]/bound[1];
console.log("Paid radial lower bound "+(lower[0]*1000000n/lower[1])+"/1e6; positive layers "+positive+"; multiplicity <= "+floor+".");
