"use strict";
const gcd=(a,b)=>{while(b){const q=a%b;a=b;b=q;}return a;};
const gAll=xs=>xs.reduce(gcd,0);
const sum=xs=>xs.reduce((a,b)=>a+b,0);
const mod=(a,m)=>((a%m)+m)%m;
const w=(x,A)=>sum(x.map((t,j)=>t*A[j]));
const lex=(x,y)=>{for(let j=0;j<x.length;j++)if(x[j]!==y[j])return x[j]-y[j];return 0;};
const key=x=>x.join(",");
function apery(m,A,words=false){
 const a=Array(m).fill(Infinity),b=Array(m).fill(null),v=new Uint8Array(m);
 a[0]=0;if(words)b[0]=A.map(()=>0);
 for(let i=0;i<m;i++){
  let u=-1;for(let r=0;r<m;r++)if(!v[r]&&(u<0||a[r]<a[u]))u=r;
  if(u<0||!Number.isFinite(a[u]))throw Error("non-numerical");
  v[u]=1;
  for(let j=0;j<A.length;j++){
   const t=a[u]+A[j],r=(u+A[j])%m;
   if(t>a[r])continue;
   const x=words?b[u].map((z,k)=>z+(k===j?1:0)):null;
   if(t<a[r]||(words&&lex(x,b[r])<0))a[r]=t,b[r]=x;
  }
 }
 const H=Math.max(...a),W5=4*(H-m+1)-5*(sum(a)/m-(m-1)/2),C=H-m+1,G=sum(a)/m-(m-1)/2;
 return {a,b,H,C,G,W5,W4:3*C-4*G};
}
function direct(m,A,B){
 const seen=new Uint8Array(B+m+1);seen[0]=1;
 for(let x=1;x<seen.length;x++)for(const a of [m,...A])if(x>=a&&seen[x-a]){seen[x]=1;break;}
 const ap=Array(m).fill(Infinity);let g=0,last=-1;
 for(let x=0;x<seen.length;x++)if(seen[x])ap[x%m]=Math.min(ap[x%m],x);else{g++;last=x;}
 if(ap.some(x=>x===Infinity))throw Error("not enough");
 return {ap,C:last+1,G:g};
}
function primitive(m,A){
 if(A.some((a,j)=>a<=m||(j&&A[j-1]===a))||gAll([m,...A])!==1)return false;
 const s=new Uint8Array(A.at(-1)+1);s[0]=1;
 for(let x=0;x<s.length;x++){
  const i=A.indexOf(x);
  if(i>=0){if(s[x])return false;s[x]=1;}
  if(s[x])for(const a of (x===0?[m]:[m,...A]))if(x+a<s.length)s[x+a]=1;
 }
 return true;
}
function minMissing(m,A,orig){
 const D=new Set(orig.b.map(key)),z=new Map();
 for(const x of orig.b)for(let j=0;j<A.length;j++){
  const y=x.map((v,i)=>v+(i===j?1:0)),k=key(y);
  if(D.has(k)||z.has(k))continue;
  if(!y.every((t,i)=>!t||D.has(key(y.map((v,l)=>v-(l===i?1:0))))))continue;
  const t=w(y,A),r=t%m,u=orig.b[r];
  z.set(k,{y,u,t,miss:t-orig.a[r]});
 }
 return [...z.values()].sort((x,y)=>x.t-y.t||lex(x.y,y.y));
}
function analyze(m,A){
 if(!primitive(m,A)||A.some((a,i)=>gAll([m,...A.filter((q,j)=>i!==j)])>1))return null;
 const s=apery(m,A,true),d=A.map((X,i)=>{
  const a=A.filter((_,j)=>i!==j),t=apery(m,a);
  const h=t.H-s.H,g=t.G-s.G;
  const margin=t.C-16*h+20*g;
  const improved=t.a.reduce((n,w,r)=>n+(w>s.a[r]?1:0),0);
  return {X,h,g,C:t.C,G:t.G,W4:t.W4,margin,improved};
 });
 return {m,A,C:s.C,G:s.G,W5:s.W5,d,missing:minMissing(m,A,s)};
}
const ck=(x,s)=>{if(!x)throw Error(s);};
const cases=[[13,[197,198,200,204]],[49,[50,113,172,204]],[81,[1150,1173,1187,1214]],[241,[242,243,244,245]],[293,[294,297,302,309]],[509,[510,526,539,566]],[295,[296,300,327,708]]];
const reports=[];
for(const [m,A] of cases){
 ck(primitive(m,A),"minimal e5");
 const S=apery(m,A,true),t=direct(m,A,S.H),P=A.reduce((s,a)=>s*BigInt(a),1n),r=BigInt(S.H+sum(A)),W=S.a.reduce((s,a)=>s+BigInt(a),0n);
 ck(S.C===t.C&&S.G===t.G&&S.a.every((w,j)=>t.ap[j]===w),"independent exact physical membership");
 const poly=new Map();
 for(const a of S.a)for(let mask=0;mask<16;mask++){
  let y=a,s=1n;for(let j=0;j<4;j++)if(mask&(1<<j))y+=A[j],s=-s;
  poly.set(BigInt(y),(poly.get(BigInt(y))||0n)+s);
 }
 const charges=[...poly].filter(([_,a])=>a!==0n);
 const F=v=>v**3n-charges.reduce((z,[y,c])=>v>y?z+c*(v-y)**3n:z,0n);
 const pts=new Set();
 for(let j=0n;j<=180n;j++)pts.add(j*r/180n);
 for(const [y] of charges)pts.add(y);
 const ptsS=[...pts].filter(a=>0n<=a&&a<=r).sort((a,b)=>a>b?1:a<b?-1:0),v=ptsS.map(F);
 let verified=0;
 for(let j=0;j+1<v.length;j++){
  const a=v[j],b=v[j+1],d=ptsS[j+1]-ptsS[j];
  ck(a>=0n,"missing section measure nonnegative");
  if(a===0n)continue;
  const c=b-a-d**3n;
  ck(c>=0n&&c**3n>=27n*d**3n*a*b,"exact cubic Brunn-Minkowski increment");
  verified++;
 }
 const A0=r**4n-charges.reduce((z,[y,c])=>r>y?z+c*(r-y)**4n:z,0n);
 const A1=4n*r**5n-charges.reduce((z,[y,c])=>r>y?z+c*(4n*(r-y)**5n+5n*y*(r-y)**4n):z,0n);
 const tile=24n*P*BigInt(m),T=4n*BigInt(m*S.H)-5n*W;
 ck(A0===r**4n-tile,"independent four-volume integral");
 ck(A1-4n*r*A0===24n*P*T+36n*P*BigInt(m*sum(A)),"independent first radial moment integral");
 const Bnum=r*(r**4n-tile), Nnum=(24n*P*T+36n*P*BigInt(m*sum(A)));
 // t/(theta-1)=(24 P T+36 P m S)/(R(R^4-24 Pm)).
 if(Nnum<Bnum)ck((r**4n-tile)*Bnum**4n>=r**4n*(Bnum-Nnum)**4n,"exact single-orthant lower bound");
 reports.push({m,H:S.H,W5:S.W5,points:ptsS.length,verified});
}
console.log(JSON.stringify(reports));
