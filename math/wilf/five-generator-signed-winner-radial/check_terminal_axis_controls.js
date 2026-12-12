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
let nTerminal=0,nPaid=0;
const rows=[];
for(const [m,A] of cases){
 ck(primitive(m,A),"literal e5");
 const S=apery(m,A,true),v=direct(m,A,S.H),z=minMissing(m,A,S),D=new Set(S.b.map(key));
 ck(S.C===v.C&&S.G===v.G&&v.ap.every((a,j)=>a===S.a[j]),"dual physical verification");
 const R=Math.max(...S.b.map(sum)),K=Math.max(...S.b.filter(x=>sum(x)===R).map(x=>x[3])),b=R-K,h=Math.min(...z.map(x=>sum(x.y)));
 const heads=A.map((_,i)=>new Map());
 for(const x of S.b)for(let i=0;i<4;i++){
  const k=key(x.map((v,j)=>j===i?0:v)),old=heads[i].get(k);
  if(!old||old[i]<x[i])heads[i].set(k,x);
 }
 let T=0,TR=0,Ty=A.map(()=>0),massL=0;
 for(const x of S.b)for(let i=0;i<4;i++){
  const y=heads[i].get(key(x.map((v,j)=>j===i?0:v))), d=S.H-w(y,A),dr=R-sum(y);
  ck(d>=(A[0]-(b-1)*(A[3]-A[0]))*dr,"exact terminal-axis physical head");
  if(i===0)massL+=A[0]*y[0];
  T+=d;TR+=dr;Ty[i]+=d;
 }
 let sumq=0,sumFloor=0,count=0;
 for(let s=0;s<b;s++)for(let u=0;u<=s;u++)for(let v=0;v<=s-u;v++){
  const x=[u,v,s-u-v,R-s],x0=[u,v,s-u-v,0],f=heads[3].get(key(x0)),q=f?f[3]+1:0;
  ck(!D.has(key(x))&&q>=Math.max(0,h-s),"actual missing top cap and paid terminal prefix");
  sumq+=q;sumFloor+=Math.max(0,h-s);count++;
 }
 ck(TR>=sumq&&sumq>=sumFloor,"literal orientation-local paid rank charge");nTerminal+=count;
 let flow=[];
 for(let j=1;j<4;j++){
  const d=A[j]-A[0];let good=0;
  for(const u of heads[0].values())if(u[0]>0&&S.H-w(u,A)<d){
   const p=u.slice();p[0]--;const q=p.slice();q[j]++;
   ck(w(q,A)>S.H&&heads[j].get(key(p.map((v,l)=>l===j?0:v))).every((v,l)=>v===p[l]),"literal disjoint good-fibre transition");
   good++;
  }
  ck(Ty[j]>=A[0]*good&&(T-Ty[0])>=A[0]*good,"pay j separately from the first-axis head");
  ck(good*(R+1)*d*S.H>=d*massL-Ty[0]*S.H,"rank-fibre mass after actual first-axis head");
  flow.push(good);nPaid+=good;
 }
 rows.push({m,R,h,b,K,rankT:TR,topMissing:count,topPayment:sumq,flows:flow});
}
console.log(JSON.stringify({nTerminal,nPaid,rows}));
