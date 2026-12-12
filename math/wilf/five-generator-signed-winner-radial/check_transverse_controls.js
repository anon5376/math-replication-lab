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
const ck=(b,s)=>{if(!b)throw Error(s);};
const tests=[[241,[242,243,244,245]],[293,[294,297,302,309]],[509,[510,526,539,566]],[295,[296,300,327,708]]];
const reports=[];
for(const [m,A] of tests){
 ck(primitive(m,A),"genuine e5");
 const S=apery(m,A,true),B=direct(m,A,S.H),D=new Set(S.b.map(key)),H=S.H,L=8*H/25;
 ck(S.C===B.C&&S.G===B.G&&B.ap.every((o,j)=>o===S.a[j]),"independent membership");
 ck(2*(H-L)>H+A[0],"literal dominance separation");
 const non=[1,2,3],N=Math.max(0,L-sum(A.slice(1)))**3/(6*A[1]*A[2]*A[3]);
 let all=new Set(),optional=0,edgeCharge=0,actualParents=0,byAxis=[];
 const heads=A.map((_,i)=>new Map());
 for(const x of S.b)for(let i=0;i<4;i++){
  const k=key(x.map((v,j)=>i===j?0:v)),old=heads[i].get(k);
  if(!old||old[i]<x[i])heads[i].set(k,x);
 }
 for(let i=0;i<4;i++){
  const out=[];
  const ranges=(j,r,path)=>{
   if(j===non.length){
    const x=[0,...path];x[0]=Math.floor((H-w(x,A))/A[0])+1;
    out.push(x);return;
   }
   const k=non[j],lo=k===i?Math.max(1,Math.ceil((H-L)/A[k])):1;
   for(let v=lo;v*A[k]<=r;v++)ranges(j+1,r-v*A[k],[...path,v]);
  };
  ranges(0,i===0?L:H,[]);
  ck(out.length>=N,"declared simplex lower bound");
  const seen=new Set(),byFibre=new Map();
  for(const x of out){
   ck(w(x,A)>H&&w(x,A)<=H+A[0]&&x[i]*A[i]>=H-L,"literal cheap-axis terminal word");
   ck(!all.has(key(x)),"disjoint dominant-coordinate shells");
   all.add(key(x));
   const p=x.map((_,j)=>x.map((v,k)=>v-(j===k?1:0))).find(y=>!D.has(key(y)));
   if(!p){optional++;continue;}
   ck(w(p,A)<=H&&w(p,A)-A[i]*p[i]<=L+A[0],"literal missing parent");
   if(seen.has(key(p)))continue;seen.add(key(p));
   const f=key(p.map((v,k)=>i===k?0:v)),head=heads[i].get(f),qi=head?head[i]+1:0;
   ck(qi<=p[i],"literal first missing exponent");
   edgeCharge+=A[i]*qi;byFibre.set(f,(byFibre.get(f)||0)+1);
  }
  for(const [k,n] of byFibre){
   const head=heads[i].get(k);
   if(head)ck(A[i]*(head[i]+1)*n<=(head[i]+1)*(H-w(head,A)),"weighted missing-side payment");
  }
  actualParents+=seen.size;byAxis.push(out.length);
 }
 ck(optional<=1&&4*actualParents>=all.size-1,"true parent capacity and one optional full-support obstruction");
 let T=0;
 for(const x of S.b)for(let i=0;i<4;i++)T+=H-w(heads[i].get(key(x.map((v,j)=>j===i?0:v))),A);
 ck(T>=edgeCharge,"bounded true endpoint charge");
 reports.push({m,A,H,W5:S.W5,N,byAxis,optional,actualParents,edgeCharge,T});
}
console.log(JSON.stringify(reports));
