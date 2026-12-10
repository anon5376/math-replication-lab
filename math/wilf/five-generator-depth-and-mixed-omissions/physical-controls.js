const stash=()=>{},text=x=>console.log(JSON.stringify(x));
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
const cases=[[52,[56,74,78,10433]],[57,[66,75,93,11512]],[84,[216,582,598,1997]],[84,[300,582,598,1997]],[80,[1469,1584,1952,2611]],[80,[1549,1664,1952,2611]],[54,[63,75,436,556]],[49,[99,213,440,597]],[67,[414,416,579,627]],[80,[90,108,238,15683]],[43,[75,91,148,292]],[43,[75,206,220,277]]];
function graph(z){const G=Array(4).fill(0);for(const {y} of z)for(let i=0;i<4;i++)if(y[i])for(let j=0;j<i;j++)if(y[j]){G[i]|=1<<j;G[j]|=1<<i;}return G;}
function comp(G,k=-1){
 let visit=k===-1?0:(1<<k),out=[];
 for(let i=0;i<4;i++)if(!(visit&(1<<i))){
  const cur=[i];visit|=1<<i;
  for(let j=0;j<cur.length;j++)for(let l=0;l<4;l++)if((G[cur[j]]&(1<<l))&&!(visit&(1<<l))){visit|=1<<l;cur.push(l);}
  out.push(cur);
 }
 return out;
}
function exact(m,A){
 const a=apery(m,A,true),z=minMissing(m,A,a),D=new Set(a.b.map(key)),G=graph(z),heads=A.map(()=>new Map()),T=A.map(()=>0),tst=[];
 for(const x of a.b)for(let i=0;i<4;i++){
  const p=key(x.map((v,l)=>l===i?0:v)),old=heads[i].get(p);
  if(!old||old[i]<x[i])heads[i].set(p,x);
 }
 for(const x of a.b)for(let i=0;i<4;i++){
  T[i]+=a.H-w(heads[i].get(key(x.map((v,l)=>l===i?0:v))),A);
 }
 const tau=sum(T),delta=[];
 ck(tau===4*m*a.H-5*sum(a.a),"exact total head");
 for(let k=0;k<4;k++)for(let p=0;p<4;p++)if(p!==k){
  const J=[0,1,2,3].filter(i=>i!==k&&i!==p);
  let Xi=0,R=0,X=0,Y=0,Q=0,loss=0,rect=true;
  const Kat=new Map();
  for(const x of a.b){const h=x[k];if(!Kat.has(h))Kat.set(h,[]);Kat.get(h).push(x);}
  for(const [t,B] of Kat){
   const K=Math.max(...B.map(x=>x[p])),P=K*A[p];
   const map=new Map();
   for(const x of B){const l=x[p];if(!map.has(l))map.set(l,[]);map.get(l).push(x);}
   const qweight=x=>sum(J.map(j=>x[j]*A[j]));
   const F=Math.max(...map.get(0).map(qweight));let row=0,qs=0;
   for(const [l,V] of map){
    const U=Math.max(...V.map(qweight));qs+=2*V.length*U-3*sum(V.map(qweight));row+=V.length*U;
   }
   ck(qs>=0,"true 2D slice head");
   const bXi=B.length*(A[k]*t+P+F-a.H),bR=B.length*P-2*sum(B.map(x=>x[p]*A[p])),bJ=B.length*F-row;
   Xi+=bXi;R+=bR;Y+=bJ;Q+=qs;X+=sum(B.map(x=>x[p]*A[p]));
   if(B.length!==(K+1)*map.get(0).length)rect=false;
  }
  let TJ=sum(J.map(j=>T[j]));
  ck(TJ===2*X-2*Xi+2*R+2*Y+Q,"exact weighted terminal excess identity");
  ck(8*tau-2*m*a.H+10*Xi===5*(2*T[k]+TJ+2*R+2*Y+Q),"exact summed defect identity");
  if(comp(G,k).some(I=>I.length===1&&I[0]===p))ck(rect&&Xi<=0,"graph separation actual");
  delta.push({k,p,rect,Xi,R,Y,Q,TJ,gap:Xi-R-Y,X});
 }
 for(let i=0;i<4;i++)for(let j=0;j<i;j++)if(!(G[i]&(1<<j))){
  const K=[0,1,2,3].filter(k=>k!==i&&k!==j),M=new Map();let gs=0;
  for(const x of a.b){const t=key(x.map((v,k)=>K.includes(k)?v:0));if(!M.has(t))M.set(t,[]);M.get(t).push(x);}
  for(const xs of M.values()){
   const cap=Math.max(...xs.map(x=>w(x,A)));gs+=xs.length*(a.H-cap);
   ck(xs.length===(1+Math.max(...xs.map(x=>x[i])))*(1+Math.max(...xs.map(x=>x[j]))),"literal actual rectangle");
  }
  ck(5*(T[i]+T[j])===m*a.H+tau+5*gs,"nonedge head equality");
  tst.push({i,j,gs,pair:T[i]+T[j]});
 }
 const v=direct(m,A,a.H);
 ck(v.C===a.C&&v.G===a.G&&v.ap.every((w,j)=>w===a.a[j])&&primitive(m,A),"genuine Dijkstra and direct membership");
 const best=delta.reduce((a,b)=>a.gap<b.gap?a:b),worst=delta.reduce((a,b)=>a.gap>b.gap?a:b);
 return {m,A,H:a.H,c:a.C,g:a.G,W5:a.W5,rank:Math.max(...a.b.map(sum)),G,components:comp(G),ar:Array.from({length:4},(_,k)=>comp(G,k).length>1?k:null).filter(v=>v!==null),T,tau,tst,best,worst};
}
const rows=cases.map(([m,A])=>exact(m,A));
stash(rows);text(rows);

