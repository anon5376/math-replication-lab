"use strict";
function ck(x,s){if(!x)throw Error(s);}
function lex(x,y){for(let i=0;i<x.length;i++)if(x[i]!==y[i])return x[i]-y[i];return 0;}
function apery(m,a) {
 const d=a.length,D=Array(m).fill(null),done=Array(m).fill(false);D[0]=[0,Array(d).fill(0)];
 for(let i=0;i<m;i++){
  let j=-1;for(let k=0;k<m;k++)if(!done[k]&&D[k]&&(j<0||D[k][0]<D[j][0]))j=k;
  if(j<0)return;done[j]=true;
  for(let t=0;t<d;t++){
   const w=D[j][0]+a[t],v=w%m,x=D[j][1].slice();x[t]++;
   if(!D[v]||w<D[v][0]||w===D[v][0]&&lex(x,D[v][1])<0)D[v]=[w,x];
  }
 }
 return D;
}
const plus=(a,b)=>a.map((x,i)=>x+b[i]),minus=(a,b)=>a.map((x,i)=>x-b[i]),
  meet=(a,b)=>a.map((x,i)=>Math.min(x,b[i])),rank=x=>x.reduce((a,b)=>a+b,0),
  mod=(x,m)=>(x%m+m)%m,key=x=>x.join(",");


let sections=0,rows=0;
for(const [m,a] of [[45,[52,54,57,67]],[20,[23,27,29,32,35,36]],[63,[127,196]],
 [64,[1025,1028,1040]],[216,[2161,2166,2196]],[43,[56,167,170,216]]]){
 const D=apery(m,a), d=a.length,H=Math.max(...D.map(x=>x[0])), cmap=new Map(D.map(([w,x])=>[key(x),w]));
 let gs=0n, n=0n,hs=0n;
 for(let u=0;u<m;u++){
  const [w,x]=D[u];gs+=BigInt((w-u)/m);
  n+=BigInt(Math.floor((H-w)/m));
  for(let j=0;j<d;j++){
   const y=x.slice();let head=w;
   for(;;){y[j]++;const v=cmap.get(key(y));if(v===undefined)break;head=v;}
   hs+=BigInt(H-head);
   rows++;
  }
 }
 const c=BigInt(H-m+1);
 ck(n===c-gs,"actual n by integer t");
 const W=BigInt(d+1)*n-c;
 ck(2n*hs===BigInt(m)*(2n*W+BigInt(d-1)*BigInt(m-1)),"actual head slack identity");
 sections++;
}
let pairs=0;
for(const d of [2,3,4,8,19])for(let it=0;it<41;it++){
 const x=Array.from({length:d},(_,j)=>BigInt(((j+7)*(it+11)+j*j*13)%41-20)),
       z=-x.reduce((a,b)=>a+b,0n),tot=x.reduce((s,v)=>s+v*v,z*z);
 let ch=0n;
 for(const u of x)ch+=2n*(u+z)**2n-3n*(u*u+z*z);
 ck(ch===-tot-BigInt(d+3)*z*z&&ch<=-tot,"exact continuous pair Gibbs contraction");
 pairs++;
}
function p3(x){return BigInt(x)**3n;}
const den=10n**12n;
const full=3n*(p3(7283)-p3(4620)+p3(7280)-2n*p3(5958)+p3(4604));
ck(full*10000n>10443n*den,"six-action simplex volume");
ck(18n*1415n*7712n*1000005n < 2n*10n**14n,"physical transport error < .002");
ck(54n*10000n < 208n*5900n,"strict paid block capacity");
console.log("Exact head-budget and pair contraction checked; sections / head rows / contraction rows "+sections+"/"+rows+"/"+pairs);
