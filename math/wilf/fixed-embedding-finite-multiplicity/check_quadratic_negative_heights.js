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


function choose(N,K){
 N=BigInt(N);K=BigInt(K);if(K<0n||K>N)return 0n;let v=1n;
 for(let j=1n;j<=K;j++)v=v*(N-j+1n)/j;return v;
}
let caps=0;
for(let d=2;d<=9;d++)for(let R=2;R<=40;R++){
 const p=Math.floor(R/2),q=R-p;
 let signed=0n,control=0n;
 for(let i=0;i<=d;i++)for(let j=0;j<=d-i;j++){
  const z=choose(d,i+j)*choose(p,i)*choose(q,j);
  signed+=z*choose(i+j,i);control+=z;
 }
 ck(control===choose(d+R,d)&&signed>control,"strict balanced signed cap excess");
 caps++;
}
let heads=0,pairs=0;
for(const [m,a] of [[13,[22,23,25]],[45,[52,54,57,67]],[20,[23,27,29,32,35,36]],
 [4,[5,6,7]],[43,[56,167,170,216]],[192,[193,194,3904]]]){
 const D=apery(m,a),d=a.length,H=Math.max(...D.map(x=>x[0])),W=new Map(D.map(([w,x])=>[key(x),w]));
 const max=(base,i)=>{
  const z=[...base];let k=0;while(W.has(key(z))){z[i]++;k++;}
  z[i]--;return [z,k-1,W.get(key(z))];
 };
 const Aabs=[],rad=[];let budget=0;
 for(const [_,x] of D)for(let i=0;i<d;i++){
  budget+=H-max(x,i)[2];heads++;
 }
 for(let i=0;i<d;i++){const q=max(Array(d).fill(0),i);rad[i]=q[1];Aabs[i]=H-q[2];}
 for(let i=0;i<d;i++)for(let j=i+1;j<d;j++){
  const ei=Array(d).fill(0),ej=Array(d).fill(0);ei[i]=1;ej[j]=1;
  const ci=max(ej,i),cj=max(ei,j),Aij=H-ci[2],Aji=H-cj[2];
  ck((rad[i]-ci[1])*a[i]-a[j]===Aij-Aabs[i]&&
     (rad[j]-cj[1])*a[j]-a[i]===Aji-Aabs[j],"exact elevated true head identity");
  ck((rad[i]+1)*Aabs[i]+(rad[j]+1)*Aabs[j]+(ci[1]+1)*Aij+(cj[1]+1)*Aji<=budget,"distinct weighted head entries");
  pairs++;
 }
}
console.log("Exact signed caps, true head rows, and elevated head pairs passed: "+[caps,heads,pairs].join("/"));

