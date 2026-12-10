"use strict";
const assert=require("node:assert/strict");
function apery(m,G){
 const d=Array(m).fill(Infinity),used=Array(m).fill(false);d[0]=0;
 for(let i=0;i<m;i++){
  let r=-1;
  for(let j=0;j<m;j++)if(!used[j]&&(r<0||d[j]<d[r]))r=j;
  if(r<0||!Number.isFinite(d[r]))break;
  used[r]=true;
  for(const g of G){const v=(r+g)%m;d[v]=Math.min(d[v],d[r]+g);}
 }
 return d;
}
let checked=0;
for(const d of [2,3,4,5,7,9])for(const q of [2,3,7,11,19,26]){
 const m=d*q;
 for(const k of [q,q+1,q+30,10000]){
  const G=[m+d,...Array.from({length:d-1},(_,i)=>m*k+i+1)];
  const z=apery(m,G);
  const want=Array(m).fill(null);
  for(let r=0;r<d;r++)for(let j=0;j<q;j++){
   const w=(r?m*k+r:0)+(m+d)*j;want[w%m]=w;
  }
  assert.deepEqual(z,want);
  for(let i=0;i<G.length;i++)assert(apery(m,G.filter((_,j)=>i!==j))[G[i]%m]>G[i]);
  const H=Math.max(...z),c=H-m+1,g=z.reduce((x,y)=>x+y,0)/m-(m-1)/2,W=(d+1)*(c-g)-c;
  assert.equal(H,m*k+d*q*q-1);
  assert.equal(c,d*q*(k+q-1));
  assert.equal(g,(d-1)*q*k+d*q*(q-1)/2);
  assert.equal(W,q*k+d*(d-1)*q*(q-1)/2);
  checked++;
 }
}
for(const k of [327,328,10000]){
 const C=44*k+440,W=11*k+660;
 assert.equal(2122*W<609*C,k>=328);
}
console.log(checked+" finite Apéry controls and both sides of the benchmark cutoff passed.");

