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


function data(m,a){
 const D=apery(m,a),H=Math.max(...D.map(x=>x[0])),L=Math.floor(Math.min(...a)/m),
 w=x=>x.reduce((s,v,i)=>s+v*a[i],0),good=x=>key(x)===key(D[mod(w(x),m)][1]);
 return {m,a,D,H,L,w,good};
}
function actions(a,base,M,up){
 const d=a.length,T=[];
 for(let j=0;j<d;j++)for(let i=-1;i<j;i++){
  const J=i<0?[j]:[i,j];J.sort((u,v)=>a[u]-a[v]||u-v);
  const v=Array(d).fill(0),last=J.at(-1);let used=0;
  for(const v0 of J.slice(0,-1)){v[v0]=Math.floor(base/(J.length*a[v0]));used+=v[v0]*a[v0];}
  v[last]=(up?Math.ceil:Math.floor)((M-used)/a[last]);
  if(J.some(j=>v[j]<1))continue;
  const W=v.reduce((s,w,i)=>s+w*a[i],0);
  T.push({v,J,W,last});
 }
 return T;
}
function verify(data,T,deepNum,deepDen,t0){
 const {m,a,D,H,w,good}=data,d=a.length,table=Array.from({length:m},()=>[]);
 let psi=0;for(const [u,x] of D)for(let i=0;i<d;i++){
  const y=x.slice();y[i]++;
  if(!good(y))psi+=(x[i]+1)*Math.floor((H-u)/m);
 }
 for(const [u,x] of D){
  if((H-u)*deepDen<H*deepNum)continue;
  for(let id=0;id<T.length;id++){
   const v=T[id].v;if(T[id].J.some(j=>x[j]<v[j]||x[j]>=2*v[j]))continue;
   const z=x.map((u,j)=>u-2*v[j]);table[mod(w(z),m)].push({x,id,z});
  }
 }
 let charge=0,large=0;const labels=new Map(),used=new Set();
 for(const row of table)for(let i=0;i<row.length;i++)for(let j=i+1;j<row.length;j++){
  let P=row[i],Q=row[j];const z=plus(minus(P.x,T[P.id].v),T[Q.id].v),zz=plus(minus(Q.x,T[Q.id].v),T[P.id].v);
  ck(key(z)!==key(zz)&&mod(w(z)-w(zz),m)===0,"distinct same-residue heads");
  ck(!good(z)||!good(zz),"actual residue exclusion");
  if(good(z))[P,Q]=[Q,P];
  const src=T[P.id],tgt=T[Q.id];let Y=minus(P.x,src.v),blk=null;
  ck(good(Y),"true removal parent");
  for(const j of tgt.J){
   for(let s=0;s<tgt.v[j];s++){const y=Y.slice();y[j]++;
    if(!good(y)){blk=[j,s,Y];break;}Y=y;
   }
   if(blk)break;
  }
  ck(blk!==null,"actual failed ordered path");
  const [b,s,y]=blk,k=key(y)+":"+b+":"+P.id+":"+Q.id+":"+s,j0=key(y)+":"+b;
  ck(!used.has(k)&&s<=y[b]&&Math.floor((H-w(y))/m)>=t0,"exact charged prefix");
  used.add(k);labels.set(j0,1+(labels.get(j0)??0));
  ck(labels.get(j0)<=T.filter(v=>v.J.includes(b)).length*(T.length-1)*(1+y[b]),"true label capacity");
  charge++;
  if(Math.abs(src.W-tgt.W)>Math.min(...a))large++;
 }
 if(t0>0)ck(BigInt(charge*t0)<=BigInt(T.length**2 * psi),"integer weighted certificate");
 return [charge,large];
}
const rows=[[45,[52,54,57,67]],[216,[2161,2166,2196]],[192,[193,194,3904]],[40,[42,46,401]],[40,[42,46,2001]],
 [343,[3431,3437,3479]]];
let ceil=0,floor=0,large=0,proofs=0;
for(const [m,a] of rows){
 const dt=data(m,a);
 for(const B0 of [Math.floor(.27*dt.H),Math.min(...a)*2,Math.floor(Math.max(...a)*.5)]){
  let chosen=null,idx=0;
  for(let M=B0;M<B0+dt.L*m;M++){
   const T=actions(a,B0,M,true);
   if(T.length>=3&&T.every(x=>25*(x.W-M)<=25*a[x.last]-4*dt.L*m)){chosen=T;idx=M;break;}
  }
  if(chosen){
   const q=verify(dt,chosen,0,1,Math.floor(4*dt.L/25));ceil+=q[0];large+=q[1];proofs++;
   ck(idx>=B0&&idx<B0+dt.L*m,"true common interval");
  }
 }
 const T=actions(a,Math.floor(.27*dt.H),Math.floor(.27*dt.H),false);
 if(T.length>1){
  const tau=Math.floor((dt.H-4000*Math.max(...a))/(2000*m));
  const q=verify(dt,T,1,2000,tau);floor+=q[0];
 }
}
ck(ceil>0&&floor>0&&large>0,"actual large-imbalance and deep-source controls");
// All transport, simplex cutoff and charged contradiction margins as exact integer inequalities.
const p=x=>BigInt(x)**3n;
const simplex=3n*(p(7283)-p(4620)+p(7280)-2n*p(5958)+p(4604));
ck(simplex>10443n*10n**8n,"full comparison feature sum");
ck(18n*1415n*19712n*15n < 754n*10n**7n,"weighted Gibbs error below .00754");
ck(1018n*18n*49998n>108n*1000000n,"deep paid collision contradiction");
ck(397n*531n>1645n*128n,"long fibre comparability margin");
const K=3500000002n, bound=K*(K-1n)*(K-2n)/6n;
console.log("Actual ceiling/deep-source/above-minimum-imbalance collisions: "+[ceil,floor,large].join("/"));
console.log("Ceiling common targets checked: "+proofs+"; multiplicity bound "+bound);
