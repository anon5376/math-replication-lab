
const F=require('./physical-core.js'),PC=require('./price-cells.js'),{ascii,ok,how,graph,toN,direct,corridor}=F;
const mod=(x,m)=>(x%m+m)%m;
const fl=(a,b)=>a>=0n?a/b:(a-b+1n)/b;
const ceil=(a,b)=>-fl(-a,b);
function physical(S,t,r){
 const M=t===1?[0n,S.h,2n*S.h]:t===4?[0n,S.h,S.p]:[0n,-S.x,S.p];
 let out=null;
 for(const f of M)for(const i of [0n,1n])for(const k of [0n,1n,2n,3n]){
  const o=f+i*S.u+k*S.a,v=mod(r-o,S.A),p0=v/S.s,t0=v%S.s;
  for(const z of [0n,1n,ceil(S.s-t0,19n)]){
   const N=z===0n?0n:S.R*z-p0-(t0+19n*z)/S.s,b=z===0n?v:(t0+19n*z)%S.s;
   ok(N>=0n&&v+N*S.s-z*S.A===b&&b>=0n,"real start wind and filler",S,t,r,f,i,k,z,N,b);
   const w=o+N*S.w+b*S.B;if(out===null||w<out.w)out={w,z,N,b,f,i,k};
  }
 }
 return out;
}

function leftQuarter(S,q,r){
 const names=q.t===1?[0,1,2]:q.t===4?[0,1,3]:[0,4,3];
 for(const f of names)for(const i of [0n,1n])for(const k of [0n,1n,2n,3n]){
  const j=3n*k+6n*i+BigInt([0,2,4,1,-1][f]),mu=(S.R-1n)*j/3n+2n*i,c=BigInt([0,-10,-20,-1,9][f])-36n*i-19n*k,raw=(mu*S.s+c)/4n,U=ceil(raw-r,S.A),v=r-raw+U*S.A,d4=-76n*U-c;
  if(4n*raw!==mu*S.s+c||v<0n||v>=S.A)throw [q,r,raw,v];
  const left=BigInt(q.q)*S.s, right=left+S.s, point=4n*r+d4;
  if(point<left||point>=right)return {f,i,k,raw,U,v,d4,left,right,point};
 }
 return null;
}
function falsify(){
 const foils=[],seen=new Set();
 for(let R=10;R<=190;R+=6){
  const Q=PC.actualModels(R);
  for(let s=7*(R-1)%8;s<=341;s+=8)if(s>=17&&(R-1)*s>=39){
   const W=ascii(R,s,19,0,-1),n=4n*W.x-1n;
   for(const j of new Set([0n,1n,4n,n/4n,n/2n,n-1n,n])){
    const S=ascii(R,s,19,2n*j,-1),{A,B,w,m}=S,U=S.s*B;
    const M=Q.find(({L,H})=>BigInt(L[0])*U<=BigInt(L[1])*w&&BigInt(H[0])*U>=BigInt(H[1])*w);
    if(!M)continue;
    const D=S.R*w;
    for(const q of M.C){
     const H0=BigInt(q.g)*w+BigInt(q.c)*U;
     const g0=R===10?234n:231n,dp=R===10?77n:74n;
     if((S.s-g0)*D>19n*H0||(S.s-213n)*D<=17n*H0)continue;
     const r=fl((BigInt(q.q+1)*S.s-dp-76n)*D-19n*H0,4n*D);
     if(r<0n||r>=A)continue;
     const v=physical(S,q.t,r),Y=BigInt(q.t)*S.a+8n*v.w;
     const falseHeadrhs=H0*(D-19n*B),trueHeadlhs=(v.w+2n*S.x)*4n*D+g0*B*D;
     const phaseLoss=leftQuarter(S,q,r);if(!phaseLoss||v.b===0n||v.z===0n)continue;
     const key=[R,s,2n*j].join(',');if(seen.has(key))continue;
     if(foils.length>=3&&v.z<=1n&&v.b===0n)continue;
     seen.add(key);foils.push({R,s,T:2n*j,q,r,Y,d:falseHeadrhs-trueHeadlhs,z:v.z,Bcount:v.b,phaseLoss,H0});
     if(foils.length>=4)return verify(foils);
    }
   }
  }
 }
 return verify(foils);
}
function verify(F0){
 const selected=F0.length<=10?F0:[...F0.slice(0,5),...F0.slice(-5)];
 for(const z of selected){
  const S=ascii(z.R,z.s,19,z.T,-1),N=toN(S),G=graph(N),rr=Number(mod(BigInt(z.q.t)*S.a+8n*z.r*S.B,S.m));
  ok(BigInt(G[rr])===z.Y&&direct(N,Number(z.Y))&&!direct(N,Number(z.Y-S.m)),"direct original under failed clearance",z,rr,G[rr]);
 }
 return {count:F0.length,selected};
}
console.log(how(falsify()));
