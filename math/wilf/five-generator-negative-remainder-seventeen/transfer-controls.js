
const F=require('./physical-core.js'),PC=require('./price-cells.js'),{ascii,ok,how,graph,toN,direct,corridor}=F;
const mod=(x,m)=>(x%m+m)%m;
const fl=(a,b)=>a>=0n?a/b:(a-b+1n)/b;
const ceil=(a,b)=>-fl(-a,b);
function physical(S,t,r){
 const M=t===1?[0n,S.h,2n*S.h]:t===4?[0n,S.h,S.p]:[0n,-S.x,S.p];
 let out=null;
 for(const f of M)for(const i of [0n,1n])for(const k of [0n,1n,2n,3n]){
  const o=f+i*S.u+k*S.a,v=mod(r-o,S.A),p0=v/S.s,t0=v%S.s;
  for(const z of [0n,1n,ceil(S.s-t0,17n)]){
   const N=z===0n?0n:S.R*z-p0-(t0+17n*z)/S.s,b=z===0n?v:(t0+17n*z)%S.s;
   ok(N>=0n&&v+N*S.s-z*S.A===b&&b>=0n,"real start wind and filler",S,t,r,f,i,k,z,N,b);
   const w=o+N*S.w+b*S.B;if(out===null||w<out.w)out={w,z,N,b,f,i,k};
  }
 }
 return out;
}
function test(R,s,T){
 const S=ascii(R,s,17,T,-1),{A,B,w,m}=S,U=S.s*B;
 const M=PC.actualModels(R).find(({L,H})=>BigInt(L[0])*U<=BigInt(L[1])*w&&BigInt(H[0])*U>=BigInt(H[1])*w);
 ok(M,"actual ideal physical chart",R,s,T);
 const D=S.R*w,L=[],G=graph(toN(S)),C=corridor(S);
 for(const q of M.C){
  const H0=BigInt(q.g)*w+BigInt(q.c)*U;
  if((S.s-213n)*D<=17n*H0)continue;
  const r=fl((BigInt(q.q+1)*S.s-134n)*D-17n*H0,4n*D);
  if(r<0n||r>=A)continue;
  const v=physical(S,q.t,r),Y=BigInt(q.t)*S.a+8n*v.w,J=Y-m;
  const a=BigInt(q.a),b=BigInt(q.b),t=BigInt(q.t),den=16n*S.R;
  const SA=(den*t+8n*den*BigInt(q.g)-70n*S.R-a)/5n,SB=(8n*den*BigInt(q.c)-80n*S.R-b)/5n;
  const mean=14n*S.R*w+SA*w+SB*U+den*U+den*8n*(72n*B+S.u);
  ok(G[Number(mod(t*S.a+8n*r*B,m))]===Number(Y)&&direct(toN(S),Number(Y))&&!direct(toN(S),Number(J)),"literal graph/membership of candidate head",S,q,r,Y,v);
  ok((v.w+2n*S.x)*4n*D+213n*B*D>=H0*(D-17n*B)&&8n*S.R*(2n*C.g+m-1n)<=mean,"true head/mean transfer",S,q,r,Y,v);
  const score=(a*w+b*U-74112n*S.R*B)*w-2176n*B*H0;
  ok(den*w*C.W>=score,"actual original Wilf above computed score",S,q,r,Y,v,score,C.W);
  L.push({r,Y,W:C.W,score,z:v.z,Bcount:v.b});
 }
 return {R,s,T,L};
}
const S=ascii(10,221,17,0,-1),u=(41n*S.s-61n)/4n,v=2n*S.A-u;
ok(v>=0n&&v<S.A&&4n*v+41n*S.s-8n*10n*S.s===-75n,"literal exact fractional physical displacement",S,u,v);
ok(-136n+61n===-75n&&-75n< -65n,"the physical delta falls outside the negative-fifteen bound");
const rows=[[10,325,0],[10,325,60],[16,379,0],[22,329,32],[46,401,0],[106,325,30],[430,329,40],[628,375,14],[706,709,0]].map(a=>test(...a));
ok(rows.filter(a=>a.L.length).length>=7,"independent transfer controls",rows);
console.log(how({rawSourceDisplacement:{literal:S.R,s:S.s,origin:u,v,deltaNumerator:-75},rows}));
