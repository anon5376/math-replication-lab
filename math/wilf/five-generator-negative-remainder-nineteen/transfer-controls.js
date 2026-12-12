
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


const menus=[[[0,0],[2,1],[4,2]],[[0,0],[2,1],[1,1]],[[0,0],[-1,0],[1,1]]];
function literalSample(S,L,H){
 const R=Number(S.R),[n,d]=[BigInt(L[0]+H[0]),BigInt(L[1]+H[1])],nu=(R-1)/3,table=[],U=S.s*S.B;
 for(let i=0;i<3;i++){
  const p=menus[i].flatMap(([c,g])=>[0,1].flatMap(i=>[0,1,2,3].map(k=>[nu*(3*k+6*i+c)+2*i,g+k])));
  table[i]=[];
  for(let j=0;j<4*R;j++){
   let fl0=null,sl0=null,fl1=null,sl1=null;
   for(const [u,g]of p){
    const v=mod(j-u,4*R),q=(v-v%4)/4,f=v%4;
    const a=BigInt(g),b=BigInt(f+4*q),da=BigInt(g+4*(R-q)),db=BigInt(f);
    const x=a*n+b*d,y=da*n+db*d;
    const u0=a*S.w+b*U,u1=da*S.w+db*U;
    if(fl0===null||x<fl0)fl0=x;if(sl0===null||y<sl0)sl0=y;
    if(fl1===null||u0<fl1)fl1=u0;if(sl1===null||u1<sl1)sl1=u1;
   }
   table[i].push([fl1<sl1?fl1:sl1,sl0<fl0?1n:0n]);
  }
 }
 let cost=0n,slow=0n;
 for(let v=0n;v<S.A;v++){
  const q=4n*v-77n,x=fl(q,S.s),j=Number(mod(x,4n*S.R)),f=mod(q,S.s)*S.B;
  for(let i=0;i<3;i++){
   const wt=[2n,3n,3n][i];cost+=wt*(table[i][j][0]+f);slow+=wt*table[i][j][1];
  }
 }
 return {cost,slow};
}

function trueAnyWind(S,t,r){
 const M=t===1?[0n,S.h,2n*S.h]:t===4?[0n,S.h,S.p]:[0n,-S.x,S.p];
 let out=null;
 for(const f of M)for(const i of [0n,1n])for(const k of [0n,1n,2n,3n]){
  const o=f+i*S.u+k*S.a,v=mod(r-o,S.A),p0=v/S.s,t0=v%S.s;
  for(let z=0n;z<=S.s;z++){
   const N=z===0n?0n:S.R*z-p0-(t0+19n*z)/S.s,b=z===0n?v:(t0+19n*z)%S.s;
   ok(v+N*S.s-z*S.A===b&&(z===0n||N>0n)&&b>=0n,"literal full physical wind word",S,t,r,o,v,z,N,b);
   const y=o+N*S.w+b*S.B;if(out===null||y<out.y)out={y,z,N,b,o};
  }
 }
 return out;
}
function actual(R,s,T,far=false){
 const S=ascii(R,s,19,T,-1),{A,B,w,m}=S,U=S.s*B,DM=S.R*w,
  g0=R===10?234n:231n,dplus=R===10?77n:74n,L0=R===10?3460n:3406n;
 const C=PC.actualModels(R).filter(({L,H})=>BigInt(L[0])*U<=BigInt(L[1])*w&&BigInt(H[0])*U>=BigInt(H[1])*w);
 const N=toN(S),G=far?null:graph(N),X=corridor(S);
 if(G)ok(X.W===BigInt(F.actualW(N,G).W),"literal original vs exact physical corridor",S,X);
 const out=[];
 for(const {L,H,C:Q,bins,last}of C){
  const {Fw,Fa,Fb,count}=PC.sampled(R,s,bins,last),ideal=literalSample(S,L,H);
  ok(Fw*w+Fa*U+Fb*B===ideal.cost&&count===ideal.slow,"independent full shifted integer ideal sample and directions",S,L,H,Fw,Fa,Fb,count,ideal);
  for(const j of Q){
   const H0=BigInt(j.g)*w+BigInt(j.c)*U,t=BigInt(j.t);
   ok(3n*H0<=3n*U+(2n*S.R+19n)*w,"true matching-fine gap gives sharper uniform head cap",S,j,H0);
   if((S.s-g0)*DM<=19n*H0)continue;
   const r=fl((BigInt(j.q+1)*S.s-dplus-76n)*DM-19n*H0,4n*DM),v=physical(S,j.t,r);
   if(r<0n||r>=A)continue;
   const Y=t*S.a+8n*v.w,rr=Number(mod(t*S.a+8n*r*B,m)),F0=trueAnyWind(S,j.t,r);
   ok(F0.y===v.w&&(G===null||BigInt(G[rr])===Y)&&direct(N,Number(Y))&&!direct(N,Number(Y-m)),"raw source head and prior gap, with all independent physical winds",S,r,Y,v,j,F0);
   ok((v.w+2n*S.x)*4n*DM+g0*B*DM>=H0*(DM-19n*B),"actual quarter protection",S,v,H0);
   ok((2n*X.g+m-1n)*2n*A<=(14n*S.a+8n*(77n+dplus)*B+32n*S.u)*A+ideal.cost+76n*count*B,"true original mean below exact sample proxy",S,X,ideal,count);
   const res=(A*S.R*(8n*t*w+64n*H0-35n*w-8n*L0*B)-10n*S.R*ideal.cost-760n*S.R*count*B)*w-1216n*A*B*H0;
   ok(8n*S.R*A*w*X.W>=res,"actual Wilf over exact sampled score",S,X,res);
   const common=(BigInt(j.a)*w+BigInt(j.b)*U-112n*H0>=32n*S.R*U+4n*S.R*S.R*w);
   out.push({r,Y,count,sampleNumer:ideal.cost,actualW:X.W,score:res,common,winning:F0});
  }
 }
 ok(out.length,"at least one true nineteen clearance witness",S);
 if(far){
  ok(S.A*w<32n*S.s*S.s*B&&out.some(q=>q.common&&q.score>0n),"essential far aspect outside true circle, with real original score",S,out);
 }
 return {R,s,T,far,out};
}
const R=10,s=343,raw=(39n*343n-77n)/4n,S=ascii(R,s,19,0,-1);
ok(raw<S.A&&4n*raw===39n*343n-77n,"true extra R10 raw-label maximum",S,raw);
console.log(how([[10,343,0,false],[16,297,0,false],[22,299,10,false],[2038,523,0,true]].map(x=>actual(...x))));
