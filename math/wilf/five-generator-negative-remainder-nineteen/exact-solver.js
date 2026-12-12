const {frontier:rawZ,widthCap}=require('./frontier-lib.js'),PC=require('./price-cells.js'),F=require('./physical-core.js'),V=F,PO=F.pure;
function checkAspect(R,Z,F,V,loWidth=1,hiWidth=widthCap(R)){
 let widthRows=0,leftwidths=0,prices=0,routePrices=0,exactPrices=0,one=0,two=0,probes=0,exacts=0,pureExacts=0,minimum=null,where=null,arith=null;
 for(let s=(7*(R-1))%8;s<=hiWidth;s+=8)if(s>=loWidth&&(R-1)*s>=39){
  widthRows++;const L=Z(R,s);if(!L.left)continue;
  leftwidths++;const S=F.ascii(R,s,19,0,-1),G=F.prepare(S),D=new Map(),E=new Map();
  function route(j){
   if(!D.has(j)){const a=F.ascii(R,s,19,2*j,-1);D.set(j,G(a));probes++;}
   return D.get(j);
  }
  let X=null,numeric=true;
  function exact(j){
   if(!E.has(j)){
    const ss=F.ascii(R,s,19,2*j,-1);
    if(8n*ss.w>=ss.A*ss.B){const W=PO(ss);if(W.dom){
     const D={F:W.C-1n,g:W.g,W:4n*W.C-5n*W.g};E.set(j,D);exacts++;pureExacts++;return D;
    }}
    if(X===null){
     const M=F.ascii(R,s,19,2*(L.ranges.at(-1)[1]-1),-1),tiny=s<19;
     const rays=BigInt(R)*(tiny?1n:(M.s+18n)/19n)+1n,cap=rays*M.w+(M.s+1n)*M.B+5n*M.a+M.u;
     X=V.originalFast(V.sn(S),s>=19*R);
     F.ok(Number.isInteger(X.maxSpan)&&X.maxSpan>=1,"literal strip length",R,s,X.maxSpan);
     const sum=BigInt(X.maxSpan)*(M.A*M.B+M.x);
     numeric=4n*cap<2n**53n&&sum<599n*10n**13n;
     if(!numeric)X=S=>{
      if(tiny){const H=F.actualW(F.toN(S));return {F:BigInt(H.F),g:BigInt(H.g),W:BigInt(H.W)};}
      const H=F.corridor(S);return {F:H.C-1n,g:H.g,W:H.W};
     };
     arith={cap:arith===null?cap:cap>arith.cap?cap:arith.cap,sum:arith===null?sum:sum>arith.sum?sum:arith.sum,numericFallback:(arith?.numericFallback??0)+Number(numeric),bigIntFallback:(arith?.bigIntFallback??0)+Number(!numeric)};
    }
    const S0=F.ascii(R,s,19,2*j,-1);E.set(j,X(numeric?V.sn(S0):S0));exacts++;
    const y=E.get(j);if(R>=10){const d=route(j);F.ok(d.c<=(BigInt(y.F)+1n)&&d.g>=y.g,"route and exact physical order at fallback",R,s,j,d,y);}
   }
   return E.get(j);
  }
  const stack=L.ranges.map(([l,h])=>[l,h-1]);let win=0;
  while(stack.length){
   const [l,h]=stack.pop();let b=-1n,mode=0;
   if(R>=10){const lo=route(l),hi=route(h);b=4n*lo.c-5n*hi.g;}
   if(b<=0n){
    const A=exact(l),B=exact(h);b=4n*(BigInt(A.F)+1n)-5n*B.g;mode=1;
   }
   if(b>0n){
    win+=h-l+1;
    if(mode){exactPrices+=h-l+1;two++;}else{routePrices+=h-l+1;one++;}
    if(minimum===null||b<minimum){minimum=b;where=[R,s,2*l,2*h,mode];}
   }else{
    F.ok(l<h,"real remaining singleton must be strictly positive",R,s,l,h,E.get(l));const u=(l+h)>>1;stack.push([l,u],[u+1,h]);
   }
  }
  F.ok(win===L.left,"exact interval union on physical row",R,s,win,L.left);prices+=win;
 }
 F.ok(prices===routePrices+exactPrices,"disjoint certification modes",R,prices,routePrices,exactPrices);
 let audit=null;
 if(where){
  const [r,s,l,h,mode]=where,C=F.ascii(r,s,19,l,-1),G=F.ascii(r,s,19,h,-1),literal=C.m<=150000n;
  function check(S){
   if(literal||S.s<19n){const M=F.actualW(F.toN(S)); return {C:BigInt(M.F+1),g:BigInt(M.g),W:BigInt(M.W)};}
   return F.corridor(S);
  }
  const X=check(C),Y=check(G),j=4n*X.C-5n*Y.g;
  F.ok(mode?j===minimum:j>=minimum,"independent verified actual cross endpoint",where,X,Y,minimum);
  audit={literal,C:X.C,g:Y.g,cross:j};
 }
 return {R,widthRows,leftwidths,prices,routePrices,exactPrices,routeIntervals:one,exactIntervals:two,routeEvaluations:probes,exactEvaluations:exacts,pureExacts,minimum,where,arith,audit};
}



let lastR=null,mod0=null;
function tightened(R,s){
 const raw=rawZ(R,s);if(!raw.left||s<(R===10?235:232))return raw;
 if(lastR!==R){mod0=PC.actualModels(R);lastR=R;}
 const C=PC.eligible(R,s,raw.ranges,mod0),ans=[];
 for(const [l,h]of raw.ranges){
  let t=l;for(const [a,b]of C){
   if(b<=t)continue;if(a>=h)break;
   if(a>t)ans.push([t,Math.min(a,h)]);t=Math.max(t,b);if(t>=h)break;
  }if(t<h)ans.push([t,h]);
 }
 const left=ans.reduce((a,[l,h])=>a+h-l,0),cut=C.reduce((a,[l,h])=>a+h-l,0);
 F.ok(left+cut===raw.left,"literal disjoint e19 physical interval subtraction",R,s,raw,C,ans);
 return {...raw,left,ranges:ans};
}
module.exports={checkAspect:(R,l,h)=>checkAspect(R,tightened,F,V,l,h),how:F.how,tightened};
