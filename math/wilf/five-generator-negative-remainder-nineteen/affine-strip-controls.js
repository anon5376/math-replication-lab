
const F=require("./physical-core.js"),mod=(x,m)=>(x%m+m)%m,ok=F.ok;
const ASet=[[[0,0],[1,1],[2,2]],[[0,0],[1,1],[1,2]],[[0,0],[0,1],[1,2]]];
const pos=(x,m)=>(x%m+m)%m;
function local(S,head){
 const {A,R,s,B,u,x,a}=S,{phase,r}=head;let H=null;
 for(const [l,d]of ASet[phase])for(let i=0n;i<=1n;i++)for(let k=0n;k<=3n;k++){
  const o=(BigInt(l)+k)*a+i*u-BigInt(d)*x,v=pos(BigInt(r)-o,A),p=v/s,t=v%s;
  for(const z of s<19n?[0n,1n]:[0n,1n,(s-t+18n)/19n]){
   const N=z===0n?0n:R*z-p-(t+19n*z)/s,b=z===0n?v:(t+19n*z)%s;
   ok(v+N*s-z*A===b,"actual physical chosen residue word",S,head,v,N,b);
   const y=o+N*S.w+b*B;if(H===null||y<H)H=y;
  }
 }
 return [1n,4n,7n][phase]*a+8n*H;
}
function chord(S,T,X,Y,h){
 const A=S.A,m=S.m,d=T.a-S.a,HL=local(S,h),HU=local(T,h);
 const eval0=j=>{const z=BigInt(j),a=Y.a0+Y.da*z,F0=X.slope*a+X.inter,F1=Y.slope*a+Y.inter,
       h0=HL*(BigInt(Y.j)-z)+HU*(z-BigInt(X.j));
  return 8n*A*(h0+BigInt(Y.j-X.j)*(1n-m))-5n*BigInt(Y.j-X.j)*(F0<F1?F0:F1);
 };
 const ints=[X.j,Y.j];if(X.slope!==Y.slope){
  let q=(X.slope-Y.slope)*Y.da,k=(Y.inter-X.inter)+(Y.slope-X.slope)*Y.a0;if(q<0n){q=-q;k=-k;}const v=Number(k>=0n?k/q:(k-q+1n)/q);
  if(X.j<=v&&v<=Y.j)ints.push(v);if(X.j<=v+1&&v+1<=Y.j)ints.push(v+1);
 }
 const low=ints.map(eval0).reduce((a,b)=>a<b?a:b);
 return {low,den:2n*A*BigInt(Y.j-X.j),head:h,ints};
}
function prepareTangent(S0,rStride){
 const {A,R,s,a,u,x,B}=S0,C=[];
 function prune(a){a.sort((x,y)=>x[0]-y[0]||x[1]-y[1]);const z=[];let v=Infinity;for(const [k,b] of a)if(b<v){v=b;z.push(k,b);}return z;}
 function make(O,l,d,t,stride){
  const U=[],V=[];
  for(const {g,b,o} of O){
   const r=stride?l:l*s+t,v=mod(r-o,A),p=Math.floor(v/s),q=v%s,e=Math.floor((q+19)/s),n1=R-p-e,b1=(q+19)%s,z=s<19?1:Math.ceil((s-q)/19),n2=R*z-p-Math.floor((q+19*z)/s),b2=(q+19*z)%s;
   U.push([g,b+v*B]);
   if(stride){U.push([g+4*n1,b+b1*B]);V.push([g+4*n2,b+b2*B]);}
   else if(s<19){V.push([g+4*n1,b+b1*B]);}else V.push([g+4*n1,b+b1*B],[g+4*n2,b+b2*B]);
  }
  return {U:prune(U),V:prune(V),d,l,t};
 }
 for(let i=0;i<3;i++){
  const O=ASet[i].flatMap(([L,X])=>[0,1].flatMap(j=>[0,1,2,3].map(k=>{const g=L+k,b=j*u-X*x;return {g,b,o:mod(g*a+b,A)};}))),V=[];
  if(rStride){
   const cuts=[...new Set([0,A,...O.flatMap(z=>Array.from({length:Math.floor((A-1)/s)+1},(_,j)=>[j*s,j*s+s-19]).flat().filter(x=>x<A).map(x=>mod(z.o+x,A)))])].sort((a,b)=>a-b);
   for(let z=0;z+1<cuts.length;z++)for(let f=0;f<19;f++){const l=cuts[z]+f,h=cuts[z+1]-1;if(l<=h)V.push(make(O,l,Math.floor((h-l)/19),0,true));}
  }else{
   for(let t=0;t<s;t++){
    const n=Math.max(0,Math.floor((A-1-t)/s)+1),cuts=[...new Set([0,n,...O.map(v=>Math.min(n,Math.max(0,Math.ceil((v.o-t)/s))))])].sort((a,b)=>a-b);
    for(let z=0;z+1<cuts.length;z++)V.push(make(O,cuts[z],cuts[z+1]-cuts[z]-1,t,false));
   }
  }
  C.push(V);
 }
 const fun=function(S){
  const up=(rStride?19:s)*B,dn=-(rStride?R:1)*S.w,D=up-dn;
  const add=(n,a,b)=>n%2===0?n/2*(a+b):n*((a+b)/2);
  const W=C.map(row=>{
   let big=0n,small=0,H=-Infinity,Wh=null,SP=0n;
   function put(t){if(small+t>3000000000000000){big+=BigInt(small);small=0;}small+=t;}
   for(const {U,V,d,l,t} of row){
    let u=Infinity,v=Infinity,uc=0,vc=0;
    for(let i=0;i<U.length;i+=2){const q=U[i]*S.a+U[i+1];if(q<u){u=q;uc=U[i];}}
    for(let i=0;i<V.length;i+=2){const q=V[i]*S.a+V[i+1];if(q<v){v=q;vc=V[i];}}
    const s0=v-u,k=Math.min(d,Math.max(-1,(s0-mod(s0,D))/D)),p=k+1;
    if(k>=0){const x=u+k*up;put(add(k+1,u,x));SP+=BigInt(k+1)*BigInt(uc);
      if(x>H){H=x;Wh=rStride?l+19*k:(l+k)*s+t;}}
    if(p<=d){const x=v+p*dn,n=d-p+1;
      put(add(n,x,v+d*dn));SP+=BigInt(n)*BigInt(vc)-4n*BigInt(rStride?R:1)*BigInt(add(n,p,d));
      if(x>H){H=x;Wh=rStride?l+19*p:(l+p)*s+t;}}
   }return {H,Wh,SP,SUM:big+BigInt(small)};
  });
  const H=Math.max(...W.map((x,i)=>[1,4,7][i]*S.a+8*x.H)),F=H-S.m,G=7n*BigInt(S.a)*BigInt(A)+2n*(2n*W[0].SUM+3n*W[1].SUM+3n*W[2].SUM)-BigInt(S.m-1)*BigInt(A),dd=2n*BigInt(A);
  ok(G%dd===0n&&Number.isSafeInteger(F),"exact original genus",S,F,G.toString());
  const g=G/dd,k=W.findIndex((x,i)=>[1,4,7][i]*S.a+8*x.H===H),
      slope=7n*BigInt(A)+2n*(2n*W[0].SP+3n*W[1].SP+3n*W[2].SP);
    return {F,g,W:4n*BigInt(F+1)-5n*g,head:{phase:k,r:W[k].Wh},slope,inter:G-slope*BigInt(S.a)};
 }; fun.maxSpan=C.reduce((a,z)=>z.reduce((b,q)=>Math.max(b,q.d+1),a),0);return fun;
}



const results=[];
for(const [R,s,l,h]of [[10,7,0,11],[16,9,0,35],[64,17,0,347],[4,805,0,140],[10,151,0,150],[34,303,0,150],[64,1193,0,200],[46,971,0,150]]){
 const S=F.ascii(R,s,19,0,-1),X=F.ascii(R,s,19,2*l,-1),Y=F.ascii(R,s,19,2*h,-1);
 const exact=F.originalFast(F.sn(S),s>=19*R),tan=prepareTangent(F.sn(S),s>=19*R),a=tan(F.sn(X)),b=tan(F.sn(Y));
 for(const [J,j]of [[a,l],[b,h]]){
  const T=F.ascii(R,s,19,2*j,-1),Z=F.actualW(F.toN(T));ok(Z.F===J.F&&BigInt(Z.W)===J.W&&local(T,J.head)===BigInt(J.F)+T.m,"raw original endpoint and actual strip head label",R,s,j,J,Z);
 }
 for(let i=0;i<=14;i++){const t=l+Math.floor((h-l)*i/14),S0=F.ascii(R,s,19,2*t,-1),E=exact(F.sn(S0));
  ok(2n*S.A*E.g<=a.slope*S0.a+a.inter&&2n*S.A*E.g<=b.slope*S0.a+b.inter,"exact source g dominates neither supporting word census",R,s,t,E,a,b);
 }
 for(const x of [a,b]){x.a0=S.a;x.da=2n*S.A;}a.j=l;b.j=h;
 const p=[chord(X,Y,a,b,a.head),chord(X,Y,a,b,b.head)],cross=4n*BigInt(a.F+1)-5n*b.g;
 results.push({R,s,T:[2*l,2*h],cross,p});
}
console.log(F.how(results));
