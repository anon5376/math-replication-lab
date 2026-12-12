
const F=require("./physical-core.js"),pos=(x,m)=>(x%m+m)%m,fl=(x,y)=>x>=0n?x/y:(x-y+1n)/y;
const groups=[[[0n,0n],[1n,1n],[2n,2n]],[[0n,0n],[1n,1n],[1n,2n]],[[0n,0n],[0n,1n],[1n,2n]]],phase=[1n,4n,7n],weight=[2n,3n,3n];
function fixed(S){
 const {A,R,s,B,u,x,a,m}=S,da=2n*A,arr=[];
 for(let g=0;g<3;g++){
  const starts=groups[g].flatMap(([l,d])=>[0n,1n].flatMap(i=>[0n,1n,2n,3n].map(k=>{
   const L=l+k,F=i*u-d*x;return {L,F,r:pos(L*a+F,A)};
  })));
  const rail=[];
  for(let r=0n;r<A;r++){
   const cand=new Map();
   const add=(c,d)=>{const v=cand.get(c);if(v===undefined||d<v)cand.set(c,d);};
   for(const {L,F,r:t}of starts){
    const v=pos(r-t,A),p=v/s,b=v%s;
    add(L,F+v*B);
    const Z=s<19n?[1n]:[1n,(s-b+18n)/19n];
    for(const z of Z){
     const N=R*z-p-(b+19n*z)/s,u=(b+19n*z)%s;
     Ftmp(N>0n&&v+N*s-z*A===u,"literal affine word for fixed residue",R,s,g,r,L,F,z,N,u);
     add(L+4n*N,F+u*B);
    }
   }
   rail.push([...cand.entries()]);
  }
  arr.push(rail);
 }
 function at(g,r,j){
  let av=null,q0=null;
  for(const [L,d]of arr[g][r]){const c=L*da,u=L*a+d,v=c*BigInt(j)+u;
   if(av===null||v<av){av=v;q0={c,u,v};}}
  return q0;
 }
 const H=(g,r,j)=>phase[g]*(a+da*BigInt(j))+8n*at(g,r,j).v;
 function end(j){
  let gc=7n*A*da,gu=7n*A*a-A*(m-1n),high=null,where=null;
  for(let g=0;g<3;g++)for(let r=0;r<Number(A);r++){
   const z=at(g,r,j),h=phase[g]*(a+da*BigInt(j))+8n*z.v;
   gc+=2n*weight[g]*z.c;gu+=2n*weight[g]*z.u;
   if(high===null||h>high){high=h;where=[g,r];}
  }
  const Gnum=gc*BigInt(j)+gu;F.ok(Gnum%(2n*A)===0n,"true endpoint genus integrality",S,j,Gnum);
  return {j,C:high-m+1n,g:Gnum/(2n*A),gc,gu,where};
 }
 function span(l,r,X,Y,target){
  const width=BigInt(r-l),[group,i]=target,H0=H(group,i,l),H1=H(group,i,r);
  const V=j=>{const t=BigInt(j),a=2n*A;
   const p=X.gc*t+X.gu,q=Y.gc*t+Y.gu;
   return 4n*a*(H0*(BigInt(r)-t)+H1*(t-BigInt(l))+width*(1n-m))-5n*width*(p<q?p:q);
  };
  const Q=[];
  if(X.gc!==Y.gc){
   let d=X.gc-Y.gc,n=Y.gu-X.gu;if(d<0n){d=-d;n=-n;}
   const k=Number(fl(n,d));Q.push(k,k+1);
  }
  const cut=[...new Set([l,r,...Q.filter(t=>l<=t&&t<=r)])].sort((a,b)=>a-b);
  let low=null,at=null;
  for(const j of cut){const q=V(j);if(low===null||q<low){low=q;at=j;}}
  return {target,low,den:width*2n*A,at,cut};
 }
 return {end,span};
}
function Ftmp(x,...z){F.ok(x,...z);}
const rows=[];
for(const [R,s]of [[4,21],[4,29],[10,7],[10,15],[10,23],[16,9],[22,11],[46,19],[64,17]]){
 const S=F.ascii(R,s,19,0,-1),f=fixed(S),h=Number(4n*S.x)-1,U=f.end(0),V=f.end(h),cross=4n*U.C-5n*V.g,
  attempts=[f.span(0,h,U,V,U.where),f.span(0,h,U,V,V.where)];
 for(const J of [U,V]){
  const T=F.ascii(R,s,19,2*J.j,-1),W=F.actualW(F.toN(T));
  F.ok(BigInt(W.F+1)===J.C&&BigInt(W.g)===J.g,"independent raw original endpoint",R,s,J,W);
 }
 rows.push({R,s,lo:0,hi:2*h,cross,attempts});
}
F.ok(rows.some(o=>o.cross<0n&&o.attempts.some(p=>p.low>0n)),"actual affine candidate should rescue a true cross failure",rows);
console.log(F.how(rows));
