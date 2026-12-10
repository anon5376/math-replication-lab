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


function audit(m,a,B0,M0){
 const d=a.length,D=apery(m,a),H=Math.max(...D.map(x=>x[0])),L=Math.floor(Math.min(...a)/m);
 const w=x=>x.reduce((s,v,i)=>s+v*a[i],0),
 good=x=>key(x)===key(D[mod(w(x),m)][1]),t=x=>Math.floor((H-w(x))/m);
 const eps=Math.floor(995*L*m/1000),depth=Math.floor((L*m-eps)/m);
 const bin=Array.from({length:m},()=>[]),acts=[];
 let psi=0;for(const [_,x] of D)for(let i=0;i<d;i++){
  const y=x.slice();y[i]++;
  if(!good(y))psi+=(x[i]+1)*t(x);
 }
 for(let j=0;j<d;j++)for(let i=-1;i<j;i++){
  const v=Array(d).fill(0);if(i>=0)v[i]=Math.floor(B0/(2*a[i]));
  v[j]=Math.floor((M0-w(v))/a[j]);
  if(v[j]<1||i>=0&&v[i]<1||M0-w(v)>eps)continue;acts.push(v);
 }
 for(const [_,x] of D)for(let q=0;q<acts.length;q++){
  const v=acts[q];if(v.some((u,j)=>u>0&&(x[j]<u||x[j]>=2*u)))continue;
  const zz=x.map((u,j)=>u-2*v[j]);bin[mod(w(zz),m)].push({x,v,q});
 }
 const used=new Set(), counts=new Map();let hits=0,mixed=0;
 for(const b of bin)for(let i=0;i<b.length;i++)for(let j=i+1;j<b.length;j++){
  let P=b[i],Q=b[j],x=plus(minus(P.x,P.v),Q.v),y=plus(minus(Q.x,Q.v),P.v);
  ck(key(x)!==key(y)&&mod(w(x)-w(y),m)===0,"true multi-type crosses");
  ck(!good(x)||!good(y),"true residue excludes one cross");
  if(good(x)){[P,Q]=[Q,P];}
  let Y=minus(P.x,P.v),rec=null;ck(good(Y),"true multiaxis deletion");
  for(let j=0;j<d&&!rec;j++)for(let s=0;s<Q.v[j];s++){
   const yy=Y.slice();yy[j]++;
   if(!good(yy)){rec=[j,s,Y.slice()];break;}
   Y=yy;
  }
  ck(rec!==null,"first true bad birth exists");
  const [j0,s0,Y0]=rec, id=key(Y0)+":"+P.q+":"+Q.q+":"+j0+":"+s0,by=key(Y0)+":"+j0;
  ck(!used.has(id)&&s0<=Y0[j0]&&t(Y0)>=depth,"injective real blocked incidence");
  used.add(id);counts.set(by,1+(counts.get(by)??0));
  ck(counts.get(by)<=acts.length**2*(1+Y0[j0]),"local lambda multiplicity");
  hits++;if(rank(P.v)>0&&P.v.filter(x=>x>0).length!==Q.v.filter(x=>x>0).length)mixed++;
 }
 const N=bin.reduce((s,a)=>s+a.length,0);
 ck(BigInt(N)*BigInt(N-m)<=2n*BigInt(m)*BigInt(hits),"Jensen total signed occupancy");
 ck(BigInt(hits)*BigInt(depth)<=BigInt(acts.length**2)*BigInt(psi),"actual marked capacity");
 return {hits,mixed,actions:acts.length};
}
const n=x=>{const[a,b=""]=String(x).split(".");return[BigInt(a+b),10n**BigInt(b.length)];};
const A=(x,y)=>[x[0]*y[1]+y[0]*x[1],x[1]*y[1]],S=(x,y)=>[x[0]*y[1]-y[0]*x[1],x[1]*y[1]],M=(x,y)=>[x[0]*y[0],x[1]*y[1]],Dq=(x,y)=>[x[0]*y[1],x[1]*y[0]];
const lt=(x,y)=>x[0]*y[1]<y[0]*x[1],pow=(x,k)=>[x[0]**BigInt(k),x[1]**BigInt(k)],o=n(1);
for(let d=4;d<=19;d++){
 const dd=n(d),p=S(pow(S(o,Dq(n(".692"),dd)),d),pow(S(o,Dq(n("1.344"),dd)),d));
 ck(lt(n(d===4?".273":".245"),p),"exact uniform cap single-band lower");
}
const p1=S(pow(n(".7283"),3),pow(n(".462"),3));
const p2=A(S(pow(n(".728"),3),M(n(2),pow(n(".5958"),3))),pow(n(".4604"),3));
ck(lt(n("1.0443"),M(n(3),A(p1,p2))),"six-action comparison expectation");
const err=A(M(n(4452),Dq(n("1.0001"),n(7490000))),M(n(4452),Dq(n("1.0003"),n(7490000))));
ck(lt(n("1.04"),S(M(n(3),A(p1,p2)),err)),"six-action real expectation");
ck(lt(M(n(36),n("1.5")),M(M(n(".5"),M(n("1.04"),n(".04"))),M(n(".004"),n(7490000)))),"e4 contradiction");
let totals=[0,0,0];
for(const [m,a] of [[45,[52,54,57,67]],[63,[127,196]],[64,[1025,1028,1040]],[216,[2161,2166,2196]],[343,[3431,3437,3479]]]){
 const base=Math.min(...a)*2,L=Math.floor(Math.min(...a)/m);
 for(const B0 of [base,base+Math.floor(base/3),2*base,3*base]){
  for(const z of [0,Math.floor(L*m/4),Math.floor(L*m/2),L*m-1]){
   const x=audit(m,a,B0,B0+z);totals[0]++;totals[1]+=x.hits;totals[2]+=x.mixed;
  }
 }
}
ck(totals[2]>0,"genuine collision between distinct support types");
console.log("Exact cap band and six-action bounds passed; actual configurations/collisions/mixed supports "+totals.join("/"));

