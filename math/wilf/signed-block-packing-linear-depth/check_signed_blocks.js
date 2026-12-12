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

const db=new Map();
function audit(m,a,M0){
 const id0=m+":"+a.join(",");if(!db.has(id0))db.set(id0,apery(m,a));
 const D=db.get(id0),d=a.length,H=Math.max(...D.map(x=>x[0])),L=Math.floor(Math.min(...a)/m);
 const w=x=>x.reduce((s,v,i)=>s+v*a[i],0),t=U=>Math.floor((H-U)/m),good=x=>key(x)===key(D[mod(w(x),m)][1]);
 const shift=(x,i,k)=>x.map((j,l)=>i===l?j+k:j);
 let psiN=0;
 for(let v=0;v<m;v++)for(let i=0;i<d;i++)if(!good(shift(D[v][1],i,1)))psiN+=(D[v][1][i]+1)*t(D[v][0]);
 const kk=a.map(x=>M0<0?1:Math.floor(M0/x)),grp=a.map((x,i)=>M0<0?0:Math.floor(4*(M0-kk[i]*x)/(L*m)));
 const f=new Map(),groups=new Map();
 for(let v=0;v<m;v++)for(let i=0;i<d;i++)if(kk[i]>0&&kk[i]<=D[v][1][i]&&D[v][1][i]<2*kk[i]){
  const g=mod(v-2*kk[i]*a[i],m),h=grp[i]+":"+g;
  if(!f.has(h))f.set(h,[]); f.get(h).push([v,i,D[v][1]]);groups.set(grp[i],(groups.get(grp[i])??0)+1);
 }
 const used=new Set(),depth=M0<0?L:Math.floor(3*L/4),counts=new Map();let hits=0,mixed=0;
 for(const z of f.values())for(let p=0;p<z.length;p++)for(let q=p+1;q<z.length;q++){
  let [v,i,x]=z[p],[vp,j,xp]=z[q];
  ck(i!==j,"distinct feature axes");
  let xx=shift(shift(x,i,-kk[i]),j,kk[j]),yy=shift(shift(xp,j,-kk[j]),i,kk[i]);
  ck(key(xx)!==key(yy)&&mod(w(xx)-w(yy),m)===0,"distinct same-residue crossed words");
  ck(!good(xx)||!good(yy),"actual cross residue exclusion");
  if(good(xx)){[v,vp]=[vp,v];[i,j]=[j,i];[x,xp]=[xp,x];}
  let y=shift(x,i,-kk[i]),s=0;ck(good(y),"actual hereditary deletion");
  while(s<kk[j]&&good(shift(y,j,1))){y=shift(y,j,1);s++;}
  ck(s<kk[j]&&s<=y[j]&&t(w(y))>=depth,"first true prefix depth");
  const id=key(y)+":"+j+":"+i+":"+s,by=key(y)+":"+j;
  ck(!used.has(id),"injective blocked path charge");used.add(id);
  counts.set(by,1+(counts.get(by)??0));ck(counts.get(by)<=d*(y[j]+1),"true lambda path capacity");
  hits++;if(kk[i]!==kk[j])mixed++;
 }
 let LHS=0n;for(const n of groups.values())LHS+=BigInt(n)*BigInt(n-m);
 ck(LHS<=2n*BigInt(m)*BigInt(hits),"exact bucket collision Jensen");
 ck(BigInt(hits)*BigInt(depth)<=BigInt(d)*BigInt(psiN),"literal true marked charge");
 return {hits,mixed,psiN,H,kk,groups:[...groups.values()]};
}
const tests=[[20,[23,27,29,32,35,36]],[13,[22,23,25]],[27,[28,38,39]],[45,[52,54,57,67]],
 [32,[39,41,42,45]],[108,[137,142,143,145]],[43,[56,167,170,216]],
 [63,[127,196]],[64,[1025,1028,1040]],[216,[2161,2166,2196]],[625,[6251,6255,6275,6375]]];
const mixed0=audit(63,[127,196],392);
ck(mixed0.mixed>0,"actual mixed-length marked crossing");
let all=0,mix=0,exam=0;
for(const [m,a] of tests){const t=audit(m,a,-1);all+=t.hits;exam++;
 const hi=Math.min(18*Math.min(...a),a.reduce((x,y)=>x+y,0)*2);
 const seen=new Set(),L=Math.floor(Math.min(...a)/m);
 for(let T=Math.min(...a);T<=hi;T++){
  const k=a.map(x=>Math.floor(T/x)),g=a.map((x,i)=>Math.floor(4*(T-k[i]*x)/(L*m))),id=k+":"+g;
  if(seen.has(id))continue;seen.add(id);
  const t=audit(m,a,T);all+=t.hits;mix+=t.mixed;exam++;
 }
}

// Exact decimal/rational arithmetic for the displayed bounds.
const n=x=>{const [a,b=""]=String(x).split(".");return[BigInt(a+b),10n**BigInt(b.length)];};
const M=(x,y)=>[x[0]*y[0],x[1]*y[1]], D=(x,y)=>[x[0]*y[1],x[1]*y[0]];
const A=(x,y)=>[x[0]*y[1]+y[0]*x[1],x[1]*y[1]], S=(x,y)=>[x[0]*y[1]-y[0]*x[1],x[1]*y[1]];
const lt=(x,y)=>x[0]*y[1]<y[0]*x[1], p=(...xs)=>xs.map(n).reduce(M,n(1));
function expInterval(a,b){
  a=BigInt(a);b=BigInt(b);const T=10n**18n,N=52n,ceil=(u,v)=>(u+v-1n)/v;
  let tl=T,tu=T,sl=T,su=T;
  for(let j=1n;j<=N;j++){tl=tl*a/(b*j);tu=ceil(tu*a,b*j);sl+=tl;su+=tu;}
  const nx=ceil(tu*a,b*(N+1n));
  su+=ceil(nx*b*(N+2n),b*(N+2n)-a);
  return {sl,su,T};
}
function expLower(a,b,y){const x=expInterval(a,b);return lt(n(y),[x.sl,x.T]);}
function expUpper(a,b,y){const x=expInterval(a,b);return lt([x.su,x.T],n(y));}
function negExpLower(a,b,y){const x=expInterval(a,b);return lt(n(y),[x.T,x.su]);}
function negExpUpper(a,b,y){const x=expInterval(a,b);return lt([x.T,x.sl],n(y));}
ck(lt(D(n("1.0000001"),n(".94999")),n("1.053")),"analytic endpoint K");
ck(lt(D(n("1.053"),n(".95")),n("1.109")),"analytic kernel aspect");
ck(lt(n(".77"),D(p(".95",".90"),p("1.053","1.053"))),"analytic singleton expectation");
ck(lt(n(".19"),S(D(n(".77"),n(4)),D(n("4.436"),n(94900)))),"analytic small-aspect singleton");
ck(lt(n(2),p(".949",100,".19",".18")),"analytic small-aspect contradiction");
ck(lt(n(".123"),S(D(p(".77",4),n(25)),D(p("1.109",5),n(94900)))),"analytic moderate singleton");
ck(lt(n(1),p(94900,".123",".070")),"analytic moderate contradiction");
ck(negExpLower(15,14,".342")&&negExpUpper(5,7,".49"),"analytic comparison integral exponentials");
const mid=D(p(".79",".854",".70",".342",".51",4),n(5));
ck(lt(n(".064"),S(mid,D(p("1.109",33),n(94900)))),"analytic middle block mass");
ck(lt(n(1),p(".999",94900,".064",".011")),"analytic middle contradiction");
ck(negExpLower(1278,1000,".278")&&negExpLower(1562,1000,".209")&&negExpLower(1846,1000,".157"),"analytic high band exponentials");
const high=D(p(".979",".738",".854",".644",".25",".668",32),n(33));
ck(lt(n(".0635"),S(high,D(n("34.25"),n(94900)))),"analytic high block mass");
ck(lt(n(1),p(".019",94900,".0635",".0108")),"analytic high contradiction");
let cells=0;
for(let a=293n;a<1112n;a++){
 const b=a+1n,lo=expInterval(1330n,a-144n),up=expInterval(770n,a-144n);
 const left=[800n*(a-144n)*lo.T*(lo.sl-up.su),1000n*(b+16n)*up.su*lo.sl];
 const right=[165n*(b-293n),1000000n];
 ck(lt(right,left),"companion rigorous linear minorant cell "+a);
 cells++;
}
ck(lt(n(".114"),S(p(".979",".165",".707"),D(n("36.8"),n(899000)))),"companion actual same bin expectation");
ck(lt(n(1),p(".019",899000,".114",".0028")),"companion high-aspect contradiction");
const a0=apery(45,[52,54,57,67]),key0=x=>a0.some(([,y])=>key(x)===key(y));
ck(audit(45,[52,54,57,67],-1).psiN===86&&86*2<45*4,"strict true mark control");
ck(key0([2,1,1,0])&&key0([0,1,2,1])&&!key0([0,1,3,0])&&!key0([2,1,0,1]),"both unshortened crosses absent");
ck(!key0([2,0,0,1])&&key0([0,0,3,0]),"proper join reduces degree and one cross survives");
console.log("Exact numerical checks passed, including "+cells+" companion interval cells.");
console.log(exam+" actual tile/block configurations; "+all+" charged collisions, including "+mix+" with different block lengths.");
