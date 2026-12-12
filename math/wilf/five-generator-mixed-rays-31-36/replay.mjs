// Exact all-height check for mixed physical ratios 1:2, m=31..36.

function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function mod(a,m){return (a%m+m)%m;}
function sorted(A){return A.slice().sort((a,b)=>a-b);}
function norm(m,A){return A.map(a=>Math.max(m+1,a));}
function rng(seed){let s=seed>>>0;return n=>{if(n<=0)throw Error('rng');s^=s<<13;s^=s>>>17;s^=s<<5;return (s>>>0)%n;};}
function dijkstra(m,A){
 const w=new Float64Array(m);w.fill(Infinity);w[0]=0;
 const V=[0],R=[0], rs=A.map(a=>a%m);let count=0;
 function insert(v,r){let p=V.length;V.push(v);R.push(r);while(p){const j=(p-1)>>1;if(V[j]<=v)break;V[p]=V[j];R[p]=R[j];p=j;}V[p]=v;R[p]=r;}
 while(V.length){
  const v=V[0],r=R[0],b=V.pop(),s=R.pop();
  if(V.length){let j=0;while(2*j+1<V.length){let n=2*j+1;if(n+1<V.length&&V[n+1]<V[n])n++;if(V[n]>=b)break;V[j]=V[n];R[j]=R[n];j=n;}V[j]=b;R[j]=s;}
  if(w[r]!==v)continue;count++;
  for(let j=0;j<A.length;j++){let u=r+rs[j];if(u>=m)u-=m;let z=v+A[j];if(z<w[u]){w[u]=z;insert(z,u);}}
 }
 return {w,count};
}
function statsFrom(m,A,w){
 const rs=A.map(a=>a%m);
 if(rs.includes(0)||new Set(rs).size!==A.length||A.some(a=>!Number.isSafeInteger(a)||a<=m))return null;
 for(let i=0;i<A.length;i++){
  if(w[rs[i]]!==A[i])return null;
  for(let j=0;j<A.length;j++)if(i!==j&&w[mod(rs[i]-rs[j],m)]+A[j]===A[i])return null;
 }
 let C=0,S=0,g=0,rC=0,type=0;for(let r=0;r<m;r++){
  const z=w[r];if(!Number.isSafeInteger(z)||z%m!==r)throw Error('distance');
  S+=z;g+=(z-r)/m;if(z>C){C=z;rC=r;}
  let able=true;for(let p=0;p<A.length;p++)if(z+A[p]===w[(r+rs[p])%m]){able=false;break;}if(able)type++;
 }
 const c=C-m+1,n=c-g,W=5*n-c;
 if(W*m!==4*m*C-5*S-3*m*(m-1)/2)throw Error('Wilf identity');
 return {m,A,C,c,g,n,W,type,rC,e:A.length+1,ratio:W/c,depth:c/m,apSum:S};
}
function profile(m,A){
 if(m<5||A.length!==4)return null;A=sorted(A);
 const rs=A.map(a=>a%m);
 if(rs.includes(0)||new Set(rs).size!==4||A[0]<=m||A.reduce(gcd,m)!==1)return null;
 return statsFrom(m,A,dijkstra(m,A).w);
}
function inScope(z){return z&&z.m>=31&&z.c>4*z.m&&z.g>(z.c%z.m===0?120:100)&&z.C<1250*z.m;}
function direct(z,includeWords=false){
 const gens=[z.m,...z.A], mk=z.c+z.m-1,m=z.m;
 if(mk>20000000)throw Error('direct cutoff');
 const ok=new Uint8Array(mk+1);ok[0]=1;
 for(let i=1;i<=mk;i++)for(let j=0;j<gens.length;j++)if(i>=gens[j]&&ok[i-gens[j]]){ok[i]=1;break;}
 if(ok[z.c-1])throw Error('true gap earlier');
 for(let i=z.c;i<=mk;i++)if(!ok[i])throw Error('conductor window');
 let n=0;for(let i=0;i<z.c;i++)n+=ok[i];
 const w=Array(m).fill(-1);for(let i=0;i<=mk;i++)if(ok[i]&&w[i%m]===-1)w[i%m]=i;
 if(w.includes(-1)||n!==z.n||5*n-z.c!==z.W||z.c-n!==z.g||Math.max(...w)!==z.C)throw Error('direct count');
 for(let i=1;i<gens.length;i++){
  const a=gens[i],v=new Uint8Array(a+1);v[0]=1;
  for(let t=1;t<=a;t++)for(let j=0;j<i;j++)if(t>=gens[j]&&v[t-gens[j]]){v[t]=1;break;}
  if(v[a])throw Error('direct primitive');
 }
 const o={verified:true,apSum:w.reduce((a,b)=>a+b,0),g:z.c-n,c:z.c,n,W:5*n-z.c,conductorWindow:[z.c,mk]};
 if(includeWords){
  const ws=Array.from(w), ord=Array.from({length:m},(_,i)=>i).sort((a,b)=>ws[a]-ws[b]), can=Array(m),pre=Array(m);can[0]=[0,0,0,0];pre[0]=null;
  const cmp=(x,y)=>{for(let i=0;i<x.length;i++)if(x[i]!==y[i])return x[i]-y[i];return 0;};
  for(const r of ord)if(r){for(let j=0;j<4;j++){const q=mod(r-z.A[j],m);if(w[q]+z.A[j]!==w[r])continue;const nw=can[q].slice();nw[j]++;if(!can[r]||cmp(nw,can[r])<0){can[r]=nw;pre[r]=[q,j];}}if(!can[r])throw Error('predecessor');}
  for(let r=0;r<m;r++)for(let j=0;j<4;j++)if(w[(r+z.A[j])%m]>w[r]+z.A[j])throw Error('potential label');
  o.w=ws;o.canonical=can;o.pred=pre;
 }
 return o;
}
function tracker(){
 const seen=new Set(),positive=[],negatives=[],terms={attempts:0,invalid:0,outside:0,effective:0,deep:0,dupe:0};let qsum=0;
 function run(m,A){
  terms.attempts++;A=sorted(A);
  const key=[m,...A].join(','),z=profile(m,A);
  if(!z){terms.invalid++;return null;}
  if(z.W<0){const d=direct(z,true);negatives.push({z,d});}
  if(!inScope(z)){terms.outside++;return z;}
  if(seen.has(key)){terms.dupe++;return z;}seen.add(key);
  positive.push(z);terms.effective++;qsum+=m;if(z.c>8*m)terms.deep++;
  return z;
 }
 function out(max=16){
  const compare=(a,b)=>a.W*b.c-b.W*a.c||a.W-b.W||a.m-b.m;
  const ac=positive.slice().sort(compare), dc=ac.filter(z=>z.c>8*z.m),rs=positive.slice().sort((a,b)=>a.W-b.W||compare(a,b));
  return {terms,qsum,negatives,ratio:ac.slice(0,max),deep:dc.slice(0,max),raw:rs.slice(0,max),bestByM:[...new Set(ac.map(z=>z.m))].map(m=>ac.find(z=>z.m===m)),};
 }
 return {run,out,terms,positive,negatives};
}
function performA0(){
 const R=rng(0x6a09e667),t=tracker();
 // Do not duplicate the root's fixed m, +/-2-digit pilot.
 const bases=[[174,178,189,196,225],[187,189,243,270,306],[546,554,555,556,833],[828,842,843,844,1265],[4092,4237,4240,4239,5470],[4900,5185,5186,5187,5188],[7700,7845,7846,7847,7848],[112,114,119,128,133],[182,184,189,198,203],[126,130,133,142,145]];
 // Third-step baseline: m+b offsets b=145; H=4*(m/3)+14.
 for(const base of bases){
  const [m,...A]=base;t.run(m,A);
  for(let i=0;i<64;i++){
   const q=(R(1)&1)?0:0;  // deterministic seed advancement
   const delta=(i%2===0?1:-1)*(1+R(4)),n=m+delta;
   const aa=A.map((a,j)=>a+Math.round(a*delta/m)+R(21)-10+(i%4===0&&j===3?(R(5)-2)*n:0));
   t.run(n,aa);
  }
 }
 return t.out();
}
function runA1(){
 const R=rng(0x243f6a88),mset=[31,37,43,61,89,127,191,257,389,521,769,1021],t=tracker();
 function initial(m,j){
  let rr=[];while(rr.length<4){const i=1+R(m-1);if(!rr.includes(i))rr.push(i);}
  const unit=j%5;
  if(unit===0)return rr.map(x=>m+x);
  if(unit===1)return rr.map(x=>(1+R(3))*m+x);
  if(unit===2)return rr.map((x,u)=>(u>=2?2+R(6):1)*m+x);
  if(unit===3){const b=Math.floor(m**.25)+1;return [1,b,b*b,b**3].map((a,i)=>m+1+mod(a+R(2*b+1)-b,m-1));}
  return rr.map((x,u)=>(u===3?2+R(11):1)*m+x);
 }
 function objective(m,z){
  if(!z)return 2.3;
  const short=Math.max(0,4*m+1-z.c)/(3*m);
  const gg0=(z.c%m===0?121:101), gg=Math.max(0,gg0-z.g)/(3*m+150);
  return z.ratio+short+gg+(z.C>=1250*m?.4:0);
 }
 function move(m,A,it){
  const O=A.slice();const k=R(4),s=R(2)?1:-1,r=R(16);
  if(r<5)O[k]+=s*(1+R(4));
  else if(r<8)O[k]+=s*(1+R(1+Math.floor(m/10)));
  else if(r<10)O[k]+=s*m;
  else if(r<12) O[k]=m+1+R(m-1)+(R(3)===0?R(7)*m:0);
  else if(r===12){let l=(k+1+R(3))%4;O[l]+=s*(1+R(12));O[k]-=s*(1+R(12));}
  else if(r===13){O[k]=m+1+mod(O[k]-m-1+s*(1+R(Math.max(1,m>>1))),m-1)+m*Math.floor((O[k]-m-1)/m);}
  else if(r===14){let l=(k+1+R(3))%4;O[k]=m+1+mod(O[l]+s*(1+R(12)),m-1);}
  else {for(let j=0;j<4;j++)O[j]+=s*(1+R(3));}
  return norm(m,O);
 }
 for(const m of mset)for(let chain=0;chain<10;chain++){
   let current=initial(m,chain),z=t.run(m,current),ob=objective(m,z),best=current.slice(), B=ob;
   for(let n=0;n<160;n++){
    if(n===75||n===122){current=best.slice();ob=B;}
    const p=move(m,current,n),r=t.run(m,p),oo=objective(m,r);
    if(oo<B){B=oo;best=p.slice();}
    const T=(n<100?.11:.025)*(1-n/175),d=oo-ob;
    if(d<=0||R(1000000)<1000000*Math.exp(-d/T)){current=p;ob=oo;}
    if(t.negatives.length)return t.out();
   }
 }
 return t.out();
}

function envelope(m,B,rho){
 const base=dijkstra(m,B).w, LP=m/gcd(m,rho),hs=[];
 if(base.some(v=>!Number.isFinite(v)))throw Error('three-gen base gcd');
 for(let r=0;r<m;r++){
  const h=[];let at=mod(r-(LP-1)*rho,m);
  for(let j=LP-1;j>=0;j--){
   const a=j*m,b=base[at]+j*rho;
   let first=-Infinity;
   while(h.length){
    const q=h[h.length-1],den=q[0]-a;
    first=Math.floor((b-q[1]+den-1)/den); // first integer when new <= old.
    if(first<=q[2])h.pop();else break;
   }
   if(!h.length)first=-Infinity;
   h.push([a,b,first]);at+=rho;if(at>=m)at-=m;
  }
  hs.push(h);
 }
 return hs;
}
function runE1(a1){
 const chosen=[],keys=new Set(),t=tracker(),stats={slots:0,dead:0,dupe:0,effective:0,deep:0,hullVertices:0,hullSize:0,verifiedCoordinates:0};
 const order=[...a1.bestByM,...a1.deep,...a1.ratio];
 for(const z of order){
  for(const i of [3,2,1,0]){
   let B=z.A.filter((_,k)=>k!==i),rho=z.A[i]%z.m;
   if(B.reduce(gcd,z.m)!==1)continue;
   let key=[z.m,...B,rho].join(',');if(keys.has(key))continue;
   chosen.push({m:z.m,B,rho,seed:[z.m,...z.A]});keys.add(key);break;
  }
  if(chosen.length===24)break;
 }
 const seen=new Set(),verify=[];
 for(const {m,B,rho,seed} of chosen){
  const H=envelope(m,B,rho),ix=new Uint32Array(m);stats.hullSize+=m;
  for(const v of H)stats.hullVertices+=v.length;
  let best=null;
  for(let k=1;k<=80;k++){
   stats.slots++;
   const A=sorted([...B,rho+k*m]),w=new Float64Array(m);
   for(let r=0;r<m;r++){let j=ix[r];while(j+1<H[r].length&&H[r][j+1][2]<=k)j++;ix[r]=j;const [a,b]=H[r][j];w[r]=a*k+b;}
   const zz=statsFrom(m,A,w);
   if(k===1||k===13||k===80){const alt=dijkstra(m,A).w;for(let r=0;r<m;r++)if(w[r]!==alt[r])throw Error('not exact hull');stats.verifiedCoordinates+=m;}
   if(!zz){stats.dead++;continue;}
   if(zz.W<0){const d=direct(zz,true);return {failure:{zz,d},stats,chosen};}
   if(!inScope(zz))continue;
   let key=[m,...A].join(',');
   if(seen.has(key)){stats.dupe++;continue;}seen.add(key);stats.effective++;if(zz.c>8*m)stats.deep++;
   // Tracker invokes independently computed Dijkstra for all surviving exact-hull rows and checks every value.
   const alt=dijkstra(m,A).w;if(w.some((x,r)=>x!==alt[r]))throw Error('survivor hull mismatch');stats.verifiedCoordinates+=m;
   t.run(m,A);
   if(!best||zz.ratio<best.ratio)best=zz;
  }
  if(best){verify.push({seed,best,df:direct(best)});}
 }
 const o=t.out();return {...o,source:stats,chosen,verify};
}
function runA2(){
 const R=rng(0x13198a2e),t=tracker(),extra={holdsDeletion:0,skipsDeletion:0};
 function intact(m,A){for(let i=0;i<4;i++)if(A.filter((_,j)=>i!==j).reduce(gcd,m)!==1)return false;return true;}
 for(let q of [2,3,4,5,6,7])for(let u of [11,17,23,31,43,59,73]){
  const m=q*u;if(m<31)continue;
  const ddom=[-5,-4,-3,-2,-1,1,2,3,4,5].filter(x=>gcd(Math.abs(x),q)===1);
  const rdom=Array.from({length:m-1},(_,i)=>i+1).filter(r=>gcd(r,q)===1);
  function init(){return [1+R(u-1),1+R(u-1),1+R(u-1),R(ddom.length),R(rdom.length),1+R(13)];}
  function make(z){return [m+q*z[0],m+q*z[1],m+q*z[2]+ddom[z[3]],m*z[5]+rdom[z[4]]];}
  function ev(g){let A=make(g);if(!intact(m,A)){extra.skipsDeletion++;return null;}extra.holdsDeletion++;return t.run(m,A);}
  function obj(z){return z?z.ratio+Math.max(0,8*m+1-z.c)/(8*m)+Math.max(0,101-z.g)/(4*m):2.2;}
  let g=init(),B=g.slice(),c=obj(ev(g)),b=c;
  for(let it=0;it<128;it++){
   if(it===66||it===106){g=B.slice();c=b;}
   let h=g.slice(),i=R(6),s=R(2)?1:-1;
   if(i<3)h[i]=R(4)===0?1+R(u-1):1+mod(h[i]-1+s*(1+R(4)),u-1);
   if(i===3)h[i]=R(ddom.length);
   if(i===4)h[i]=R(4)===0?R(rdom.length):mod(h[i]+s*(1+R(13)),rdom.length);
   if(i===5)h[i]=Math.max(1,Math.min(26,h[i]+s*(1+R(4))));
   const d=obj(ev(h)),T=it<75?.095:.025;
   if(d<b){b=d;B=h.slice();}
   if(d<=c||R(1000000)<1000000*Math.exp(-(d-c)/T)){c=d;g=h;}
   if(t.negatives.length)return {...t.out(),extra};
  }
 }
 return {...t.out(),extra};
}
function runA3(){
 const t=tracker();
 for(const [m,...A] of [[31,35,47,60,61],[43,44,64,73,91],[89,121,151,156,612],[257,388,469,511,1866],[187,188,245,269,306]]){
  for(let a=-3;a<=3;a++)for(let b=-3;b<=3;b++)for(let d=-3;d<=3;d++)for(let h=-3;h<=3;h++){
   t.run(m,[A[0]+a,A[1]+b,A[2]+d,A[3]+h]);
   if(t.negatives.length)return t.out();
  }
 }
 return t.out();
}
function runF1(){
 const t=tracker(),frames=[];
 for(let m=31;m<=36;m++){
  const before=t.terms.attempts,ae=t.terms.effective,deep0=t.terms.deep;
  for(let a=1;a<m;a++)for(let b=a+1;b<m;b++)for(let c=b+1;c<m;c++)for(let d=c+1;d<m;d++){
   t.run(m,[m+a,m+b,m+c,m+d]);if(t.negatives.length)return {...t.out(),frames};
  }
  frames.push({m,attempts:t.terms.attempts-before,eligible:t.terms.effective-ae,deep:t.terms.deep-deep0});
 }
 return {...t.out(),frames};
}
function runC1(a1){
 const R=rng(0xa4093822),t=tracker(),M=[47,73,89,109,151,187,223,257,367,509,761],chosen=[];
 function tri(m,i){
  const T=(j,s)=>1+mod(j+s,m-1),U=1+Math.floor(m**(1/3));
  let r; if(i===0)r=[1,2+R(5),5+R(10)];
  else if(i===1)r=[1,T(U,R(5)-2),T(U*U,R(9)-4)];
  else if(i===2)r=[T(Math.floor(m/8),R(13)-6),T(Math.floor(m/3),R(17)-8),T(Math.floor(2*m/3),R(17)-8)];
  else r=Array.from({length:3},()=>1+R(m-1));
  return sorted(r.map((x,j)=>(i>=5&&j===2?2+R(6):i===4?1+R(2):1)*m+x));
 }
 function minimal(m,B,w){
  const r=B.map(a=>a%m);if(r.includes(0)||new Set(r).size!==3||B.reduce(gcd,m)!==1)return false;
  return B.every((a,i)=>w[r[i]]===a&&!B.some((b,j)=>j!==i&&w[mod(a-b,m)]+b===a));
 }
 const keys=new Set(),report=[];
 for(let m of M)for(let j=0;j<8;j++){
  const B=tri(m,j);const key=[m,...B].join(',');if(keys.has(key))continue;keys.add(key);chosen.push({m,B,kind:j});
 }
 for(const z of a1.bestByM.slice(0,12)){
  let B=z.A.slice(0,3),m=z.m;
  const key=[m,...B].join(',');if(!keys.has(key)){keys.add(key);chosen.push({m,B,kind:8});}
 }
 const insertions=[];
 for(const {m,B,kind} of chosen){
  if(B.reduce(gcd,m)!==1){report.push({m,B,kind,valid:false});continue;}
  const w=dijkstra(m,B).w;if(!minimal(m,B,w)){report.push({m,B,kind,valid:false});continue;}
  const order=Array.from({length:m},(_,i)=>i).filter(r=>r>0).sort((a,b)=>w[b]-w[a]).slice(0,12),Cbase=w[order[0]],Sbase=w.reduce((s,x)=>s+x,0);
  let before=t.terms.attempts,eb=t.terms.effective,best=null;
  for(const r of order){
   const h=Math.min(1249,(w[r]-r)/m-1);
   if(h<1)continue;
   const vals=[1,2,3,Math.ceil(h/4),Math.floor(h/3),Math.floor(h/2),Math.floor(2*h/3),Math.floor(3*h/4),Math.floor(5*h/6),h-2,h-1,h],U=[...new Set(vals)].filter(q=>q>=1&&q<=h);
   for(const q of U){
    const z=t.run(m,[...B,q*m+r]);
    if(inScope(z)){
     const c0=Cbase-z.C,rmass=Sbase-z.apSum;
     if(c0<0||rmass<0)throw Error('addition monotone');
     if(!best||z.ratio<best.z.ratio)best={z,c0,rmass,input:[m,...B,q*m+r],high:w[r]};
    }
    if(t.negatives.length)return {...t.out(),report,insertions};
   }
  }
  report.push({m,B,kind,valid:true,attempts:t.terms.attempts-before,eligible:t.terms.effective-eb,Cbase});
  if(best)insertions.push(best);
 }
 insertions.sort((a,b)=>a.z.ratio-b.z.ratio);
 return {...t.out(),report,insertions:insertions.slice(0,15)};
}
function shell(m,rs){
 const d=new Int32Array(m);d.fill(-1);const list=new Int32Array(m);let head=0,tail=1,D=0,total=0;d[0]=0;
 while(head<tail){const r=list[head++],dd=d[r]+1;
  for(let j=0;j<4;j++){let u=r+rs[j];if(u>=m)u-=m;if(d[u]>=0)continue;d[u]=dd;list[tail++]=u;D=dd;total+=dd;}
 }
 if(tail!==m)return null;
 return {D,total};
}
function runA6(){
 const R=rng(0x85a308d3),t=tracker(),mset=[185,256,285,330,495,820,1001,1365,1820,2205,2925,4096],aux={profiles:0,invalidResidues:0,uniqueShell:0,weightedSeeds:0,frames:[]};
 for(const m of mset){
  const records=new Map();
  function check(r){
   aux.profiles++;const rr=sorted(r);
   if(new Set(rr).size!==4||rr[0]<=0||rr.reduce(gcd,m)!==1){aux.invalidResidues++;return null;}
   const key=rr.join(',');if(records.has(key))return records.get(key);
   const u=shell(m,rr);if(!u)throw Error('gcd shell');
   const z={rr,...u,obj:4-5*u.total/(m*u.D)+.003*u.D};
   records.set(key,z);aux.uniqueShell++;return z;
  }
  const b=Math.floor(m**.25)+1;
  for(let c=0;c<8;c++){
   let r=c===0?[1,b,b*b,b**3]:Array.from({length:4},()=>1+R(m-1));
   let x=check(r),best=r.slice(),bestv=x?.obj??3,v=x?.obj??3;
   for(let k=0;k<128;k++){
    if(k===70||k===105){r=best.slice();v=bestv;}
    const n=r.slice(),i=R(4),sg=R(2)?1:-1,y=R(9);
    if(y<3)n[i]=1+mod(n[i]-1+sg*(1+R(5)),m-1);
    else if(y<5)n[i]=1+mod(n[i]-1+sg*(1+R(b*b+1)),m-1);
    else if(y<7)n[i]=1+mod(n[i]-1+sg*(1+R(Math.floor(m/8)+1)),m-1);
    else if(y===7)n[i]=1+R(m-1);
    else {let j=(i+1+R(3))%4;n[i]=1+mod(n[j]-1+sg*(1+R(b*b+1)),m-1);}
    const z=check(n),vv=z?.obj??3;
    if(vv<bestv){best=n.slice();bestv=vv;}
    const T=k<70?.12:.035;
    if(vv<=v||R(1000000)<1000000*Math.exp((v-vv)/T)){r=n;v=vv;}
   }
  }
  const chosen=[...records.values()].sort((a,b)=>a.obj-b.obj||a.D-b.D||b.total-a.total).slice(0,8);
  aux.frames.push({m,chosen,avgBest:chosen[0]?.total/m});
  for(const z of chosen){
   const units=[1,m-1];while(units.length<16){const u=1+R(m-1);if(!units.includes(u)&&gcd(m,u)===1)units.push(u);}
   for(const u of units){
    aux.weightedSeeds++;
    t.run(m,z.rr.map(r=>m+(u*r)%m));if(t.negatives.length)return {...t.out(),aux};
   }
  }
 }
 return {...t.out(),aux};
}
function runE2(A1,A3,C1,F1){
 const t=tracker(),seeds=[...A1.deep,...C1.deep,...A3.deep,...F1.ratio.slice(0,1)],chosen=[],seen=new Set(),mseen=new Set();
 function tryz(z,max1){if(mseen.has(z.m)&&max1)return;
  for(let i=3;i>=1;i--)for(let j=i-1;j>=0;j--){
    const K=z.A.filter((_,t)=>t!==i&&t!==j),rho=z.A[i]%z.m,sigma=z.A[j]%z.m;
    const key=[z.m,...K,Math.min(rho,sigma),Math.max(rho,sigma)].join(',');
    if(K.reduce(gcd,z.m)!==1||seen.has(key))continue;
    seen.add(key);mseen.add(z.m);chosen.push({seed:[z.m,...z.A],m:z.m,K,rho,sigma});return;
  }
 }
 for(const z of seeds)if(chosen.length<12)tryz(z,true);
 for(const z of [...F1.ratio.slice(0,1),...seeds])if(chosen.length<16)tryz(z,false);
 const bb=[];
 for(const {m,K,rho,sigma,seed} of chosen){
  let min=null;for(let k=1;k<=28;k++)for(let l=1;l<=28;l++){
   const r=t.run(m,[...K,rho+k*m,sigma+l*m]);if(inScope(r)&&(!min||r.ratio<min.ratio))min=r;
   if(t.negatives.length)return {...t.out(),chosen,bb};
  }
  bb.push({seed,best:min,check:min?direct(min):null});
 }
 return {...t.out(),chosen,bb};
}

function runF11(){
 const stats={proposals:0,nongenerating:0,redundant:0,rays:0,early:0,earlyEligible:0,earlyDeep:0,tailEligible:0,tailDeep:0,depthMax:0,minEarlyW:null,minTC:null,slopeMin:null,maxGate:0};
 const H=new Int16Array(73),nx=new Int16Array(145),vrt=new Int16Array(145),D0=new Int16Array(36),I=new Int16Array(36);
 const frames=[],ceil=(a,b)=>Math.floor((a+b-1)/b),distCompare=(x,y)=>x.W*y.c-y.W*x.c||x.W-y.W||x.m-y.m;
 const rawCompare=(x,y)=>x.W-y.W||distCompare(x,y);
 let raw=null,ratio=null,rawDeep=null,ratioDeep=null,far=null,worstSlope=null;
 function add(m,R,d,k,c,g,C){
   const n=c-g,W=5*n-c,z={m,R,d,k,c,g,n,W,C,e:5};
   if(!raw||rawCompare(z,raw)<0)raw=z;
   if(!ratio||distCompare(z,ratio)<0)ratio=z;
   if(c>8*m){
      if(!rawDeep||rawCompare(z,rawDeep)<0)rawDeep=z;
      if(!ratioDeep||distCompare(z,ratioDeep)<0)ratioDeep=z;
   }
   if(c>25*m && (!far||distCompare(z,far)<0))far=z;
 }
 const step=(m,R,d)=>{
   H.fill(-1);D0.fill(32767);I.fill(32767);
   D0[0]=0;I[0]=0;H[0]=0;vrt[0]=0;nx[0]=-1;
   let idx=1,ndone=0,S=0,Sb=0,D=0,B=0;
   for(let L=0;L<=2*(m-1)&&ndone<m;L++){
    for(let h=H[L];h>=0;h=nx[h]){
     const r=vrt[h];if(D0[r]!==L)continue;
     ndone++;S+=L;Sb+=I[r];if(L>D){D=L;B=I[r];}else B=Math.max(B,I[r]);
     for(let j=0;j<4;j++){
      const p=(r+R[j])%m,l=L+d[j],b=I[r]+R[j];
      if(l<D0[p]){
       D0[p]=l;I[p]=b;vrt[idx]=p;nx[idx]=H[l];H[l]=idx++;
      }else if(l===D0[p]&&b<I[p])I[p]=b;
     }
    }
   }
   if(ndone!==m)throw Error('F11 degree graph');
   let K=1;
   for(let r=0;r<m;r++){
    if(Lint(r)<D&&I[r]>B) K=Math.max(K,ceil(I[r]-B,m*(D-Lint(r))));
    for(let j=0;j<4;j++){
     const s=(r+R[j])%m, h=I[s]-I[r]-R[j], deg=Lint(r)+d[j]-Lint(s);
     if(deg<0||(deg===0&&h>0))throw Error('F11 lex label fails');
     if(h>0)K=Math.max(K,ceil(h,m*deg));
    }
   }
   function Lint(i){return D0[i];}
   if((Sb-m*(m-1)/2)%m)throw Error('F11 sum offsets');
   return [D,S,B,(Sb-m*(m-1)/2)/m,K];
 };
 for(let m=31;m<=36;m++){
   const st={...stats};
   for(let a=1;a<m;a++)for(let b=a+1;b<m;b++)for(let c=b+1;c<m;c++)for(let e=c+1;e<m;e++){
    const R=[a,b,c,e];stats.proposals+=14;
    if(R.reduce(gcd,m)!==1){stats.nongenerating+=14;continue;}
    const bad=[];
    for(let i=0;i<4;i++)for(let j=0;j<=i;j++){
      const k=R.indexOf(R[i]+R[j]);if(k>=0)bad.push([1<<k,1<<i|1<<j]);
    }
    for(let p=1;p<15;p++){
     if(bad.some(([target,base])=>(p&target)&&!(p&base))){stats.redundant++;continue;}
     stats.rays++;
     const d=[1+(p&1),1+(p>>1&1),1+(p>>2&1),1+(p>>3&1)];
     const [D,S,B,G,K]=step(m,R,d), A=k=>R.map((r,i)=>r+k*m*d[i]);
     stats.maxGate=Math.max(stats.maxGate,K);
     const cm=m*D,cl=B-m+1,sw=4*cm-5*S,iw=4*cl-5*G,wt=sw*K+iw;
     if(!worstSlope||sw*worstSlope.den<worstSlope.num*cm)worstSlope={m,R,d,D,S,num:sw,den:cm};
     if(sw<0||wt<0){
        const k=wt<0?K:K+Math.floor(wt/(-sw))+1,z=profile(m,A(k));
        if(!z||z.W>=0)throw Error('predicted affine Wilf failure disagrees');
        return {negative:z,certificate:direct(z,true),stats};
     }
     if(stats.minTC===null||wt<stats.minTC)stats.minTC=wt;
     for(let k=1;k<K;k++){
       stats.early++;const z=profile(m,A(k));
       if(!z)throw Error('F11 primitive ray');
       if(z.W<0)return {negative:z,certificate:direct(z,true),stats};
       if(stats.minEarlyW===null||z.W<stats.minEarlyW)stats.minEarlyW=z.W;
       if(inScope(z)){stats.earlyEligible++;if(z.c>8*m)stats.earlyDeep++;add(m,R,d,k,z.c,z.g,z.C);}
     }
     const low=Math.max(K,ceil(4*m+1-cl,cm),ceil((cl%m===0?121:101)-G,S)), high=Math.floor((1250*m-1-B)/cm);
     if(low<=high){
       const deep=Math.max(low,ceil(8*m+1-cl,cm)),far0=Math.max(low,ceil(25*m+1-cl,cm));
       stats.tailEligible+=high-low+1;if(deep<=high)stats.tailDeep+=high-deep+1;
       for(const k of new Set([low,high,...(deep<=high?[deep]:[]),...(far0<=high?[far0]:[])])){
          const cv=k*cm+cl, gv=k*S+G;add(m,R,d,k,cv,gv,cv+m-1);
       }
     }
    }
   }
   const counts=Object.fromEntries(['proposals','nongenerating','redundant','rays','early','earlyEligible','earlyDeep','tailEligible','tailDeep'].map(k=>[k,stats[k]-st[k]]));
   frames.push({m,...counts});
 }
 const verified=[];
 for(const z of new Set([raw,ratio,rawDeep,ratioDeep,far])){
  const x=profile(z.m,z.R.map((r,i)=>r+z.k*z.m*z.d[i]));
  if(!x||x.W!==z.W||x.c!==z.c||x.g!==z.g)throw Error('F11 extrema affine mismatch');
  verified.push({z,x,direct:direct(x,true)});
 }
 return {stats,frames,verified,raw,ratio,rawDeep,ratioDeep,far,worstSlope};
}

console.log(JSON.stringify(runF11()));
