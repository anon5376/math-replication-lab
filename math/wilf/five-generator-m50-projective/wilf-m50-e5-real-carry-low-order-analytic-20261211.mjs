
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
function inScope(z){return z&&z.m>=37&&z.m<=48&&z.c>=201&&z.c>4*z.m&&z.g>(z.c%z.m===0?120:100)&&z.C<1250*z.m;}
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

function m50AnalyticControls(){
 const m=50;
 function di(n,R,X){
  const d=Array(n).fill(Infinity),seen=Array(n).fill(false);d[0]=0;
  for(let j=0;j<n;j++){
   let r=-1;for(let i=0;i<n;i++)if(!seen[i]&&(r<0||d[i]<d[r]))r=i;
   if(r<0||!Number.isFinite(d[r]))throw Error('disconnected H');
   seen[r]=true;for(let i=0;i<R.length;i++){const h=(r+R[i])%n;d[h]=Math.min(d[h],d[r]+X[i]);}
  }
  return d;
 }
 function single(A,a,h){
  const others=A.filter(x=>x!==a),n=m/h;
  if(!others.every(v=>v%h===0)||gcd(a,h)!==1)throw Error('actual lone projected anchor');
  const R=others.map(v=>v/h%n).concat(a%n),X=others.concat(h*a),d=di(n,R,X),D=Math.max(...d),T=d.reduce((a,b)=>a+b,0);
  const w=Array(m).fill(-1);for(let t=0;t<h;t++)for(let u=0;u<n;u++){const r=(a*t+u*h)%m;if(w[r]!==-1)throw Error('digit overlap');w[r]=a*t+d[u];}
  const z=profile(m,A),real=direct(z,true);
  if(real.w.some((v,i)=>v!==w[i])||4*n*D-5*T<3*h*(n-1))throw Error('true carry or lattice deficit');
  return {A,a,h,n,D,T,z};
 }
 const last=[[52,54,56,57],[55,60,65,66],[60,70,80,81]].map(A=>single(A,A[3],A.slice(0,3).reduce(gcd,m)));
 if(last.some(t=>t.z.W<14))throw Error('last anchor bound');
 const sole=[[51,52,54,56],[52,53,54,56],[52,54,55,56],[55,56,58,62],[55,60,62,64]].map(A=>single(A,A.find(v=>v%2),2));
 if(sole.some(t=>t.z.W<9))throw Error('sole odd bound');
 function blocks(A,q){
  const [a,b,B,E]=A,n=m/q,D=(E-B)/q;
  if(!Number.isInteger(D)||gcd(B,q)!==1||gcd(gcd(a,b),m)!==q)throw Error('blocks expected physical chain');
  const R=[a/q%n,b/q%n],X=[a,b],cheap=di(n,R,X),blk=Array.from({length:q+1},(_,j)=>(q-j)*B+j*E),u=di(n,R.concat(blk.map(w=>w/q%n)),X.concat(blk));
  const W=Array(m).fill(-1),draft=Array(m).fill(-1);
  for(let t=0;t<q;t++)for(let j=0;j<n;j++){
   const s=(t*B+q*j)%m;
   W[s]=t*B+Math.min(...Array.from({length:t+1},(_,i)=>i*(E-B)+u[mod(j-i*D,n)]));
   draft[s]=t*B+Math.min(...Array.from({length:t+1},(_,i)=>i*(E-B)+cheap[mod(j-i*D,n)]));
  }
  const z=profile(m,A),v=direct(z,true),wins=blk.map(w=>w<cheap[w/q%n]);
  if(v.w.some((a,i)=>a!==W[i])||wins.some(x=>x)!==draft.some((a,i)=>a>W[i]))throw Error('full actual q-block graph formula');
  return {A,q,n,cheap,u,blk,w:W,draft,z,wins};
 }
 const shared=[[60,70,71,81],[60,80,83,93],[70,80,91,101]].map(a=>blocks(a,10));
 if(shared.some(t=>t.wins.some(x=>x)||t.z.W<647))throw Error('true shared high analytic bound');
 const parity=blocks([52,54,55,57],2);
 if(!parity.wins[0]||parity.w[10]!==110||parity.draft[10]!==160)throw Error('non-dominated real m50 control');
 const v=[[4,75,398],[4,125,504],[5,75,398],[5,125,630],[6,75,456],[6,125,756],[7,75,532]].map(([x,a,C])=>{
  const L=x+3,q=Math.floor(150/L),r=150%L,def=x>=7?0:L*q*(q-1)/2+r*q,n=50*C-125*a-14700+5*def;return {x,a,C,def,n,d:200};
 });
 const z=profile(m,[75,76,80,83]),d=direct(z,true);
 if(v.some(x=>x.n<=2400)||Math.min(...v.map(x=>x.n))!==2485||z.C!==398)throw Error('order-two exact real arithmetic');
 return {last,sole,shared,parity,order2:{rows:v,z,d}};
}
console.log(JSON.stringify(m50AnalyticControls()));
