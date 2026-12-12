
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


function all48OrderedChains(){
 const m=48,div=[1,2,3,4,6,8,12,16,24,48],G=[1,2,3,4,6,8,12,16,24];
 function phi(n){let p=0;for(let a=1;a<=n;a++)p+=gcd(a,n)===1;return p;}
 function classify(R){
  const d=[m];for(const a of R)d.push(gcd(d.at(-1),a));return d;
 }
 const actual={},normalized={};
 // Ordered full enumeration, with no unrealized primitive or cost assumptions.
 for(let a=1;a<m;a++)for(let b=1;b<m;b++)if(b!==a)for(let c=1;c<m;c++)if(c!==a&&c!==b)for(let d=1;d<m;d++)if(d!==a&&d!==b&&d!==c){
  const u=classify([a,b,c,d]);if(u[4]!==1)continue;const k=u.slice(1).join('-');
  actual[k]=(actual[k]??0)+1;if(a===u[1])normalized[k]=(normalized[k]??0)+1;
 }
 const formula={};
 function gen(u,weight){
  if(u.length===5){
   if(u[4]===1&&weight>0)formula[u.slice(1).join('-')]=weight;return;
  }
  const j=u.length,prev=u.at(-1);
  for(const d of div)if(prev%d===0){
   const n=d===prev?m/prev-j:(m/prev)*phi(prev/d);
   if(n>0)gen([...u,d],weight*n);
  }
 }
 gen([m],1);
 const rows=[],totalsByG={};
 for(const key of Object.keys(formula).sort((a,b)=>a.localeCompare(b,'en',{numeric:true}))){
  const chain=key.split('-').map(Number),g=chain[0],rank=chain.indexOf(1)+1;
  const stabilizer=g===1?6:rank===2?2:1; // canonical order only among unmarked later positions
  if(actual[key]!==formula[key]||normalized[key]*phi(m/g)!==actual[key]||normalized[key]%stabilizer)throw Error('direct vs divisor-chain support count');
  rows.push({chain,g,rank,normalized:normalized[key],role:normalized[key]/stabilizer,physical:actual[key]});
  const z=totalsByG[g]??(totalsByG[g]=Array.from({length:5},()=>[0,0,0]));
  z[rank][0]+=normalized[key];z[rank][1]+=normalized[key]/stabilizer;z[rank][2]+=actual[key];
 }
 if(Object.keys(actual).length!==rows.length||Object.keys(normalized).length!==rows.length||Object.keys(totalsByG).length!==G.length)throw Error('chain inventory is not exhaustive');
 return {m,rows,totalsByG,fullOrders:rows.reduce((z,r)=>z+r.physical,0),markedRoles:rows.reduce((z,r)=>z+r.role,0)};
}

function m48RankLastControls(){
 const m=48,out=[];
 function dis(n,R,P){
  const d=Array(n).fill(Infinity),used=Array(n).fill(false);d[0]=0;
  for(let j=0;j<n;j++){
   let r=-1;for(let i=0;i<n;i++)if(!used[i]&&(r<0||d[i]<d[r]))r=i;
   if(r<0||!Number.isFinite(d[r]))throw Error('unspanned graph');
   used[r]=true;
   for(let i=0;i<R.length;i++){const b=(r+R[i])%n;d[b]=Math.min(d[b],d[r]+P[i]);}
  }return d;
 }
 for(const P of [[64,72,74,77],[64,72,76,81],[72,84,90,91],[60,72,84,89],[66,69,75,80]]){
  let g=m;const chain=P.map(a=>g=gcd(a,g)),h=chain[2],n=m/h;
  if(!h||h===1||chain[3]!==1)throw Error('expected true first rank four');
  for(const sh of [0,13]){
   const A=P.slice();A[3]+=48*sh;const a=A[3],z=profile(m,A),directly=direct(z,true);
   const u=dis(n,[...A.slice(0,3).map(r=>r/h%n),a%n],[...A.slice(0,3),h*a]),w=Array(m).fill(-1);
   for(let t=0;t<h;t++)for(let r=0;r<n;r++){const j=(h*r+t*a)%m;if(w[j]!==-1)throw Error('overlap');w[j]=u[r]+t*a;}
   const D=Math.max(...u),S=u.reduce((v,w)=>v+w,0);
   if(w.some((v,i)=>v!==directly.w[i])||4*n*D-5*S<3*h*(n-1)||z.W<14)throw Error('rank-last actual proof');
   if(h===2){
    const R=A.map(a=>a%m),w0=dis(m,R,A),R1=R.map(r=>(25*r)%m),w1=dis(m,R1,A);
    for(let r=0;r<m;r++)if(w0[r]!==w1[(25*r)%m])throw Error('true parity automorphism');
   }
   out.push({chain,h,n,zeros:sh,z});
  }
 }
 return out;
}
const I=all48OrderedChains(),rank4=I.rows.filter(x=>x.rank===4);
if(I.rows.length!==86||I.fullOrders!==4036320||I.markedRoles!==496524||rank4.reduce((n,q)=>n+q.role,0)!==97312)throw Error('m48 count mismatch');
console.log(JSON.stringify({I,rank4:rank4.length,roles:97312,controls:m48RankLastControls()}));
