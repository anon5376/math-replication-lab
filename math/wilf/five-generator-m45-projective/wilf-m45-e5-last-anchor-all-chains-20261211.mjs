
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


function m45LastAnchorAudit(rows){
 const m=45,out=[];
 function coset(R,X,n){
  const w=Array(n).fill(Infinity),used=Array(n).fill(false);w[0]=0;
  for(let j=0;j<n;j++){
   let a=-1;for(let i=0;i<n;i++)if(!used[i]&&(a<0||w[i]<w[a]))a=i;
   if(a<0||!Number.isFinite(w[a]))throw Error('subgroup graph disconnected');
   used[a]=true;for(let i=0;i<R.length;i++){const b=(a+R[i])%n;w[b]=Math.min(w[b],w[a]+X[i]);}
  }
  return w;
 }
 for(const p of rows){
  const h=p.chain[2],n=m/h,W0=3*((h-1)*p.H-44)/2,s=[];
  for(const t of [0,17,180]){
   const A=p.A.slice();A[3]+=m*t;const z=profile(m,A),d=direct(z,true);
   let gcdp=m;for(let i=0;i<4;i++)if((gcdp=gcd(gcdp,A[i]))!==p.chain[i])throw Error('physical chain');
   const R=A.slice(0,3).map(a=>(a/h)%n).concat(A[3]%n),X=A.slice(0,3).concat(h*A[3]),w=coset(R,X,n),F=Array(m).fill(null);
   for(let k=0;k<h;k++)for(let j=0;j<n;j++){const x=(h*j+k*A[3])%m;if(F[x]!==null)throw Error('coset partition');F[x]=w[j]+k*A[3];}
   const B=Math.max(...w),S=w.reduce((a,b)=>a+b,0);
   if(F.some((x,i)=>x!==d.w[i])||5*S>4*n*B||z.W< W0)throw Error('exact last carry or bound');
   s.push({t,z,Csub:B,Tsub:S});
  }
  out.push({...p,h,n,W0,controls:s});
 }
 return out;
}
const p=[{"chain":[3,3,3,1],"g":3,"role":4680,"C":299,"H":55,"A":[48,57,60,61]},{"chain":[5,5,5,1],"g":5,"role":1512,"C":394,"H":61,"A":[50,60,65,66]},{"chain":[9,3,3,1],"g":9,"role":3600,"C":338,"H":61,"A":[54,57,75,76]},{"chain":[9,9,3,1],"g":9,"role":900,"C":391,"H":67,"A":[54,63,66,71]},{"chain":[9,9,9,1],"g":9,"role":180,"C":710,"H":73,"A":[54,63,72,73]},{"chain":[15,3,3,1],"g":15,"role":4320,"C":347,"H":67,"A":[60,63,69,70]},{"chain":[15,5,5,1],"g":15,"role":1296,"C":474,"H":71,"A":[60,65,70,71]},{"chain":[15,15,3,1],"g":15,"role":360,"C":470,"H":79,"A":[60,75,78,79]},{"chain":[15,15,5,1],"g":15,"role":216,"C":559,"H":81,"A":[60,75,80,81]}];
const r=m45LastAnchorAudit(p);if(r.length!==9||r.reduce((z,x)=>z+x.role,0)!==17064||Math.min(...r.map(x=>x.W0))!==99)throw Error('last rank proof coverage');console.log(JSON.stringify(r));
