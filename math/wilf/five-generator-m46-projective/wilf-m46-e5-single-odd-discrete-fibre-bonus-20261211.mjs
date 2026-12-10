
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

function m46SoleOddFibreAudit(){
 const m=46,n=23;
 const counts=[0,0,0,0,0];
 for(let b=1;b<m;b++)if(b!==2)for(let c=1;c<m;c++)if(c!==b&&c!==2)for(let d=1;d<m;d++)if(d!==2&&d!==b&&d!==c){
  const R=[2,b,c,d];if(R.filter(a=>a%2).length!==1)continue;
  const j=R.findIndex(a=>a%2)+1;if(j===2&&c>d)continue;counts[j]++;
 }
 if(counts[2]!==4830||counts[3]!==9660||counts[4]!==9660)throw Error('sole odd coverage');
 function one(A){
  const a=A.find(x=>x%2),E=A.filter(x=>x%2===0).concat(2*a),R=E.map(x=>(x/2)%n),dim=4;
  const w=Array(n).fill(Infinity),seen=Array(n).fill(false);w[0]=0;
  for(let j=0;j<n;j++){
   let q=-1;for(let r=0;r<n;r++)if(!seen[r]&&(q<0||w[r]<w[q]))q=r;
   seen[q]=true;for(let i=0;i<dim;i++){const b=(q+R[i])%n;w[b]=Math.min(w[b],w[q]+E[i]);}
  }
  const ord=Array.from({length:n},(_,r)=>r).sort((r,s)=>w[r]-w[s]),v=Array(n);
  v[0]=[0,0,0,0];
  const cmp=(p,q)=>{for(let i=0;i<dim;i++)if(p[i]!==q[i])return p[i]-q[i];return 0;};
  for(const r of ord)if(r){
   for(let i=0;i<dim;i++){
    const b=mod(r-R[i],n);if(w[b]+E[i]!==w[r])continue;
    const z=v[b].slice();z[i]++;if(!v[r]||cmp(z,v[r])<0)v[r]=z;
   }
   if(!v[r])throw Error('actual lex flow');
  }
  const P=ord.at(-1),D=w[P],deg=v[P].reduce((x,y)=>x+y,0),T=w.reduce((x,y)=>x+y,0);let sum=0,zero=0;
  for(let i=0;i<dim;i++){
   const key=(z)=>z.filter((_,j)=>i!==j).join(',');
   const last=new Map();
   for(let r=0;r<n;r++){
    const k=key(v[r]),old=last.get(k);if(old===undefined||v[r][i]>v[old][i])last.set(k,r);
   }
   for(let r=0;r<n;r++){const d=D-w[last.get(key(v[r]))];sum+=d;zero+=d===0;}
  }
  if(sum!==dim*n*D-(dim+1)*T||zero!==dim+deg||deg>22||sum<132)throw Error('endpoint deficit identity');
  const z=profile(m,A),d=direct(z,true),O=Array(m);
  for(let r=0;r<n;r++){O[2*r]=w[r];O[(2*r+a)%m]=w[r]+a;}
  if(d.w.some((x,i)=>x!==O[i])||46*z.W<69*(a-45)+264)throw Error('true physical single-odd inequality');
  return {A,a,D,T,deg,zero,sum,W:z.W,C:z.C};
 }
 const row=[[48,49,50,52],[48,50,51,52],[48,50,52,53],[48,50,52,69],[48,50,52,99],[68,72,86,89]].map(one);
 return {counts,row};
}
console.log(JSON.stringify(m46SoleOddFibreAudit()));
