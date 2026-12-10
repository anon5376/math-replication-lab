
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


function primeSupportWordAudit(m){
 const B=BigInt(m),mask=(1n<<B)-1n,powers=Array.from({length:m},(_,i)=>1n<<BigInt(i));
 const init=()=>({supports:0,smallestTopCount:Infinity,maxMass:0,example:null});
 const histogram={},rows=[];let checked=0,min=Infinity;
 for(let a=2;a<=m-3;a++)for(let b=a+1;b<=m-2;b++)for(let c=b+1;c<m;c++){
   const R=[1,a,b,c],Q=new Uint8Array(m),d=new Int8Array(m),X=R.map(BigInt);
   let k=1,D=0,T=0;d.fill(-1);d[0]=0;
   for(let i=0;i<k;i++)for(const t of R){
      const r=(Q[i]+t)%m;if(d[r]>=0)continue;
      d[r]=d[Q[i]]+1;D=Math.max(D,d[r]);T+=d[r];Q[k++]=r;
   }
   if(k!==m)throw Error('unit reachability');
   let p=1n,j=0,ct=1,top=0;
   while(p!==mask){
      let z=p;
      for(const x of X)z|=((p<<x)|(p>>(B-x)))&mask;
      if(z===p)throw Error('independent reachability stopped');
      j++;const fresh=z^p;top=0;
      for(let r=0;r<m;r++)if((fresh&powers[r])!==0n){if(d[r]!==j)throw Error('independent unweighted label discrepancy');ct++;top++;}
      p=z;
   }
   if(ct!==m||j!==D)throw Error('independent upper label discrepancy');
   checked+=ct;min=Math.min(min,D);
   const s=histogram[D]??(histogram[D]=init());s.supports++;s.smallestTopCount=Math.min(s.smallestTopCount,top);
   if(T>s.maxMass){s.maxMass=T;s.example=R;}
   rows.push({R,D,T,top});
 }
 const N=(m-2)*(m-3)*(m-4)/6;if(rows.length!==N||checked!==N*m)throw Error('complete marked unit support coverage');
 return {m,N,checked,min,histogram,rows};
}
function primeCompactMinimum(m,sup){
 const ord=Array.from({length:m},(_,r)=>Uint8Array.from({length:2*m},(_,i)=>i*r%m));
 function add(w,X,idx){
   const q=new Int32Array(m);let c=0,v=Infinity;
   for(let i=0;i<2*m;i++,c+=X){const r=idx[i],u=w[r]-c;if(u<v)v=u;if(i>=m)q[r]=c+v;}
   return q;
 }
 let best=null,ties=0;const blocks=[],proofs=[];
 for(let a=1;a<m;a++){
   const A=m+a,p=new Int32Array(m);for(let j=0;j<m;j++)p[j*a%m]=j*A;
   let evals=0,skipped=0,near=0,high=0;
   for(const {R,D} of sup.rows){
      if(best&&D*A>best.C){skipped++;continue;}
      const d=R.slice(1).map(x=>a*(x-1)%m),G=[A,...d.map(x=>A+x)],rs=R.slice(1).map(x=>a*x%m);
      let w=p;for(let i=0;i<3;i++)w=add(w,G[i+1],ord[rs[i]]);
      const ref=dijkstra(m,G).w;if(ref.some((x,i)=>x!==w[i]))throw Error('independent actual compact label discrepancy');
      evals++;
      let C=0,S=0;for(const z of w){C=Math.max(C,z);S+=z;}
      if(C<D*A)throw Error('actual degree lower bound');
      const g=S/m-(m-1)/2,c=C-m+1,n=c-g,W=5*n-c;
      const y={a,R,D,A:sorted(G),C,c,S,g,n,W};
      if(!best||C<best.C){best=y;ties=1;}else if(C===best.C){ties++;near++;}
      high=Math.max(high,C);
   }
   blocks.push({a,evals,skipped,near,high});
 }
 const total=blocks.reduce((p,q)=>({evals:p.evals+q.evals,skipped:p.skipped+q.skipped}),{evals:0,skipped:0});
 if(total.evals+total.skipped!==(m-1)*sup.N)throw Error('all actual compact marks');
 const q=profile(m,best.A);
 if(!q||q.C!==best.C||q.W!==best.W||q.apSum!==best.S)throw Error('genuine compact minimum');
 return {m,word: {supports:sup.N,min:sup.min,checked:sup.checked,histogram:sup.histogram},total,blocks,best,ties,exact:{z:q,d:direct(q,true)}};
}

const p59=primeCompactMinimum(59,primeSupportWordAudit(59));
const p61=primeCompactMinimum(61,primeSupportWordAudit(61));
if(p59.best.C!==345||p61.best.C!==360||p59.word.supports!==29260||p61.word.supports!==32509)throw Error('independent compact conductor minima');
console.log(JSON.stringify({m59:p59,m61:p61},null,2));
