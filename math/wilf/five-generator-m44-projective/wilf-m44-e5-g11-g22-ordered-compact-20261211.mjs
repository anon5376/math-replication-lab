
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


function m44CompactByRank(g){
 const m=44,gc=m*g,fullSizes={11:[0,0,131200,6400,160],22:[0,0,32800,20800,8440]};
 const cyc=Array.from({length:m},(_,r)=>{
  const h=gcd(r,m),n=m/h;
  return Array.from({length:h},(_,s)=>Uint8Array.from({length:2*n},(_,i)=>(s+i*r)%m));
 });
 const empty=new Float64Array(m);empty.fill(Infinity);empty[0]=0;
 function plus(w,r,c){
  const z=new Float64Array(m);
  for(const seq of cyc[r]){
   let d=Infinity,q=0;
   for(let i=0;i<seq.length;i++,q+=c){const j=seq[i],u=w[j]-q;if(u<d)d=u;if(i>=seq.length/2)z[j]=d+q;}
  }
  return z;
 }
 function minRank(R){let h=m;for(let i=0;i<4;i++){h=gcd(h,R[i]);if(h===1)return i+1;}return 0;}
 function deg(R){
  const d=new Int8Array(m);d.fill(-1);d[0]=0;const q=[0];let D=0;
  for(let i=0;i<q.length;i++)for(const r of R){const j=(q[i]+r)%m;if(d[j]<0){d[j]=d[q[i]]+1;q.push(j);D=d[j];}}
  if(q.length!==m)throw Error('nonspanning entered lower-bound degree');
  return D;
 }
 const rows=[],normRows={};
 function fresh(a,k){return {a,k,count:0,eval:0,safe:0,C0:Infinity,H0:Infinity,cheap0:m+a,Cties:0,Hties:0,Cproof:null,Hproof:null};}
 function cond(R,A){const w=R.reduce((z,r,i)=>plus(z,r,A[i]),empty),v=dijkstra(m,A).w;
  if(w.some((x,i)=>x!==v[i]))throw Error('physical compact independent lead');
  return {w,C:Math.max(...w)};
 }
 for(let a=1;a<m;a++)if(gcd(a,m)===g){
  const stat=Array.from({length:5},(_,j)=>fresh(a,j));
  for(let b=1;b<m;b++)if(b!==a)for(let c=1;c<m;c++)if(c!==a&&c!==b)for(let d=1;d<m;d++)if(d!==a&&d!==b&&d!==c){
   const R=[a,b,c,d],k=minRank(R);if(k===0)continue;
   const A=[m+a];for(let i=1;i<4;i++)A.push(A[i-1]+((R[i]-R[i-1]+m)%m));
   const s=stat[k];s.count++;const H=A[k-1];
   const D=deg(R),lo=A[0]*D;
   if(H>s.H0&&lo>s.C0){s.safe++;continue;}
   s.eval++;
   const {w,C}=cond(R,A);
   if(C<s.C0){s.C0=C;s.Cties=0;s.Cproof=null;}
   if(H<s.H0){s.H0=H;s.Hties=0;s.Hproof=null;}
   if(C===s.C0||H===s.H0){
    const z=statsFrom(m,A,w);if(z){
     if(C===s.C0){s.Cties++;if(!s.Cproof)s.Cproof={z,verify:direct(z,true)};}
     if(H===s.H0){s.Hties++;if(!s.Hproof)s.Hproof={z,verify:direct(z,true)};}
    }
   }
  }
  for(const s of stat.slice(2)){
   if(s.count!==s.safe+s.eval||!s.Cproof||!s.Hproof)throw Error('ordered compact minimum needs genuine tie '+JSON.stringify([s.a,s.k,s.count,s.C0,s.H0]));
   rows.push(s);
  }
 }
 const aggregate=[];
 for(let k=2;k<=4;k++){
  const x=rows.filter(r=>r.k===k),count=x.reduce((y,r)=>y+r.count,0);
  if(count!==fullSizes[g][k])throw Error('full ordered support count');
  aggregate.push({k,count,eval:x.reduce((y,r)=>y+r.eval,0),safe:x.reduce((y,r)=>y+r.safe,0),C0:Math.min(...x.map(y=>y.C0)),H0:Math.min(...x.map(y=>y.H0))});
 }
 return {g,rows,aggregate};
}
for(const g of [22,11]) console.log(JSON.stringify(m44CompactByRank(g)));
