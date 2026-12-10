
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


function all50OrderedChains(){
 const m=50,div=[1,2,5,10,25,50],G=[1,2,5,10,25];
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

function m50CompactByChain(chainInventory){
 const m=50,one=Array.from({length:m},(_,r)=>{
  const h=gcd(r,m),n=m/h;return Array.from({length:h},(_,s)=>Uint8Array.from({length:2*n},(_,i)=>(s+i*r)%m));
 });
 const init=new Float64Array(m);init.fill(Infinity);init[0]=0;
 function add(w,r,x){const p=new Float64Array(m);for(const q of one[r]){
  let c=0,d=Infinity;for(let j=0;j<q.length;j++,c+=x){const i=q[j],u=w[i]-c;if(u<d)d=u;if(j>=q.length/2)p[i]=d+c;}
 }return p;}
 const o={};for(const row of chainInventory.rows)o[row.chain.join('-')]={...row,count:0,eval:0,cheapCut:0,degreeCut:0,Cmin:Infinity,Hmin:Infinity,Cpr:null,Hpr:null,check:0};
 const Dq=new Uint8Array(m),dist=new Int8Array(m);
 function degree(a,b,c,d){
  dist.fill(-1);dist[0]=0;Dq[0]=0;let n=1,D=0;
  for(let j=0;j<n;j++){
   const h=Dq[j],z=dist[h]+1;let u=h+a;if(u>=m)u-=m;
   if(dist[u]<0){dist[u]=z;Dq[n++]=u;D=z;}
   u=h+b;if(u>=m)u-=m;if(dist[u]<0){dist[u]=z;Dq[n++]=u;D=z;}
   u=h+c;if(u>=m)u-=m;if(dist[u]<0){dist[u]=z;Dq[n++]=u;D=z;}
   u=h+d;if(u>=m)u-=m;if(dist[u]<0){dist[u]=z;Dq[n++]=u;D=z;}
  }
  if(n!==m)throw Error('unexpected infeasible degree');return D;
 }
 for(let a=1;a<m;a++){
  const g=gcd(a,m),A=m+a,R=add(init,a,A);
  for(let b=1;b<m;b++)if(b!==a){
   const h=gcd(g,b),B=A+((b-a+m)%m),Q=add(R,b,B);
   for(let c=1;c<m;c++)if(c!==a&&c!==b){
    const j=gcd(h,c),C=B+((c-b+m)%m),P=add(Q,c,C),u=o[[g,h,j,1].join('-')];
    if(!u)continue;const Hmin=g===1?A:h===1?B:j===1?C:null;
    for(let d=1;d<m;d++)if(d!==a&&d!==b&&d!==c&&gcd(j,d)===1){
     const E=C+((d-c+m)%m),H=Hmin??E;u.count++;
     const hKeep=H<u.Hmin||H===u.Hmin&&!u.Hpr;
     if(!hKeep&&(E>u.Cmin||E===u.Cmin&&u.Cpr)){u.cheapCut++;continue;}
     const D=degree(a,b,c,d),L=Math.max(E,A*D);
     if(!hKeep&&(L>u.Cmin||L===u.Cmin&&u.Cpr)){u.degreeCut++;continue;}
     const w=add(P,d,E),max=Math.max(...w),value=Math.max(E,max);u.eval++;
     // Every numerical semigroup with these four prescribed primitive residues obeys both
     // lower bounds even when the compact tuple A,B,C,E itself is redundant.
     if(value<u.Cmin){u.Cmin=value;u.Cpr=null;}
     if(H<u.Hmin){u.Hmin=H;u.Hpr=null;}
     if(u.eval%1021===1||value===u.Cmin&&!u.Cpr||H===u.Hmin&&!u.Hpr){
      const x=[A,B,C,E],v=dijkstra(m,x).w;
      if(w.some((q,i)=>q!==v[i]))throw Error('independent full compact label array');
      u.check++;
      if(value===u.Cmin&&!u.Cpr||H===u.Hmin&&!u.Hpr){
       const z=statsFrom(m,x,w);if(z){
        if(z.C!==value)throw Error('genuine max includes every primitive');
        if(value===u.Cmin&&!u.Cpr)u.Cpr={z,certificate:direct(z,true)};
        if(H===u.Hmin&&!u.Hpr)u.Hpr={z,certificate:direct(z,true)};
       }
      }
     }
    }
   }
  }
 }
 const out=Object.values(o);
 for(const u of out)if(u.count!==u.physical||u.cheapCut+u.degreeCut+u.eval!==u.count)throw Error('all physical ordered support counts');
 return {chains:out,allExact:out.every(u=>u.Cpr&&u.Hpr)};
}

function m50DisjointScopes(target){
 const m=50,ans=[],U=[];for(let i=1;i<m;i++)if(gcd(i,m)===1)U.push(i);
 const key=R=>((R[0]*m+R[1])*m+R[2])*m+R[3];
 for(const p of target){
  const g=p.chain[0],rank=p.chain.indexOf(1)+1,H=U.filter(u=>u*g%m===g),r={chain:p.chain,roles:0,last:0,order2:0,soleOdd:0,shared:0,mesh:0,reps:0,kernel:H.length,sharedMesh:0};
  for(let b=1;b<m;b++)if(b!==g)for(let c=rank===1?b+1:1;c<m;c++)if(c!==g&&c!==b)for(let d=rank<=2?c+1:1;d<m;d++)if(d!==g&&d!==b&&d!==c){
   const R=[g,b,c,d];let h=m,ok=true;for(let j=0;j<4;j++)if((h=gcd(h,R[j]))!==p.chain[j]){ok=false;break;}
   if(!ok)continue;r.roles++;
   if(rank===4){r.last++;continue;}
   if(g===25){r.order2++;continue;}
   if(R.filter(x=>x%2===1).length===1){r.soleOdd++;continue;}
   if(g===10&&rank===3&&p.chain[1]===10&&c%10===d%10){r.shared++;continue;}
   r.mesh++;
   if(rank>=2&&new Set(R.slice(rank-1).map(x=>x%p.chain[rank-2])).size<5-rank)r.sharedMesh++;
   const k=key(R);
   const V=H.map(u=>{const T=R.map(x=>x*u%m);if(rank===2&&T[2]>T[3])[T[2],T[3]]=[T[3],T[2]];return key(T);});
   if(k===Math.min(...V)){
    if(new Set(V).size!==H.length)throw Error('prefix fixes unit');r.reps++;
   }
  }
  if(r.roles!==p.role||r.roles!==r.last+r.order2+r.soleOdd+r.shared+r.mesh||r.mesh!==r.reps*r.kernel)throw Error('exact m50 disjoint scopes');
  ans.push(r);
 }
 return ans;
}
const I=all50OrderedChains(),C=m50CompactByChain(I),scopes=m50DisjointScopes(I.rows);
if(I.rows.length!==19||I.markedRoles!==275021||I.fullOrders!==4827000||!C.allExact||scopes.reduce((a,b)=>a+b.mesh,0)!==137672||scopes.reduce((a,b)=>a+b.reps,0)!==67352)throw Error('m50 proof partition denominator');
console.log(JSON.stringify({I,C,scopes}));
