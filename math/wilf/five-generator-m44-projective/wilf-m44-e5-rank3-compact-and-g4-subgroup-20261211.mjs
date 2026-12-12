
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


function m44ThirdRankCompact(g){
 const m=44,cycle=Array.from({length:m},(_,r)=>{
   const h=gcd(r,m),n=m/h;
   return Array.from({length:h},(_,s)=>Uint8Array.from({length:2*n},(_,i)=>(s+i*r)%m));
 });
 const init=new Float64Array(m);init.fill(Infinity);init[0]=0;
 function add(w,X,r){
   const q=new Float64Array(m);
   for(const z of cycle[r]){
     const n=z.length>>1;let v=Infinity,c=0;
     for(let j=0;j<z.length;j++,c+=X){const i=z[j],u=w[i]-c;if(u<v)v=u;if(j>=n)q[i]=c+v;}
   }
   return q;
 }
 function degree(R){
   const q=new Uint8Array(m),dist=new Int8Array(m);dist.fill(-1);dist[0]=0;
   let n=1,D=0;
   for(let i=0;i<n;i++)for(const r of R){
      const t=(q[i]+r)%m;if(dist[t]>=0)continue;dist[t]=dist[q[i]]+1;n++;q[n-1]=t;D=Math.max(D,dist[t]);
   }
   if(n!==m)throw Error('anchored ordered group generates');
   return D;
 }
 let best=null,proof=null,equals=0;const ledgers=[];
 for(let a=1;a<m;a++)if(gcd(a,m)===g){
   const A=m+a,P=add(init,A,a),row={a,supports:0,shortestLowerOmitted:0,evals:0,primitiveAtEqual:0};
   for(let b=g;b<m;b+=g)if(b!==a){
      const B=A+(b-a+m)%m,Q=add(P,B,b);
      for(let c=1;c<m;c++)if(gcd(c,g)===1){
        const C=B+(c-b+m)%m,S=add(Q,C,c);
        for(let d=1;d<m;d++)if(d!==a&&d!==b&&d!==c){
          row.supports++;const R=[a,b,c,d],D=degree(R);
          if(best&&D*A>best.C){row.shortestLowerOmitted++;continue;}
          const E=C+(d-c+m)%m,X=[A,B,C,E],w=add(S,E,d),y=dijkstra(m,X).w;
          if(w.some((v,i)=>v!==y[i]))throw Error('ordered compact actual arrays');
          row.evals++;
          let bound=0,V=0;for(const x of w){bound=Math.max(bound,x);V+=x;}
          if(!best||bound<best.C){
             best={C:bound,a,R,X,D,V};proof=null;equals=0;
          }
          if(bound===best.C){
             const z=statsFrom(m,X,w);
             if(z){row.primitiveAtEqual++;equals++;if(!proof)proof={z,d:direct(z,true)};}
          }
        }
      }
   }
   if(row.supports!==row.shortestLowerOmitted+row.evals)throw Error('ordered actual coverage');
   ledgers.push(row);
 }
 const total=ledgers.reduce((p,r)=>{for(const [k,v] of Object.entries(r))if(k!=='a')p[k]=(p[k]??0)+v;return p;},{});
 if(!proof||proof.z.C!==best.C)throw Error('no proven genuine minimizer at the ordered compact lower bound');
 return {m,g,firstFullRank:3,total,ledgers,best,proof,compactPrimitiveTies:equals};
}

function m44G4Rank3LastInSubgroup(){
 const m=11,mask=(1n<<11n)-1n;let n=0,max=0;
 for(let a=1;a<m-1;a++)for(let b=a+1;b<m;b++){
   const Q=new Uint8Array(m),d=new Int8Array(m);d.fill(-1);d[0]=0;let u=1,D=0;
   for(let i=0;i<u;i++)for(const s of [a,b]){const v=(Q[i]+s)%m;if(d[v]>=0)continue;d[v]=d[Q[i]]+1;D=Math.max(D,d[v]);Q[u++]=v;}
   let bits=1n,j=0;
   const rot=(x,s)=>((x<<BigInt(s))|(x>>BigInt(m-s)))&mask;
   while(bits!==mask){const x=bits|rot(bits,a)|rot(bits,b);if(x===bits)throw Error('unreached exact subgroup');bits=x;j++;}
   if(u!==m||j!==D)throw Error('independent cheap subgroup diameter');n++;max=Math.max(max,D);
 }
 const z=profile(44,[48,52,55,56]),d=direct(z,true);
 if(n!==45||max!==5||!z||z.W<117||176*(2*z.W+129)<238*z.C)throw Error('analytic subgroup slice witness');
 return {subgroupPairs:n,maximumUnweightedSubgroupDiameter:max,markedAssignments:9*22*8,z,d};
}

const g2=m44ThirdRankCompact(2),g4=m44ThirdRankCompact(4),inSubgroup=m44G4Rank3LastInSubgroup();
if(g2.best.C!==238||g2.total.supports!==176000||g2.total.evals!==9565||g4.best.C!==267||g4.total.supports!==79200||g4.total.evals!==8216||inSubgroup.maximumUnweightedSubgroupDiameter!==5)throw Error('rank3 physical proof');
console.log(JSON.stringify({g2,g4,inSubgroup},null,2));
