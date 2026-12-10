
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


function composite44Compact(){
 const m=44,N=44n,Mask=(1n<<N)-1n,masks=Array.from({length:m},(_,i)=>1n<<BigInt(i));
 const units=Array.from({length:m-1},(_,i)=>i+1).filter(x=>gcd(x,m)===1),gs=[1,2,4,11,22],tables={},byG={};
 let check=0;
 function word(R){
    const Q=new Uint8Array(m),d=new Int8Array(m),X=R.map(BigInt);d.fill(-1);d[0]=0;let n=1,D=0;
    for(let i=0;i<n;i++)for(const t of R){const r=(Q[i]+t)%m;if(d[r]>=0)continue;d[r]=d[Q[i]]+1;D=Math.max(D,d[r]);Q[n++]=r;}
    if(n!==m)throw Error('composite gcd-one');
    let p=1n,k=0,ct=1;
    while(p!==Mask){
      let q=p;for(const r of X)q|=((p<<r)|(p>>(N-r)))&Mask;
      if(q===p)throw Error('composite independent bitset stalled');
      const z=q^p;k++;
      for(let i=0;i<m;i++)if((z&masks[i])!==0n){if(d[i]!==k)throw Error('composite independent first-arrival array');ct++;}
      p=q;
    }
    if(k!==D||ct!==m)throw Error('composite diameter disagreement');
    check+=ct;return D;
 }
 for(const g of gs){
   const tab=new Map(),hist={};let min=Infinity;
   for(let a=1;a<m-2;a++)if(a!==g)for(let b=a+1;b<m-1;b++)if(b!==g)for(let c=b+1;c<m;c++)if(c!==g){
     if(gcd(gcd(gcd(g,a),b),c)!==1)continue;
     const D=word([g,a,b,c]);tab.set([a,b,c].join(),D);min=Math.min(min,D);hist[D]=(hist[D]??0)+1;
   }
   tables[g]=tab;byG[g]={g,normalized:tab.size,degreeMin:min,hist,physical:0,invalidSupport:0,evals:0,degreeExcluded:0,best:null,ties:0,firstPhysicalMarks:0};
 }
 function add(w,X,r){
   const g=gcd(r,m),d=m/g,q=new Float64Array(m);
   for(let h=0;h<g;h++){
     let x=h,v=Infinity,c=0;
     for(let i=0;i<2*d;i++,c+=X){
       const z=w[x]-c;if(z<v)v=z;if(i>=d)q[x]=v+c;x=(x+r)%m;
     }
   }
   return q;
 }
 const marks=[];
 for(let a=1;a<m;a++){
   const g=gcd(a,m),u=units.find(u=>u*a%m===g);if(!u)throw Error('composite normalization lift');
   const S=byG[g];S.firstPhysicalMarks++;
   const A=m+a,d=m/g,P=new Float64Array(m);P.fill(Infinity);for(let j=0;j<d;j++)P[j*a%m]=A*j;
   const row={a,g,evals:0,exclude:0,physical:0};
   for(let r=1;r<m-2;r++)if(r!==a)for(let s=r+1;s<m-1;s++)if(s!==a)for(let t=s+1;t<m;t++)if(t!==a){
     const key=sorted([r*u%m,s*u%m,t*u%m]).join(),D=tables[g].get(key),full=gcd(gcd(gcd(g,r),s),t)===1;
     if(full!==(D!==undefined))throw Error('actual vs normalized generator gcd');
     if(!full){S.invalidSupport++;continue;}
     S.physical++;row.physical++;
     if(S.best&&D*A>S.best.C){S.degreeExcluded++;row.exclude++;continue;}
     const G=[r,s,t].map(x=>A+(x-a+m)%m);
     let w=P;for(let i=0;i<3;i++)w=add(w,G[i],[r,s,t][i]);
     const y=dijkstra(m,[A,...G]).w;
     if(y.some((x,i)=>x!==w[i]))throw Error('actual independent coset-array replay');
     let C=0,V=0;for(const x of w){C=Math.max(C,x);V+=x;}
     if(C<D*A)throw Error('actual compact degree floor');
     const c=C-m+1,j=V/m-(m-1)/2,n=c-j,W=5*n-c,z={a,g,R:[r,s,t],normalized:key,A:sorted([A,...G]),D,C,c,gaps:j,n,W,S:V};
     if(!S.best||C<S.best.C){S.best=z;S.ties=1;}else if(C===S.best.C)S.ties++;
     S.evals++;row.evals++;
   }
   marks.push(row);
 }
 for(const g of gs){
   const s=byG[g],a=s.best,q=profile(m,a.A);
   if(s.physical!==s.normalized*s.firstPhysicalMarks||s.evals+s.degreeExcluded!==s.physical||!q||q.C!==a.C||q.W!==a.W)throw Error('composite exact volume');
   s.proof={z:q,membership:direct(q,true)};
 }
 const global=gs.map(g=>byG[g]).sort((a,b)=>a.best.C-b.best.C)[0].best;
 return {m,check,gs,byG,marks,global};
}

function composite44Ranks(){
 const m=44,gs=[1,2,4,11,22],out={};
 for(const g of gs){
   const ordered=[0,0,0,0,0],normalized=[0,0,0,0,0];
   for(let a=1;a<m;a++)if(a!==g)for(let b=1;b<m;b++)if(b!==g&&b!==a)for(let c=1;c<m;c++)if(c!==g&&c!==a&&c!==b){
     const R=[g,a,b,c];let d=m,i=0;
     while(i<4&&d!==1){d=gcd(d,R[i]);i++;}
     if(d!==1)continue;
     ordered[i]++;
     if(i===1&&a<b&&b<c||i===2&&b<c||i===3||i===4&&a<b)normalized[i]++;
   }
   const factor=[0,6,2,1,2];for(let i=1;i<=4;i++)if(ordered[i]!==factor[i]*normalized[i])throw Error('independent rank quotient by within-role order');
   out[g]={ordered,normalized};
 }
 return out;
}

function unboundedCheapestCapWitness(){
 const out=[];
 for(const k of [2,17,300]){
   const A=44*k+1,z=profile(44,[46,48,50,A]);
   if(!z||z.C!==A+350||z.apSum!==8316+22*A||z.W!==(3*A+781)/2)throw Error('exact composite unbounded-cap witness');
   const d=direct(z,true),t=Array.from({length:22},(_,r)=>22*Math.ceil(r/3)+r);
   for(let r=0;r<22;r++){
      if(d.w[2*r]!==2*t[r]||d.w[(2*r+A)%44]!==2*t[r]+A)throw Error('exact parity Apéry arrays');
   }
   out.push({k,z,d});
 }
 const w=dijkstra(44,[46,48,50]).w;
 if(Array.from(w).some((x,r)=>Number.isFinite(x)!==(r%2===0)))throw Error('expected unreachable odd labels');
 return {unreachableOddResidues:22,out};
}

const compact=composite44Compact(),ranks=composite44Ranks(),witness=unboundedCheapestCapWitness();
if(compact.global.C!==219||compact.check!==2375120||compact.gs.reduce((z,g)=>z+compact.byG[g].physical,0)!==469700||witness.unreachableOddResidues!==22||ranks[2].normalized[2]!==18040)throw Error('m44 composite exact support and cap proof');
console.log(JSON.stringify({compact,ranks,witness},null,2));
