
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


function m50ResidualOrbitCover(chain,C0,H0,expected,K=82,bits=8,budget=12000000){
 const g=chain[0],rank=chain.indexOf(1)+1;
 const m=50,L=2**bits,M=m*L+1,cheap0=m+g,axis=rank-1;
 const units=[];for(let u=1;u<m;u++)if(gcd(u,m)===1)units.push(u);
 const kernel=units.filter(u=>u*g%m===g);
 function roleKey(R){return ((R[0]*m+R[1])*m+R[2])*m+R[3];}
 function image(R,u){const S=R.map(r=>r*u%m);if(rank===2&&S[2]>S[3])[S[2],S[3]]=[S[3],S[2]];return S;}
 const kr=m*(4*C0-K),br=5*C0,kc=(4*m)*cheap0,bc=5*cheap0;
 const mk=()=>({supports:0,represented:0,shared:0,boxes:0,points:0,ratio:0,physical:0,cheap:0,middle:0,primitive:0,empty:0,shrinks:0,checks:0,rotatedChecks:0,raisedAnchor:0});
 let best=null,obstruction=null,seen=0,raw=0;const rows={};
 const empty=new Float64Array(m);empty.fill(Infinity);empty[0]=0;
 const cycle=Array.from({length:m},(_,r)=>{
  const h=gcd(r,m),n=m/h;
  return Array.from({length:h},(_,s)=>Uint8Array.from({length:2*n},(_,i)=>(s+i*r)%m));
 });
 function add(w,r,c){
  const q=new Float64Array(m);
  for(const z of cycle[r]){
   let d=Infinity,s=0;
   for(let k=0;k<z.length;k++,s+=c){const i=z[k],v=w[i]-s;if(v<d)d=v;if(k>=z.length/2)q[i]=d+s;}
  }
  return q;
 }
 // Alternative exact residue labels, including zero weights and unreachable vertices.
 function independentDijkstra(R,X,omit=-1){
  const d=new Float64Array(m),v=new Uint8Array(m);d.fill(Infinity);d[0]=0;
  for(let k=0;k<m;k++){
   let r=-1;for(let i=0;i<m;i++)if(!v[i]&&Number.isFinite(d[i])&&(r<0||d[i]<d[r]))r=i;
   if(r<0)break;v[r]=1;
   for(let j=0;j<4;j++)if(j!==omit){const s=(r+R[j])%m,c=d[r]+X[j];if(c<d[s])d[s]=c;}
  }
  return d;
 }
 function lower(D,w,S,a,b){
  if(a*D>=b*S)return a*D-b*S;
  let n=0,c=0;for(const v of w){n+=v>D;c+=Math.min(v,D);}
  if(a>=b*n)return a*D-b*c;
  const t=w.slice().sort()[Math.floor((m*b-a+b-1)/b)-1];let q=0;
  if(!(t>D))throw Error('clipped convex exact turning point');
  for(const x of w)q+=Math.min(x,t);return a*t-b*q;
 }
 function role(R,n){
  const h=R.slice(0,axis).reduce(gcd,m),key=h+':'+R[axis],s=rows[key]??(rows[key]=mk());s.supports++;s.represented+=n;
  if(new Set(R.slice(axis).map(r=>r%h)).size<4-axis)s.shared++;
  // Least increasing physical lifts of each fixed marked prefix over every possible unit map back.
  const minima=Array(rank).fill(Infinity);
  for(const u of units){
    let r=R[0]*u%m,A=m+r;minima[0]=Math.min(minima[0],A);
    for(let j=1;j<rank;j++){
     const b=R[j]*u%m;A+=(b-r+m)%m;r=b;minima[j]=Math.min(minima[j],A);
    }
  }
  const h0=Math.max(H0,minima[axis]),ka=4*m*h0,ba=5*h0,b0=rank===3?minima[1]:0,kb=4*m*b0,bb=5*b0;
  s.raisedAnchor+=h0>H0;
  const ix=Array.from({length:4},(_,j)=>j===axis?-1:j<axis?j:j-1);
  const lo0=ix.filter(x=>x>=0).map((_,j)=>j<axis?0:L),hi0=lo0.slice();
  let base=empty;for(let j=0;j<=axis;j++)base=add(base,R[j],L);
  if(base.some(x=>!Number.isFinite(x)))throw Error('first full prefix');
  for(let j=0;j<3;j++)hi0[j]=j<axis?L:base[R[j+1]];
  const memo=Array.from({length:16},()=>new Map()),summary=new Map();
  const v=(p,j)=>j===axis?L:p[ix[j]];
  function ap(mask,p){
   if(!mask)return empty;
   let k=0;for(let j=0;j<4;j++)if(j!==axis&&(mask>>j&1))k=k*M+p[ix[j]];
   let w=memo[mask].get(k);if(w)return w;
   const j=31-Math.clz32(mask);
   w=add(ap(mask^(1<<j),p),R[j],v(p,j));memo[mask].set(k,w);return w;
  }
  const om=(p,j)=>ap(15^(1<<j),p)[R[j]];
  function at(p){
   const k=(p[0]*M+p[1])*M+p[2];let q=summary.get(k);if(q)return q;
   const w=ap(15,p);let D=0,S=0;
   for(const x of w){if(!Number.isFinite(x))throw Error('unreachable full label');D=Math.max(D,x);S+=x;}
   if(D<L)throw Error('outside pre-anchor subgroup needs anchor or dearer');
   q={D,S,w};summary.set(k,q);s.points++;
   const a=(4*m)*D-5*S,b=m*D;if(!best||a*best.den<best.num*b)best={R,p:p.slice(),L,D,S,num:a,den:b};
   return q;
  }
  function verify(p){
   const X=R.map((_,j)=>v(p,j)),q=at(p);
   if(independentDijkstra(R,X).some((a,i)=>a!==q.w[i]))throw Error('independent full virtual label');
   for(let j=0;j<4;j++)if(independentDijkstra(R,X,j)[R[j]]!==om(p,j))throw Error('independent omitted virtual label');
   s.checks++;
   const u=kernel[kernel.length-1],S=R.map(r=>r*u%m),w=independentDijkstra(S,X);
   for(let r=0;r<m;r++)if(w[r*u%m]!==q.w[r])throw Error('rotation must reindex labels, not prices');
   for(let i=0;i<4;i++)if(independentDijkstra(S,X,i)[S[i]]!==om(p,i))throw Error('omitted caps must reindex under stabilizer');
   s.rotatedChecks++;
  }
  if(s.supports%91===1)for(const p of [lo0,hi0,lo0.map((r,j)=>(r+hi0[j])>>1)])verify(p);
  function bad(p,q){
   const B=(4*m)*q.D-5*q.S,ratio=C0*B-m*K*q.D,physical=h0*B-m*K*L,cheap=cheap0*B-m*K*p[0],middle=b0*B-m*K*p[1];
   if(ratio>=0||physical>=0||rank>1&&cheap>=0||rank===3&&middle>=0)return false;
   const X=R.map((_,j)=>v(p,j)),omit=R.map((_,j)=>om(p,j));
   if(omit.some((x,j)=>x<=X[j]))return false;
   verify(p);obstruction={reason:'strictly primitive virtual point defeating all scores',R,p,L,D:q.D,S:q.S,ratio,physical,cheap,middle,h0,b0,X,omit:Array.from(omit,x=>Number.isFinite(x)?x:null),w:Array.from(q.w),strictOrder:X.every((x,i)=>x>0&&(!i||x>X[i-1]))};
   return true;
  }
  function clip(l,u){
   l=l.slice();u=u.slice();
   // All earlier positions are physically ordered. Later positions in rank 2
   // are residue-sorted, and hence have no price ordering constraint.
   for(let j=1;j<axis;j++)l[j]=Math.max(l[j],l[j-1]);
   for(let j=axis-2;j>=0;j--)u[j]=Math.min(u[j],u[j+1]);
   return l.some((x,j)=>x>u[j])?null:[l,u];
  }
  function cert(q,p,u){
   if(lower(q.D,p.w,p.S,kr,br)>=0){s.ratio++;return true;}
   if(lower(q.D,p.w,p.S,ka,ba)>=m*K*L){s.physical++;return true;}
   if(rank>1&&lower(q.D,p.w,p.S,kc,bc)>=m*K*u[0]){s.cheap++;return true;}
   if(rank===3&&lower(q.D,p.w,p.S,kb,bb)>=m*K*u[1]){s.middle++;return true;}
   return false;
  }
  function box(l,u){
   if(obstruction)return;s.boxes++;
   if(++seen>budget){obstruction={reason:'budget',R,l,u,L};return;}
   const q=clip(l,u);if(!q){s.empty++;return;}[l,u]=q;
   const x=at(l);let y=at(u);
   if(bad(l,x)||bad(u,y)||cert(x,y,u))return;
   const z=u.slice();let ch=false;
   for(let j=0;j<4;j++){
    const t=om(z,j),i=ix[j];
    if(v(l,j)>=t){s.primitive++;return;}
    if(i>=0&&t<z[i]){z[i]=t;ch=true;s.shrinks++;}
   }
   if(ch){
    const t=clip(l,z);if(!t){s.empty++;return;}[l,u]=t;y=at(u);
    if(bad(u,y)||cert(x,y,u))return;
   }
   let i=-1;for(let j=0;j<3;j++)if(u[j]-l[j]>1&&(i<0||(u[j]-l[j])*(l[i]+L)>(u[i]-l[i])*(l[j]+L)))i=j;
   if(i<0){obstruction={reason:'finite mesh unresolved',R,l,u,L,lo:at(l),hi:at(u)};verify(l);verify(u);return;}
   const t=(l[i]+u[i])>>1,lo=l.slice(),hi=u.slice();lo[i]=t;hi[i]=t;box(l,hi);box(lo,u);
  }
  box(lo0,hi0);
 }
 outer:for(let b=1;b<m;b++)if(b!==g)for(let c=rank===1?b+1:1;c<m;c++)if(c!==g&&c!==b)for(let d=rank<=2?c+1:1;d<m;d++)if(d!==g&&d!==b&&d!==c){
  const R=[g,b,c,d];let h=m,ok=true;
  for(let j=0;j<4;j++)if((h=gcd(h,R[j]))!==chain[j]){ok=false;break;}
  if(!ok||R.filter(v=>v%2===1).length===1||g===10&&rank===3&&chain[1]===10&&R[2]%10===R[3]%10)continue;raw++;
  const k=roleKey(R),A=kernel.map(u=>roleKey(image(R,u)));
  if(k!==Math.min(...A))continue;
  const n=new Set(A).size;if(n!==kernel.length)throw Error('first-spanning stabilizer must act freely');
  role(R,n);if(obstruction)break outer;
 }
 const total=Object.values(rows).reduce((p,s)=>{for(const k of Object.keys(p))p[k]+=s[k];return p;},mk());
 if(!obstruction){
  if(raw!==expected||total.represented!==expected||total.supports*kernel.length!==raw)throw Error('complete orbit and marked role coverage');
  for(const r of Object.values(rows))if(r.boxes!==2*(r.ratio+r.physical+r.cheap+r.middle+r.primitive+r.empty)-r.supports)throw Error('full binary mesh leaf coverage');
 }
 return {m,g,rank,chain,C0,H0,K,bits,kernel,raw,total,best,obstruction,rows};
}

function m50LowRatioSector(){
 const m=50,R=[1,5,26,46],P=[128,128,253,128];
 const d=Array(m).fill(Infinity),v=Array(m).fill(Infinity),seen=Array(m).fill(false);d[0]=v[0]=0;
 for(let j=0;j<m;j++){
  let a=-1;for(let r=0;r<m;r++)if(!seen[r]&&(a<0||d[r]<d[a]||d[r]===d[a]&&v[r]<v[a]))a=r;
  seen[a]=true;
  for(let i=0;i<4;i++){
   const r=(a+R[i])%m,x=d[a]+P[i],y=v[a]+R[i];
   if(x<d[r]||x===d[r]&&y<v[r]){d[r]=x;v[r]=y;}
  }
 }
 const D=Math.max(...d),V=d.reduce((a,b)=>a+b,0),H=Math.max(...v.filter((_,i)=>d[i]===D)),T=v.reduce((a,b)=>a+b,0);
 if(D!==640||V!==23120||Math.max(...v)>=250)throw Error('fixed virtual low normalized control');
 const out=[];
 for(const k of [5,17,100]){
  const A=sorted(R.map((r,i)=>m*k*P[i]+r)),z=profile(m,A),raw=direct(z,true);
  if(raw.w.some((a,r)=>a!==m*k*d[r]+v[r])||z.C!==m*k*D+H||z.apSum!==m*k*V+T||5*z.W>=2*z.c)throw Error('explicit positive low-ratio realization');
  out.push({k,z,raw});
 }
 return {R,P,D,V,H,T,out};
}
const expected=[{"chain":[1,1,1,1],"C0":261,"H0":51,"raw":15272,"total":{"supports":15272,"represented":15272,"shared":0,"boxes":4813990,"points":4351915,"ratio":1768238,"physical":521038,"cheap":0,"middle":0,"primitive":125355,"empty":0,"shrinks":359519,"checks":504,"rotatedChecks":504,"raisedAnchor":0}},{"chain":[2,1,1,1],"C0":287,"H0":53,"raw":20700,"total":{"supports":20700,"represented":20700,"shared":20700,"boxes":10144962,"points":8601160,"ratio":3501688,"physical":157172,"cheap":596178,"middle":0,"primitive":827793,"empty":0,"shrinks":443531,"checks":750,"rotatedChecks":750,"raisedAnchor":19872}},{"chain":[2,2,1,1],"C0":287,"H0":55,"raw":13800,"total":{"supports":13800,"represented":13800,"shared":13800,"boxes":5917708,"points":4819766,"ratio":2440755,"physical":16768,"cheap":234454,"middle":13872,"primitive":259905,"empty":0,"shrinks":162545,"checks":525,"rotatedChecks":525,"raisedAnchor":13776}},{"chain":[5,1,1,1],"C0":299,"H0":56,"raw":38180,"total":{"supports":7636,"represented":38180,"shared":3856,"boxes":1803250,"points":1607545,"ratio":716351,"physical":24100,"cheap":123088,"middle":0,"primitive":41904,"empty":0,"shrinks":79364,"checks":264,"rotatedChecks":264,"raisedAnchor":6808}},{"chain":[5,5,1,1],"C0":314,"H0":61,"raw":12960,"total":{"supports":2592,"represented":12960,"shared":512,"boxes":131948,"points":120103,"ratio":50309,"physical":889,"cheap":13243,"middle":1212,"primitive":1617,"empty":0,"shrinks":2192,"checks":108,"rotatedChecks":108,"raisedAnchor":2546}},{"chain":[10,1,1,1],"C0":309,"H0":61,"raw":16560,"total":{"supports":3312,"represented":16560,"shared":872,"boxes":298758,"points":278970,"ratio":115667,"physical":8102,"cheap":25667,"middle":0,"primitive":1599,"empty":0,"shrinks":8377,"checks":120,"rotatedChecks":120,"raisedAnchor":2484}},{"chain":[10,2,1,1],"C0":325,"H0":63,"raw":12000,"total":{"supports":2400,"represented":12000,"shared":2400,"boxes":307286,"points":259499,"ratio":113271,"physical":456,"cheap":36750,"middle":277,"primitive":4089,"empty":0,"shrinks":7096,"checks":150,"rotatedChecks":150,"raisedAnchor":2376}},{"chain":[10,5,1,1],"C0":331,"H0":66,"raw":7000,"total":{"supports":1400,"represented":7000,"shared":280,"boxes":52936,"points":48563,"ratio":21473,"physical":361,"cheap":4687,"middle":647,"primitive":0,"empty":0,"shrinks":220,"checks":60,"rotatedChecks":60,"raisedAnchor":1376}},{"chain":[10,10,1,1],"C0":425,"H0":71,"raw":1200,"total":{"supports":240,"represented":1200,"shared":0,"boxes":2976,"points":3098,"ratio":1518,"physical":14,"cheap":76,"middle":0,"primitive":0,"empty":0,"shrinks":0,"checks":12,"rotatedChecks":12,"raisedAnchor":220}}];const results=[];for(const q of expected){const r=m50ResidualOrbitCover(q.chain,q.C0,q.H0,q.raw);if(r.obstruction||JSON.stringify(r.total)!==JSON.stringify(q.total))throw Error('exact m50 price sheet '+q.chain);results.push(r);}
console.log(JSON.stringify({results,affine:m50LowRatioSector()}));
