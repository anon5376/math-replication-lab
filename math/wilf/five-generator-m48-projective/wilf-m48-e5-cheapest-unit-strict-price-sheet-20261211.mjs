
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


function composite48UnitCover(chain,C0,H0,K=79,bits=8,budget=12000000){
 const g=chain[0],rank=chain.indexOf(1)+1;
 const m=48,L=2**bits,M=m*L+1,cheap0=m+g,axis=rank-1;
 const kr=m*(4*C0-K),br=5*C0,ka=(4*m)*H0,ba=5*H0,kc=(4*m)*cheap0,bc=5*cheap0;
 const mk=()=>({supports:0,boxes:0,points:0,ratio:0,physical:0,cheap:0,primitive:0,empty:0,shrinks:0,checks:0});
 let best=null,obstruction=null,seen=0;const rows={};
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
 function dijkstra44(R,X,omit=-1){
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
 function countRank(R){let h=m;for(let i=0;i<4;i++)if((h=gcd(h,R[i]))===1)return i+1;return 0;}
 function role(R){
  const h=R.slice(0,axis).reduce(gcd,m),key=h+':'+R[axis],s=rows[key]??(rows[key]=mk());s.supports++;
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
   if(dijkstra44(R,X).some((a,i)=>a!==q.w[i]))throw Error('independent full virtual label');
   for(let j=0;j<4;j++)if(dijkstra44(R,X,j)[R[j]]!==om(p,j))throw Error('independent omitted virtual label');
   s.checks++;
  }
  if(s.supports%91===1)for(const p of [lo0,hi0,lo0.map((r,j)=>(r+hi0[j])>>1)])verify(p);
  function bad(p,q){
   const B=(4*m)*q.D-5*q.S,ratio=C0*B-m*K*q.D,physical=H0*B-m*K*L,cheap=cheap0*B-m*K*p[0];
   if(ratio>=0||physical>=0||rank>1&&cheap>=0)return false;
   const X=R.map((_,j)=>v(p,j)),omit=R.map((_,j)=>om(p,j));
   if(omit.some((x,j)=>x<=X[j]))return false;
   verify(p);obstruction={reason:'strictly primitive virtual point defeating all scores',R,p,L,D:q.D,S:q.S,ratio,physical,cheap,X,omit:Array.from(omit,x=>Number.isFinite(x)?x:null),w:Array.from(q.w),strictOrder:X.every((x,i)=>x>0&&(!i||x>X[i-1]))};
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
  if(!ok)continue;role(R);if(obstruction)break outer;
 }
 const total=Object.values(rows).reduce((p,s)=>{for(const k of Object.keys(p))p[k]+=s[k];return p;},mk());
 const counts={"1-1-1-1":15180};
 if(!obstruction){
  if(total.supports!==counts[chain.join('-')])throw Error('complete role support ledger');
  for(const r of Object.values(rows))if(r.boxes!==2*(r.ratio+r.physical+r.cheap+r.primitive+r.empty)-r.supports)throw Error('full binary mesh leaf coverage');
 }
 return {m,g,rank,chain,C0,H0,K,bits,total,best,obstruction,rows};
}

function m48UnitAffineControl(){
 const m=48,R=[1,4,13,32],qu=[0],d=Array(m).fill(-1),v=Array(m).fill(Infinity);d[0]=0;v[0]=0;
 for(let j=0;j<qu.length;j++)for(const a of R){
  const r=(qu[j]+a)%m;if(d[r]<0){d[r]=d[qu[j]]+1;qu.push(r);}
  if(d[r]===d[qu[j]]+1)v[r]=Math.min(v[r],v[qu[j]]+a);
 }
 const D=Math.max(...d),T=d.reduce((a,b)=>a+b,0),H=Math.max(...v.filter((a,i)=>d[i]===D)),R0=v.reduce((a,b)=>a+b,0);
 if(D!==4||T!==139)throw Error('degree record control');
 const cases=[];for(const k of [3,10,100,500]){
  const P=R.map(a=>m*k+a),z=profile(m,P),p=direct(z,true);
  if(p.w.some((y,i)=>y!==m*k*d[i]+v[i])||z.C!==m*k*D+H||z.apSum!==m*k*T+R0)throw Error('true affine labels');
  cases.push({k,z,p});
 }return {R,D,T,H,R0,cases};
}
const r=composite48UnitCover([1,1,1,1],263,49),x=r.total;
if(r.obstruction||x.supports!==15180||x.boxes!==4336008||x.ratio!==1606624||x.physical!==455191||x.primitive!==113779||x.checks!==501)throw Error('complete unit exact mesh');
console.log(JSON.stringify({cover:r,control:m48UnitAffineControl()}));
