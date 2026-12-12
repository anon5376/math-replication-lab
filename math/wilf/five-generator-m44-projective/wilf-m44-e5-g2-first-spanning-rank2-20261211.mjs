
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

function composite44RankTwo(g=2,num=1,den=3,bits=8,budget=5000000,first=1,last=43){
 const m=44,L=1<<bits,alpha=m*(4*den-num),beta=5*den,M=m*L+1;
 const mk=()=>({supports:0,boxes:0,points:0,mass:0,primitive:0,shrinks:0});
 const rows=[];let seen=0,obstruction=null,best=null;
 const empty=new Float64Array(m);empty.fill(Infinity);empty[0]=0;
 const cycles=Array.from({length:m},(_,r)=>{
    const h=gcd(r,m),n=m/h;
    return Array.from({length:h},(_,s)=>Uint8Array.from({length:2*n},(_,i)=>(s+i*r)%m));
 });
 function add(w,cost,r){
   const y=new Float64Array(m);
   for(const order of cycles[r]){
     const n=order.length>>1;let p=0,v=Infinity;
     for(let i=0;i<order.length;i++,p+=cost){
        const z=order[i],f=w[z]-p;if(f<v)v=f;if(i>=n)y[z]=v+p;
     }
   }
   return y;
 }
 function lower(C,w,S){
   if(alpha*C-beta*S>=0)return alpha*C-beta*S;
   let above=0,s=0;for(const z of w){above+=z>C;s+=Math.min(z,C);}
   if(alpha>=beta*above)return alpha*C-beta*s;
   const q=w.slice().sort(),k=Math.floor((m*beta-alpha+beta-1)/beta)-1,t=q[k];let v=0;
   for(const x of w)v+=Math.min(x,t);
   if(!(t>C))throw Error('composite convex quantile');
   return alpha*t-beta*v;
 }
 for(let a=first;a<=last;a++)if(a!==g&&gcd(a,g)===1){
  const stat=mk(),base=add(add(empty,L,g),L,a);
  if(base.some(x=>!Number.isFinite(x)))throw Error('rank-two prefix not full');
  for(let b=1;b<m-1;b++)if(b!==a&&b!==g)for(let c=b+1;c<m;c++)if(c!==a&&c!==g){
   const R=[g,a,b,c],A=[0,L,0,0],Cidx=[0,-1,1,2],memos=Array.from({length:16},()=>new Map()),sum=new Map();
   stat.supports++;
   function ap(mask,p){
     if(!mask)return empty;
     let s=0;for(let i=0;i<4;i++)if(mask>>i&1&&i!==1)s=s*M+p[Cidx[i]];
     let q=memos[mask].get(s);if(q)return q;
     const k=31-Math.clz32(mask);
     q=add(ap(mask^(1<<k),p),k===1?L:p[Cidx[k]],R[k]);memos[mask].set(s,q);return q;
   }
   const om=(p,i)=>ap(15^(1<<i),p)[R[i]];
   function at(p){
     const k=(p[0]*M+p[1])*M+p[2];let z=sum.get(k);if(z)return z;
     const w=ap(15,p);let C=0,S=0;for(const x of w){if(!Number.isFinite(x))throw Error('composite full prefix unreachable');C=Math.max(C,x);S+=x;}
     if(C<L)throw Error('outside cheapest subgroup needs anchor or later');
     z={C,S,w};sum.set(k,z);stat.points++;
     const a0=4*m*C-5*S,b0=m*C;if(!best||a0*best.den<best.num*b0)best={R,p,L,C,S,num:a0,den:b0};
     return z;
   }
   function witness(p,x){
     if(alpha*x.C-beta*x.S>=0)return false;
     const prices=[p[0],L,p[1],p[2]],v=R.map((_,i)=>om(p,i));
     if(v.some((x,i)=>x<=prices[i]))return false;
     obstruction={reason:'strict virtual primitive below floor',R,p,L,omit:v.map(y=>Number.isFinite(y)?y:null),C:x.C,S:x.S,w:Array.from(x.w)};
     return true;
   }
   function branch(l,u,depth){
     if(obstruction)return;
     stat.boxes++;
     if(++seen>budget){obstruction={reason:'budget',R,l,u,L};return;}
     const x=at(l);let y=at(u);
     if(witness(l,x)||witness(u,y))return;
     if(lower(x.C,y.w,y.S)>=0){stat.mass++;return;}
     const z=u.slice();let changed=false;
     for(let i=0;i<4;i++){
       const v=om(z,i),j=Cidx[i];
       if((j<0?L:l[j])>=v){stat.primitive++;return;}
       if(j>=0&&z[j]>v){z[j]=v;changed=true;stat.shrinks++;}
     }
     if(changed){u=z;y=at(u);if(witness(u,y))return;if(lower(x.C,y.w,y.S)>=0){stat.mass++;return;}}
     let i=-1;for(let j=0;j<3;j++)if(u[j]-l[j]>1&&(i<0||(u[j]-l[j])*(l[i]+L)>(u[i]-l[i])*(l[j]+L)))i=j;
     if(i<0){obstruction={reason:'unresolved mesh',R,l,u,L};return;}
     const p=(l[i]+u[i])>>1,lo=l.slice(),hi=u.slice();lo[i]=p;hi[i]=p;branch(l,hi,depth+1);branch(lo,u,depth+1);
   }
   branch([0,L,L],[L,base[b],base[c]],0);
   if(obstruction)break;
  }
  if(!obstruction&&(stat.supports!==820||stat.boxes!==2*(stat.mass+stat.primitive)-stat.supports))throw Error('actual rank-two ordered support coverage');
  rows.push({anchor:a,...stat});if(obstruction)break;
 }
 const total=rows.reduce((p,q)=>{for(const k of Object.keys(p))p[k]+=q[k];return p;},mk());
 return {m,g,num,den,bits,budget,total,best,obstruction,rows};
}
const r=composite44RankTwo(2,1,3,8,12000000,1,43);
if(r.obstruction||r.total.supports!==18040||r.total.boxes!==10588414||r.total.points!==8704844||r.total.mass!==4720677||r.total.primitive!==582550||r.total.shrinks!==362569)throw Error('complete composite rank-two cover');
console.log(JSON.stringify(r,null,2));
