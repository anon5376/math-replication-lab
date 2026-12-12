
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


function m44FourthRankCompact(g){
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
      for(let c=g;c<m;c+=g)if(c!==a&&c!==b){
        const C=B+(c-b+m)%m,S=add(Q,C,c);
        for(let d=1;d<m;d++)if(gcd(d,g)===1){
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
 return {m,g,firstFullRank:4,total,ledgers,best,proof,compactPrimitiveTies:equals};
}

function m44G2FourthCover(bits=8,budget=8000000){
 const m=22,L=1<<bits,alpha=484,beta=30,constant=154*L,M=2*m*L+1;
 const empty=new Float64Array(m);empty.fill(Infinity);empty[0]=0;
 const cycles=Array.from({length:m},(_,r)=>{
   const h=gcd(r,m),n=m/h;
   return Array.from({length:h},(_,s)=>Uint8Array.from({length:2*n},(_,i)=>(s+i*r)%m));
 });
 function add(w,cost,r){
   const q=new Float64Array(m);
   for(const ord of cycles[r]){
      const n=ord.length>>1;let v=Infinity,s=0;
      for(let i=0;i<ord.length;i++,s+=cost){const j=ord[i],x=w[j]-s;if(x<v)v=x;if(i>=n)q[j]=v+s;}
   }
   return q;
 }
 function direct44(R,X,omit=-1){
   const d=new Float64Array(44),used=new Uint8Array(44);d.fill(Infinity);d[0]=0;
   for(let i=0;i<44;i++){
      let r=-1;for(let j=0;j<44;j++)if(!used[j]&&Number.isFinite(d[j])&&(r<0||d[j]<d[r]))r=j;
      if(r<0)break;used[r]=1;
      for(let j=0;j<4;j++)if(j!==omit){const s=(r+R[j])%44,c=d[r]+X[j];if(c<d[s])d[s]=c;}
   }
   return d;
 }
 function bound(C,w,S){
   if(alpha*C-beta*S+constant>=0)return alpha*C-beta*S+constant;
   let k=0,s=0;for(const x of w){k+=x>C;s+=Math.min(x,C);}
   if(alpha>=beta*k)return alpha*C-beta*s+constant;
   const t=w.slice().sort()[Math.floor((m*beta-alpha+beta-1)/beta)-1];
   if(!(t>C))throw Error('projective subgroup convex turning point');
   let q=0;for(const v of w)q+=Math.min(v,t);
   return alpha*t-beta*q+constant;
 }
 let seen=0,best=null,obstruction=null;
 const mk=()=>({supports:0,boxes:0,points:0,mass:0,primitive:0,empty:0,shrinks:0,checks:0,analytic:0}),rows=[];
 for(let a=1;a<22;a+=2){
  const stat=mk();
  for(let b=2;b<=20;b++)for(let c=b+1;c<=21;c++){
   const R=[1,b,c,a],real=[2,2*b,2*c,a],memo=Array.from({length:16},()=>new Map()),summary=new Map();stat.supports++;
   function ap(mask,p){
     if(!mask)return empty;
     let k=0;for(let j=0;j<3;j++)if(mask>>j&1)k=k*M+p[j];
     let w=memo[mask].get(k);if(w)return w;
     const i=31-Math.clz32(mask);w=add(ap(mask^(1<<i),p),i===3?2*L:p[i],R[i]);memo[mask].set(k,w);return w;
   }
   const om=(p,i)=>ap(15^(1<<i),p)[R[i]];
   function at(p){
     const k=(p[0]*M+p[1])*M+p[2];let q=summary.get(k);if(q)return q;
     const w=ap(15,p);let H=0,T=0;for(const v of w){if(!Number.isFinite(v))throw Error('rank4 even subgroup');H=Math.max(H,v);T+=v;}
     q={w,H,T};summary.set(k,q);stat.points++;
     const C=H+L,S=2*T+m*L,n=176*C-5*S,d=44*C;
     if(!best||n*best.den<best.num*d)best={real,p:p.slice(),L,C,S,num:n,den:d};
     return q;
   }
   function verify(p,ax=a){
     const q=at(p),RR=[real[0],real[1],real[2],ax],P=[...p,L],d=direct44(RR,P);
     for(let j=0;j<m;j++)if(d[2*j]!==q.w[j]||d[(2*j+ax)%44]!==q.w[j]+L)throw Error('independent full rank4 distance check');
     stat.checks++;
     for(let i=0;i<3;i++)if(direct44(RR,P,i)[RR[i]]!==om(p,i))throw Error('independent rank4 omitted alternate');
     if(Number.isFinite(direct44(RR,P,3)[ax]))throw Error('omitted odd anchor must be unreachable');
   }
   if(stat.supports%31===1)for(const p of [[0,0,0],[L,L,L],[L/2,L/2,L/2]]){verify(p);verify(p,a+22);}
   function witness(p,q){
     if(alpha*q.H-beta*q.T+constant>=0)return false;
     const omit=p.map((_,i)=>om(p,i));if(omit.some((x,i)=>x<=p[i]))return false;
     verify(p);
     const C=q.H+L,S=2*q.T+m*L;
     obstruction={reason:'exact strictly primitive virtual point below floor',real,p,L,omit:omit.map(x=>Number.isFinite(x)?x:null),C,S,num:176*C-5*S,den:44*C,w:Array.from(direct44(real,[...p,L]))};return true;
   }
   function clipOrder(l,u){
     l=[l[0],Math.max(l[0],l[1]),Math.max(l[0],l[2])];u=[Math.min(...u),u[1],u[2]];
     return l.some((x,i)=>x>u[i])?null:[l,u];
   }
   function branch(l,u){
     if(obstruction)return;
     stat.boxes++;if(++seen>budget){obstruction={reason:'budget',real,l,u,L};return;}
     const v=clipOrder(l,u);if(!v){stat.empty++;return;}[l,u]=v;
     if(45*u[0]<=L){stat.analytic++;return;}
     const x=at(l);let y=at(u);
     if(witness(l,x)||witness(u,y))return;
     if(bound(x.H,y.w,y.T)>=0){stat.mass++;return;}
     const z=u.slice();let ch=false;
     for(let i=0;i<3;i++){
       const v=om(z,i);if(l[i]>=v){stat.primitive++;return;}
       if(z[i]>v){z[i]=v;ch=true;stat.shrinks++;}
     }
     if(ch){
       const t=clipOrder(l,z);if(!t){stat.empty++;return;}[l,u]=t;y=at(u);
       if(witness(u,y))return;
       if(bound(x.H,y.w,y.T)>=0){stat.mass++;return;}
     }
     let i=-1;for(let j=0;j<3;j++)if(u[j]-l[j]>1&&(i<0||u[j]-l[j]>u[i]-l[i]))i=j;
     if(i<0){obstruction={reason:'unresolved mesh',real,l,u,L};return;}
     const q=(l[i]+u[i])>>1,lo=l.slice(),hi=u.slice();lo[i]=q;hi[i]=q;branch(l,hi);branch(lo,u);
   }
   branch([0,0,0],[L,L,L]);if(obstruction)break;
  }
  if(!obstruction&&(stat.supports!==190||stat.boxes!==2*(stat.mass+stat.primitive+stat.empty+stat.analytic)-stat.supports))throw Error('rank4 subgroup-assignment cover');
  rows.push({representativeOddAnchor:a,...stat});if(obstruction)break;
 }
 const total=rows.reduce((p,q)=>{for(const [k,v] of Object.entries(q))if(k!=='representativeOddAnchor')p[k]+=v;return p;},mk());
 return {bits,budget,total,obstruction,best,rows,normalizedAssignmentsRepresented:2*total.supports};
}

const compact=m44FourthRankCompact(2),cover=m44G2FourthCover();
const t=cover.total;
if(compact.best.C!==263||compact.total.supports!==83600||compact.total.evals!==7309||
 cover.obstruction||t.supports!==2090||cover.normalizedAssignmentsRepresented!==4180||t.boxes!==9594||t.points!==11684||t.mass!==5842||t.checks!==462||
 t.boxes!==2*(t.mass+t.primitive+t.empty+t.analytic)-t.supports)throw Error('complete composite g2 rank4');
console.log(JSON.stringify({verified:true,compact,cover},null,2));
