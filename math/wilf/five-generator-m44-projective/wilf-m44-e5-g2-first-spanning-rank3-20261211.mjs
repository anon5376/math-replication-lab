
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

function composite44RankThree(g=2,num=1,den=3,bits=8,budget=10000000,first=1,last=43){
 const m=44,L=1<<bits,M=m*L+1,alpha=m*(4*den-num),beta=5*den;
 const mk=()=>({supports:0,boxes:0,points:0,mass:0,primitive:0,empty:0,shrinks:0,checks:0,analytic:0});
 const rows=[];let seen=0,obstruction=null,best=null;
 const empty=new Float64Array(m);empty.fill(Infinity);empty[0]=0;
 const cycles=Array.from({length:m},(_,r)=>{
   const h=gcd(r,m),n=m/h;
   return Array.from({length:h},(_,s)=>Uint8Array.from({length:2*n},(_,i)=>(s+i*r)%m));
 });
 function add(w,cost,r){
   const q=new Float64Array(m);
   for(const order of cycles[r]){
     const n=order.length>>1;let v=Infinity,c=0;
     for(let j=0;j<order.length;j++,c+=cost){const i=order[j],u=w[i]-c;if(u<v)v=u;if(j>=n)q[i]=c+v;}
   }
   return q;
 }
 function directVirtual(R,X,omit=-1){
   const d=new Float64Array(m),v=new Uint8Array(m);d.fill(Infinity);d[0]=0;
   for(let j=0;j<m;j++){
     let r=-1;
     for(let i=0;i<m;i++)if(!v[i]&&Number.isFinite(d[i])&&(r<0||d[i]<d[r]))r=i;
     if(r<0)break;v[r]=1;
     for(let i=0;i<R.length;i++)if(i!==omit){
       const s=(r+R[i])%m,c=d[r]+X[i];if(c<d[s])d[s]=c;
     }
   }
   return d;
 }
 function lower(C,w,S){
   if(alpha*C-beta*S>=0)return alpha*C-beta*S;
   let above=0,s=0;for(const z of w){above+=z>C;s+=Math.min(z,C);}
   if(alpha>=beta*above)return alpha*C-beta*s;
   const q=w.slice().sort(),k=Math.floor((m*beta-alpha+beta-1)/beta)-1,t=q[k];let v=0;for(const x of w)v+=Math.min(x,t);
   if(!(t>C))throw Error('rank3 convex quantile');
   return alpha*t-beta*v;
 }
 for(let a=first;a<=last;a++)if(gcd(a,g)===1){
  const stat=mk();
  for(let b=g;b<m;b+=g)if(b!==g){
   const base=add(add(add(empty,L,g),L,b),L,a);
   if(base.some(x=>!Number.isFinite(x)))throw Error('first spanning prefix must be full');
   for(let c=1;c<m;c++)if(c!==a&&c!==b&&c!==g){
    const R=[g,b,a,c],Cidx=[0,1,-1,2],memos=Array.from({length:16},()=>new Map()),cache=new Map();
    stat.supports++;
    function value(p,i){return i===2?L:p[Cidx[i]];}
    function ap(mask,p){
      if(!mask)return empty;
      let s=0;for(let i=0;i<4;i++)if(mask>>i&1&&i!==2)s=s*M+p[Cidx[i]];
      let w=memos[mask].get(s);if(w)return w;
      const j=31-Math.clz32(mask);w=add(ap(mask^(1<<j),p),value(p,j),R[j]);memos[mask].set(s,w);return w;
    }
    const om=(p,i)=>ap(15^(1<<i),p)[R[i]];
    function at(p){
      const k=(p[0]*M+p[1])*M+p[2];let z=cache.get(k);if(z)return z;
      const w=ap(15,p);let C=0,S=0;for(const x of w){if(!Number.isFinite(x))throw Error('rank3 full prefix unreachable');C=Math.max(C,x);S+=x;}
      if(C<L)throw Error('outside pre-anchor subgroup requires anchor or later');
      z={C,S,w};cache.set(k,z);stat.points++;
      const n=4*m*C-5*S,d=m*C;if(!best||n*best.den<best.num*d)best={R,p:p.slice(),L,C,S,num:n,den:d};
      return z;
    }
    function verify(p){
      const X=[p[0],p[1],L,p[2]],z=at(p);
      if(directVirtual(R,X).some((v,i)=>v!==z.w[i]))throw Error('independent rank3 full virtual corner');
      stat.checks++;
      for(let i=0;i<4;i++)if(directVirtual(R,X,i)[R[i]]!==om(p,i))throw Error('independent omitted-axis representative incl infinity');
    }
    function witness(p,x){
      if(alpha*x.C-beta*x.S>=0)return false;
      const prices=[p[0],p[1],L,p[2]],v=R.map((_,i)=>om(p,i));
      if(v.some((x,i)=>x<=prices[i]))return false;
      if(directVirtual(R,prices).some((v,i)=>v!==x.w[i]))throw Error('independent candidate array');
      for(let i=0;i<4;i++)if(directVirtual(R,prices,i)[R[i]]!==v[i])throw Error('independent candidate primitive');
      obstruction={reason:'exact strictly primitive virtual point below floor',R,p,L,omit:v.map(y=>Number.isFinite(y)?y:null),C:x.C,S:x.S,num:4*m*x.C-5*x.S,den:m*x.C,w:Array.from(x.w),strictVirtualOrder:p[0]>0&&p[0]<p[1]&&p[1]<L&&p[2]>L};
      return true;
    }
    function orderClip(l,u){
      l=[l[0],Math.max(l[0],l[1]),l[2]];u=[Math.min(u[0],u[1]),u[1],u[2]];
      return l.some((p,i)=>p>u[i])?null:[l,u];
    }
    if(stat.supports%89===1)for(const p of [[0,0,L],[L,L,base[c]],[L/2,L/2,(L+base[c])>>1]])verify(p);
    function branch(l,u){
      if(obstruction)return;
      stat.boxes++;if(++seen>budget){obstruction={reason:'budget',R,l,u,L};return;}
      const q=orderClip(l,u);
      if(!q){stat.empty++;return;}[l,u]=q;
      if(g===2&&num===1&&den===3&&45*u[0]<=L){stat.analytic++;return;}
      const x=at(l);let y=at(u);
      if(witness(l,x)||witness(u,y))return;
      if(lower(x.C,y.w,y.S)>=0){stat.mass++;return;}
      const z=u.slice();let changed=false;
      for(let i=0;i<4;i++){
        const v=om(z,i),j=Cidx[i];
        if((j<0?L:l[j])>=v){stat.primitive++;return;}
        if(j>=0&&z[j]>v){z[j]=v;changed=true;stat.shrinks++;}
      }
      if(changed){
        const t=orderClip(l,z);if(!t){stat.empty++;return;}[l,u]=t;y=at(u);
        if(witness(u,y))return;
        if(lower(x.C,y.w,y.S)>=0){stat.mass++;return;}
      }
      let i=-1;for(let j=0;j<3;j++)if(u[j]-l[j]>1&&(i<0||(u[j]-l[j])*(l[i]+L)>(u[i]-l[i])*(l[j]+L)))i=j;
      if(i<0){obstruction={reason:'unresolved mesh',R,l,u,L};return;}
      const p=(l[i]+u[i])>>1,lo=l.slice(),hi=u.slice();lo[i]=p;hi[i]=p;branch(l,hi);branch(lo,u);
    }
    branch([0,0,L],[L,L,base[c]]);
    if(obstruction)break;
   }
   if(obstruction)break;
  }
  const count=(m/g-2)*40;
  if(!obstruction&&(stat.supports!==count||stat.boxes!==2*(stat.mass+stat.primitive+stat.empty+stat.analytic)-stat.supports))throw Error('anchored rank3 normalized support cover');
  rows.push({anchor:a,...stat});if(obstruction)break;
 }
 const total=rows.reduce((p,q)=>{for(const k of Object.keys(p))p[k]+=q[k];return p;},mk());
 return {m,g,num,den,bits,budget,first,last,total,best,obstruction,rows};
}

const compact=m44ThirdRankCompact(2),cover=composite44RankThree(2,1,3,8,20000000);
const t=cover.total;
if(compact.best.C!==238||compact.total.supports!==176000||compact.total.evals!==9565||
 cover.obstruction||t.supports!==17600||t.boxes!==5476988||t.points!==4502427||t.mass!==2455160||t.primitive!==292134||t.checks!==594||
 t.boxes!==2*(t.mass+t.primitive+t.empty+t.analytic)-t.supports)throw Error('exact composite g2 rank3 certificate');
console.log(JSON.stringify({verified:true,compact,cover},null,2));
