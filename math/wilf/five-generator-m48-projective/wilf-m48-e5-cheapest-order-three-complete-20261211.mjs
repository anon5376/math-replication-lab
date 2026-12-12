function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}

function composite48Order3Cover(chain,C0,H0,K=79,bits=8,budget=12000000){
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
 const counts={"16-1-1-1":23760,"16-2-1-1":12672,"16-4-1-1":6336,"16-8-1-1":3168,"16-16-1-1":1056};
 if(!obstruction){
  if(total.supports!==counts[chain.join('-')])throw Error('complete role support ledger');
  for(const r of Object.values(rows))if(r.boxes!==2*(r.ratio+r.physical+r.cheap+r.primitive+r.empty)-r.supports)throw Error('full binary mesh leaf coverage');
 }
 return {m,g,rank,chain,C0,H0,K,bits,total,best,obstruction,rows};
}
const expected=[{"chain":[16,16,1,1],"C0":503,"H0":81,"total":{"supports":1056,"boxes":7024,"points":7901,"ratio":3904,"physical":0,"cheap":136,"primitive":0,"empty":0,"shrinks":0,"checks":72}},{"chain":[16,8,1,1],"C0":375,"H0":73,"total":{"supports":3168,"boxes":41584,"points":42863,"ratio":18152,"physical":552,"cheap":3672,"primitive":0,"empty":0,"shrinks":144,"checks":144}},{"chain":[16,4,1,1],"C0":317,"H0":69,"total":{"supports":6336,"boxes":234480,"points":222880,"ratio":95784,"physical":0,"cheap":22920,"primitive":1704,"empty":0,"shrinks":8256,"checks":216}},{"chain":[16,2,1,1],"C0":346,"H0":67,"total":{"supports":12672,"boxes":943600,"points":854168,"ratio":363976,"physical":288,"cheap":83104,"primitive":30768,"empty":0,"shrinks":36096,"checks":432}},{"chain":[16,1,1,1],"C0":299,"H0":65,"total":{"supports":23760,"boxes":1232666,"points":1228475,"ratio":420282,"physical":92013,"cheap":107122,"primitive":8796,"empty":0,"shrinks":41763,"checks":792}}];const out=[];for(const q of expected){const r=composite48Order3Cover(q.chain,q.C0,q.H0);if(r.obstruction||JSON.stringify(r.total)!==JSON.stringify(q.total))throw Error('g16 m48 exact chain '+q.chain);out.push(r);}
console.log(JSON.stringify(out));
