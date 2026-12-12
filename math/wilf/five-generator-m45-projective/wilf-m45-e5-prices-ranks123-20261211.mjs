function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}

function composite45ChainCover(chain,C0,H0,K=75,bits=8,budget=12000000){
 const g=chain[0],rank=chain.indexOf(1)+1;
 const m=45,L=2**bits,M=m*L+1,cheap0=m+g,axis=rank-1;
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
 const counts={"1-1-1-1":12341,"3-1-1-1":25830,"3-3-1-1":15990,"5-1-1-1":30996,"5-5-1-1":10332,"9-1-1-1":25830,"9-3-1-1":12300,"9-9-1-1":3690,"15-1-1-1":20664,"15-3-1-1":14760,"15-5-1-1":8856,"15-15-1-1":984};
 if(!obstruction){
  if(total.supports!==counts[chain.join('-')])throw Error('complete role support ledger');
  for(const r of Object.values(rows))if(r.boxes!==2*(r.ratio+r.physical+r.cheap+r.primitive+r.empty)-r.supports)throw Error('full binary mesh leaf coverage');
 }
 return {m,g,rank,chain,C0,H0,K,bits,total,best,obstruction,rows};
}
const expected=[{"chain":[1,1,1,1],"C0":224,"H0":46,"total":{"supports":12341,"boxes":3795895,"points":3439444,"ratio":1409379,"physical":404218,"cheap":0,"primitive":90521,"empty":0,"shrinks":263129,"checks":408}},{"chain":[3,1,1,1],"C0":236,"H0":49,"total":{"supports":25830,"boxes":8761446,"points":7596566,"ratio":3110274,"physical":81014,"cheap":896196,"primitive":306154,"empty":0,"shrinks":351674,"checks":900}},{"chain":[3,3,1,1],"C0":239,"H0":52,"total":{"supports":15990,"boxes":2265096,"points":1925762,"ratio":817251,"physical":1902,"cheap":272685,"primitive":48705,"empty":0,"shrinks":53088,"checks":540}},{"chain":[5,1,1,1],"C0":238,"H0":51,"total":{"supports":30996,"boxes":6890632,"points":6108251,"ratio":2765308,"physical":81387,"cheap":475722,"primitive":138397,"empty":0,"shrinks":282265,"checks":1080}},{"chain":[5,5,1,1],"C0":284,"H0":56,"total":{"supports":10332,"boxes":467356,"points":422163,"ratio":193344,"physical":0,"cheap":41288,"primitive":4212,"empty":0,"shrinks":5400,"checks":432}},{"chain":[9,1,1,1],"C0":272,"H0":55,"total":{"supports":25830,"boxes":2357940,"points":2216048,"ratio":950605,"physical":37454,"cheap":186095,"primitive":17731,"empty":0,"shrinks":79969,"checks":900}},{"chain":[9,3,1,1],"C0":256,"H0":58,"total":{"supports":12300,"boxes":970200,"points":862068,"ratio":364020,"physical":0,"cheap":117498,"primitive":9732,"empty":0,"shrinks":22164,"checks":450}},{"chain":[9,9,1,1],"C0":337,"H0":64,"total":{"supports":3690,"boxes":47058,"points":48359,"ratio":23232,"physical":0,"cheap":2142,"primitive":0,"empty":0,"shrinks":180,"checks":180}},{"chain":[15,1,1,1],"C0":284,"H0":61,"total":{"supports":20664,"boxes":1110426,"points":1104518,"ratio":404924,"physical":59568,"cheap":94377,"primitive":6676,"empty":0,"shrinks":38064,"checks":720}},{"chain":[15,3,1,1],"C0":286,"H0":64,"total":{"supports":14760,"boxes":891768,"points":803170,"ratio":331860,"physical":0,"cheap":113484,"primitive":7920,"empty":0,"shrinks":26136,"checks":540}},{"chain":[15,5,1,1],"C0":299,"H0":66,"total":{"supports":8856,"boxes":259800,"points":241168,"ratio":99948,"physical":0,"cheap":34380,"primitive":0,"empty":0,"shrinks":1512,"checks":324}},{"chain":[15,15,1,1],"C0":464,"H0":76,"total":{"supports":984,"boxes":6504,"points":7365,"ratio":3624,"physical":0,"cheap":120,"primitive":0,"empty":0,"shrinks":0,"checks":72}}];const rows=[];for(const q of expected){const r=composite45ChainCover(q.chain,q.C0,q.H0);if(r.obstruction||JSON.stringify(r.total)!==JSON.stringify(q.total))throw Error('exact m45 price replay: '+q.chain);rows.push({chain:r.chain,C0:r.C0,H0:r.H0,K:r.K,total:r.total,obstruction:r.obstruction});}
console.log(JSON.stringify(rows));
