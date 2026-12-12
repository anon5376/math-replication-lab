function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}

function m48ResidualOrbitCover(chain,C0,H0,expected,K=79,bits=8,budget=12000000){
 const g=chain[0],rank=chain.indexOf(1)+1;
 const m=48,L=2**bits,M=m*L+1,cheap0=m+g,axis=rank-1;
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
   if(ratio>=0||physical>=0||cheap>=0||rank===3&&middle>=0)return false;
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
   if(lower(q.D,p.w,p.S,kc,bc)>=m*K*u[0]){s.cheap++;return true;}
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
  if(!ok)continue;raw++;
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
const expected=[{"chain":[2,1,1,1],"C0":275,"H0":51,"raw":23760,"total":{"supports":11880,"represented":23760,"shared":11880,"boxes":4692008,"points":4029343,"ratio":1604842,"physical":72365,"cheap":263816,"middle":0,"primitive":410921,"empty":0,"shrinks":230607,"checks":396,"rotatedChecks":396,"raisedAnchor":10890}},{"chain":[2,2,1,1],"C0":262,"H0":53,"raw":23232,"total":{"supports":11616,"represented":23232,"shared":6072,"boxes":3034852,"points":2554512,"ratio":1184846,"physical":14379,"cheap":122329,"middle":9725,"primitive":191955,"empty":0,"shrinks":104763,"checks":396,"rotatedChecks":396,"raisedAnchor":11572}},{"chain":[3,1,1,1],"C0":251,"H0":52,"raw":31680,"total":{"supports":15840,"represented":31680,"shared":12256,"boxes":5544140,"points":4807264,"ratio":1880483,"physical":106445,"cheap":589060,"middle":0,"primitive":204002,"empty":0,"shrinks":221940,"checks":528,"rotatedChecks":528,"raisedAnchor":14850}},{"chain":[3,3,1,1],"C0":272,"H0":55,"raw":19712,"total":{"supports":9856,"represented":19712,"shared":3360,"boxes":1419352,"points":1207842,"ratio":496362,"physical":8112,"cheap":171233,"middle":6567,"primitive":32330,"empty":0,"shrinks":34130,"checks":336,"rotatedChecks":336,"raisedAnchor":9812}},{"chain":[4,1,1,1],"C0":275,"H0":53,"raw":23760,"total":{"supports":5940,"represented":23760,"shared":3636,"boxes":1582174,"points":1378405,"ratio":584926,"physical":23661,"cheap":137637,"middle":0,"primitive":47833,"empty":0,"shrinks":66553,"checks":198,"rotatedChecks":198,"raisedAnchor":4950}},{"chain":[4,2,1,1],"C0":281,"H0":55,"raw":12672,"total":{"supports":3168,"represented":12672,"shared":1656,"boxes":686978,"points":583764,"ratio":252830,"physical":3012,"cheap":68125,"middle":1528,"primitive":19578,"empty":0,"shrinks":19513,"checks":108,"rotatedChecks":108,"raisedAnchor":3124}},{"chain":[4,4,1,1],"C0":287,"H0":57,"raw":10560,"total":{"supports":2640,"represented":10560,"shared":660,"boxes":162770,"points":147012,"ratio":63781,"physical":1071,"cheap":14237,"middle":1111,"primitive":2505,"empty":0,"shrinks":4702,"checks":90,"rotatedChecks":90,"raisedAnchor":2596}},{"chain":[6,1,1,1],"C0":284,"H0":55,"raw":15840,"total":{"supports":3960,"represented":15840,"shared":1656,"boxes":591650,"points":534814,"ratio":233912,"physical":13784,"cheap":42341,"middle":0,"primitive":7768,"empty":0,"shrinks":20865,"checks":132,"rotatedChecks":132,"raisedAnchor":2970}},{"chain":[6,2,1,1],"C0":287,"H0":57,"raw":16896,"total":{"supports":4224,"represented":16896,"shared":2208,"boxes":571540,"points":492381,"ratio":231198,"physical":2522,"cheap":36924,"middle":2031,"primitive":15207,"empty":0,"shrinks":18345,"checks":144,"rotatedChecks":144,"raisedAnchor":4180}},{"chain":[6,3,1,1],"C0":295,"H0":58,"raw":11264,"total":{"supports":2816,"represented":11264,"shared":960,"boxes":289200,"points":252597,"ratio":105757,"physical":1932,"cheap":32405,"middle":1608,"primitive":4306,"empty":0,"shrinks":8003,"checks":96,"rotatedChecks":96,"raisedAnchor":2772}},{"chain":[6,6,1,1],"C0":321,"H0":61,"raw":4224,"total":{"supports":1056,"represented":4224,"shared":168,"boxes":24104,"points":23130,"ratio":10278,"physical":412,"cheap":1709,"middle":61,"primitive":120,"empty":0,"shrinks":272,"checks":36,"rotatedChecks":36,"raisedAnchor":1012}},{"chain":[8,1,1,1],"C0":289,"H0":57,"raw":23760,"total":{"supports":2970,"represented":23760,"shared":918,"boxes":321656,"points":299454,"ratio":126988,"physical":5379,"cheap":26735,"middle":0,"primitive":3211,"empty":0,"shrinks":11391,"checks":99,"rotatedChecks":99,"raisedAnchor":1980}},{"chain":[8,2,1,1],"C0":295,"H0":59,"raw":12672,"total":{"supports":1584,"represented":12672,"shared":828,"boxes":165428,"points":144307,"ratio":60390,"physical":346,"cheap":18861,"middle":327,"primitive":3582,"empty":0,"shrinks":5131,"checks":72,"rotatedChecks":72,"raisedAnchor":1540}},{"chain":[8,4,1,1],"C0":305,"H0":61,"raw":6336,"total":{"supports":792,"represented":6336,"shared":198,"boxes":40440,"points":36962,"ratio":17075,"physical":158,"cheap":3003,"middle":158,"primitive":222,"empty":0,"shrinks":971,"checks":36,"rotatedChecks":36,"raisedAnchor":748}},{"chain":[8,8,1,1],"C0":335,"H0":65,"raw":4224,"total":{"supports":528,"represented":4224,"shared":60,"boxes":8430,"points":8623,"ratio":3595,"physical":171,"cheap":590,"middle":87,"primitive":36,"empty":0,"shrinks":60,"checks":18,"rotatedChecks":18,"raisedAnchor":484}},{"chain":[12,1,1,1],"C0":307,"H0":61,"raw":15840,"total":{"supports":1980,"represented":15840,"shared":380,"boxes":120676,"points":116771,"ratio":46360,"physical":4327,"cheap":10101,"middle":0,"primitive":540,"empty":0,"shrinks":3452,"checks":66,"rotatedChecks":66,"raisedAnchor":990}},{"chain":[12,2,1,1],"C0":302,"H0":63,"raw":8448,"total":{"supports":1056,"represented":8448,"shared":552,"boxes":86482,"points":76736,"ratio":31315,"physical":620,"cheap":9764,"middle":286,"primitive":1784,"empty":0,"shrinks":2931,"checks":36,"rotatedChecks":36,"raisedAnchor":1012}},{"chain":[12,3,1,1],"C0":296,"H0":64,"raw":11264,"total":{"supports":1408,"represented":11264,"shared":480,"boxes":95758,"points":85114,"ratio":37715,"physical":290,"cheap":9267,"middle":351,"primitive":960,"empty":0,"shrinks":2576,"checks":48,"rotatedChecks":48,"raisedAnchor":1364}},{"chain":[12,4,1,1],"C0":326,"H0":65,"raw":8448,"total":{"supports":1056,"represented":8448,"shared":264,"boxes":37382,"points":35536,"ratio":15528,"physical":109,"cheap":2791,"middle":507,"primitive":284,"empty":0,"shrinks":1344,"checks":36,"rotatedChecks":36,"raisedAnchor":1012}},{"chain":[12,6,1,1],"C0":339,"H0":67,"raw":2816,"total":{"supports":352,"represented":2816,"shared":56,"boxes":6760,"points":6554,"ratio":3152,"physical":106,"cheap":278,"middle":20,"primitive":0,"empty":0,"shrinks":52,"checks":12,"rotatedChecks":12,"raisedAnchor":308}},{"chain":[12,12,1,1],"C0":449,"H0":73,"raw":1408,"total":{"supports":176,"represented":1408,"shared":12,"boxes":1166,"points":1337,"ratio":624,"physical":9,"cheap":38,"middle":0,"primitive":0,"empty":0,"shrinks":0,"checks":6,"rotatedChecks":6,"raisedAnchor":132}}];const out=[];for(const e of expected){const t=m48ResidualOrbitCover(e.chain,e.C0,e.H0,e.raw);if(t.obstruction||JSON.stringify(t.total)!==JSON.stringify(e.total))throw Error('strict residual orbit plate '+e.chain);out.push(t);}
console.log(JSON.stringify(out));
