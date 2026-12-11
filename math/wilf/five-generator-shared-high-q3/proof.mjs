
function qg(a,b){while(b)[a,b]=[b,a%b];return a;}
function qm(a,n){return (a%n+n)%n;}
function ensure(x,s){if(!x)throw Error(String(s));}
function cheapRoutes(n,a,b){const F=Array.from({length:n},()=>[]);for(let i=0;i<n;i++)for(let j=0;i+j<n;j++){
  const h=(i*a+j*b)%n;
  if(!F[h].some(([I,J])=>I<=i&&J<=j))F[h].push([i,j]);
 }return F;}
function roles(q,n){
 const g=n/4, rows=[], us=Array.from({length:n-1},(_,i)=>i+1).filter(z=>qg(z,n)===1);
 ensure(Number.isInteger(g),"order4 width");
 let physical=0,auditPairs=0;
 const H=[0,g,2*g,3*g].filter(h=>Array.from({length:q},(_,i)=>h+i*n).some(B=>qg(B,q)===1));
 for(let a=1;a<n;a++)for(let b=1;b<n;b++)if(a!==b&&qg(qg(a,b),n)===1){
   auditPairs++;
   const gaps=new Uint16Array(n);gaps.fill(n);gaps[0]=0;const queue=new Uint16Array(n);let st=0,end=1;
   while(st<end){const w=queue[st++];for(const j of [(w+a)%n,(w+b)%n])if(gaps[j]===n){queue[end++]=j;gaps[j]=gaps[w]+1;}}
   ensure(end===n,"cheap two-axis BFS reaches H");
   let force=0;for(let k=1,h=a;h!==0;k++,h=(h+a)%n)if(h===b){force=k;break;}
   for(const d of [g,2*g,3*g])for(const h of [0,g,2*g,3*g]){
    if(qg(qg(d/g,h/g),4)!==1)continue;
    if(qg(h,qg(n,q))!==1)continue;
    physical++;
    const sr=[a,b,d,h],lex=sr.reduce((x,y)=>n*x+y,0);
    if(us.some(k=>sr.reduce((x,y)=>n*x+(y*k)%n,0)<lex))continue;
    rows.push({a,b,d,h,force,carries:[],gaps,wide:true});
   }
 }
 const independent=rows.reduce((s,r)=>s+us.length/us.filter(k=>[r.a,r.b,r.d,r.h].every(x=>(k*x)%n===x)).length,0);
 const hp=H.reduce((s,h)=>s+(h/g%2===0?2:3),0);
 ensure(hp*auditPairs===physical&&independent===physical, 'ordinary CRT and orbit census');
 const keep=[],sc={nonunit:0,finiteRoles:0,excludedOrbitReps:0};
 for(const v of rows){
  const orbit=us.length/us.filter(k=>[v.a,v.b,v.d,v.h].every(x=>(k*x)%n===x)).length;
  if(qg(v.a,g)>1||qg(v.b,g)>1){sc.nonunit+=orbit;sc.excludedOrbitReps++;continue;}
  v.orientation=((v.h/g)*(v.d/g))%4;
  v.order=(v.d===2*g)?2:4;
  sc.finiteRoles+=orbit;keep.push(v);
 }
 ensure(sc.finiteRoles+sc.nonunit===physical,'disjoint projected gamut');
 return {rows:keep,physical,possible:0,analytic:sc};
}



function cycleData(n,s){
 if(!s)return [];
 const cycles=[],used=new Uint8Array(n);
 for(let r=0;r<n;r++)if(!used[r]){
  let z=r;const Q=[];
  do{Q.push(z);used[z]=1;z=(z+s)%n;}while(z!==r);
  cycles.push(Q);
 }
 return cycles;
}
function closeAxis(D,cycles,price){
 for(let k=0;k<cycles.length;k++){
  const A=cycles[k];let v=1<<29;
  for(let j=0;j<A.length;j++){const r=A[j],w=D[r];v=Math.min(v+price,w);}
  for(let j=0;j<A.length;j++){const r=A[j],w=D[r];v=Math.min(v+price,w);D[r]=v;}
 }
}
function labels(q,n,R,a,b,L,S){
 const axes=R.orbits||(R.orbits=[cycleData(n,R.a),cycleData(n,R.b),cycleData(n,R.h),cycleData(n,(R.h+q*R.d)%n)]);
 const u=new Int32Array(n);u.fill(1<<29);u[0]=0;closeAxis(u,axes[0],a);closeAxis(u,axes[1],b);
 const U=q*S,V=q*(S+L),b0=R.h,e0=(R.h+q*R.d)%n,w=u.slice();
 if(u[b0]>U)closeAxis(w,axes[2],U);
 if(u[e0]>V)closeAxis(w,axes[3],V);
 const z=new Int32Array(q*n),tailAt=new Int32Array(q),rowMax=new Int32Array(q);
 for(let h=0;h<n;h++){
  let tail=1<<29;
  for(let j=q-1;j>=0;j--){
   tailAt[j]=tail;const a=j*L+w[qm(h-b0-j*R.d,n)];if(a<tail)tail=a;
  }
  let pref=1<<29;
  for(let t=0;t<q;t++){
   const c=t*L+w[qm(h-t*R.d,n)];if(c<pref)pref=c;
   const Z=t*S+Math.min(pref,U+tailAt[t]);z[t*n+h]=Z;if(Z>rowMax[t])rowMax[t]=Z;
  }
 }
 return {z,u,w,D:rowMax};
}
function directVirtual(q,n,R,a,b,L,S){
 const w=Array(q*n).fill(Infinity),done=Array(q*n).fill(false);w[0]=0;
 for(let l=0;l<q*n;l++){
   let v=-1;for(let r=0;r<w.length;r++)if(!done[r]&&(v<0||w[r]<w[v]))v=r;
   const t=Math.floor(v/n),r=v%n;done[v]=true;const x=(t+1)%q;
   const ph=t===q-1?R.h:0;
   const nbs=[t*n+(r+R.a)%n,t*n+(r+R.b)%n,x*n+(r+ph)%n,x*n+(r+ph+R.d)%n], cs=[a,b,S,S+L];
   for(let j=0;j<4;j++)if(w[nbs[j]]>w[v]+cs[j])w[nbs[j]]=w[v]+cs[j];
 }
 return w;
}

function pathWords(q,n,R,a,b,L,S,W=null) {
 const v=W||labels(q,n,R,a,b,L,S).z,p=new Int32Array(v.length*4),o=Array.from({length:v.length},(_,i)=>i).sort((a,b)=>v[a]-v[b]);
 if(a<=0||b<=0||S<=0||L<0)throw Error("strict path-cost positivity required");
 const sum=[0,0,0,0],cost=[a,b,S,S+L];
 for(const r of o)if(r){
   const t=Math.floor(r/n),h=r%n,t_prev=(t+q-1)%q,ww=t===0?R.h:0;
   const prev=[t*n+qm(h-R.a,n),t*n+qm(h-R.b,n),t_prev*n+qm(h-ww,n),t_prev*n+qm(h-ww-R.d,n)];
   let k=0;while(k<4&&v[prev[k]]+cost[k]!==v[r])k++;
   if(k===4)throw Error(JSON.stringify({q,n,a,b,L,S,R:{a:R.a,b:R.b,d:R.d,h:R.h},r,v:v[r],prev}));
   for(let j=0;j<4;j++){const x=p[4*prev[k]+j]+Number(j===k);p[4*r+j]=x;sum[j]+=x;}
 }
 const S0=sum.reduce((s,x,i)=>s+x*cost[i],0),Sv=v.reduce((a,b)=>a+b,0);
 if(S0!==Sv)throw Error("canonical linear mass audit");
 return sum;
}
function chordBox(q,n,R,lo,hi,S,loV,hiV,K3,B0,a0,b0){
 const m=q*n,center=lo.map((u,i)=>u+hi[i]);
 if(center[0]===0||center[1]===0)return 0;
 const mass=pathWords(q,n,R,...center,2*S),corners=[],seen=new Set();
 for(let j=0;j<8;j++){
   const x=lo.map((u,i)=>((j>>i)&1)?hi[i]:u),key=x.join(",");
   if(seen.has(key))continue;seen.add(key);
   const V=j===0?loV:j===7?hiV:labels(q,n,R,...x,S);
   const P=mass[0]*x[0]+mass[1]*x[1]+mass[2]*S+mass[3]*(S+x[2]);
   corners.push({x,z:V.z,P});
 }
 for(let r=0;r<m;r++){
   let mode=15;
   for(const {x,z,P} of corners){
    const E=4*m*z[r]-5*P;
    if(2*B0*E<K3*m*S)mode&=~1;
    if(2*a0*E<K3*m*x[0])mode&=~2;
    if(2*b0*E<K3*m*x[1])mode&=~4;
    if(2*(m/4)*E<K3*m*x[2])mode&=~8;
    if(mode===0)break;
   }
   if(mode)return mode;
 }
 return 0;
}

const _WIDTH_CENSUS=new Map();
function prove(q,n,margin=9,S=65536,limit=24,first=0,last=Infinity){
 const kC=q+':'+n;if(!_WIDTH_CENSUS.has(kC))_WIDTH_CENSUS.set(kC,roles(q,n));
 const M=q*n,census=_WIDTH_CENSUS.get(kC), B0=M+2*q+1,a0=M+q,b0=M+2*q,K3=3*(M-1)+2*margin;
 const numLeaf=Array(15).fill(0), counters={nodes:0,leaves:0,maxDepth:0,checks:0,strictControls:0,order:0,chordAttempts:0};
 const fail=[],visited=[];const targetIndex=Math.ceil(M/5)-1;
 function max(Z){let d=-1;for(const z of Z)d=Math.max(d,z);return d;}
 function visit(R,lo,hi,dep,V0=null,P0=null){
  counters.nodes++;counters.maxDepth=Math.max(counters.maxDepth,dep);
  ensure(q===3,"fixed q3 width lane");const l=lo[2], h=hi[2];
  if(n/4>=10&&((R.order===2&&8*h<=7*S)||(R.order===4&&8*h<=3*S))){numLeaf[13]++;return true;}
  if(R.order===2&&5*l>=21*S || R.order===4&&R.orientation===3&&5*l>=36*S){numLeaf[12]++;return true;}
  if(lo[0]>hi[1]){numLeaf[0]++;return true;}
  // Tighten only by the true a <= b order.
  if(lo[1]<lo[0]){lo=[lo[0],lo[0],lo[2]];V0=null;}
  if(hi[0]>hi[1]){hi=[hi[1],hi[1],hi[2]];P0=null;}
  if(R.force&&R.force*hi[0]<=lo[1]){numLeaf[1]++;return true;}
  let P=P0||labels(q,n,R,...hi,S);
  let ep=P.u[R.d];for(let k=1;k*q*S<ep;k++)ep=Math.min(ep,k*q*S+P.u[qm(R.d-k*R.h,n)]);
  if(ep<=lo[2]){numLeaf[2]++;return true;}
  if(ep<hi[2]){hi=[hi[0],hi[1],ep];P=labels(q,n,R,...hi,S);}
  const V=V0||labels(q,n,R,...lo,S);
  let d=max(V.z),mass=0,below=0;
  for(const x of P.z){if(x<=d){below++;mass+=x;}else mass+=d;}
  if(below<=targetIndex){d=P.z.slice().sort()[targetIndex];mass=0;for(const x of P.z)mass+=Math.min(x,d);}
  const E=4*M*d-5*mass;
  if(2*B0*E>=K3*M*S){numLeaf[3]++;return true;}
  if(2*a0*E>=K3*M*hi[0]){numLeaf[4]++;return true;}
  if(2*b0*E>=K3*M*hi[1]){numLeaf[5]++;return true;}
  if(2*(M/4)*E>=K3*M*hi[2]){numLeaf[6]++;return true;}


  // Quarantined pure-endpoint exit deliberately absent.
  if(dep%3===0){
   counters.chordAttempts++;
   if(chordBox(q,n,R,lo,hi,S,V,P,K3,B0,a0,b0)){numLeaf[14]++;return true;}
  }
  if(dep>=limit) {fail.push({q,n,R:{a:R.a,b:R.b,d:R.d,h:R.h,force:R.force,carries:R.carries},lo,hi,E});numLeaf[7]++;return false;}
  let k=0;for(let j=1;j<3;j++)if(hi[j]-lo[j]>hi[k]-lo[k])k=j;
  const t=(hi[k]+lo[k])>>1; if(t<=lo[k]||t>=hi[k]){fail.push({lo,hi,E});numLeaf[7]++;return false;}
  const x=hi.slice();x[k]=t;const y=lo.slice();y[k]=t;
  const z1=visit(R,lo,x,dep+1,V,null);const z2=visit(R,y,hi,dep+1,null,P);return z1&&z2;
 }
 let accepted=0;
 for(let i=first;i<Math.min(last,census.rows.length);i++){const R=census.rows[i];visited.push([i,R.a,R.b,R.d,R.h]);
  if(i<5||(i%61===0))for(const [a,b,L] of [[0,S,0],[S/4,3*S/4,S/2],[S/2,S,2*S],[S,S,S/2]]){
   const t=labels(q,n,R,a,b,L,S).z, u=directVirtual(q,n,R,a,b,L,S);counters.checks++;
   ensure(u.every((x,h)=>x===t[h]), JSON.stringify({q,n,i,R:{a:R.a,b:R.b,d:R.d,h:R.h},a,b,L,t:Array.from(t),u}));
  }
  const top=R.gaps[R.d]*S; // Delta < u(delta) <= a cheapest-unit-length route at b <= B.
  if(visit(R,[0,0,0],[S,S,top],0))accepted++;if(fail.length>12)break;
 }
 counters.leaves=numLeaf.reduce((a,b)=>a+b,0);
 ensure(counters.nodes===2*counters.leaves-(accepted+new Set(fail.map(f=>JSON.stringify(f.R))).size)||fail.length>0,'binary ledger');
 return {q,n,m:M,margin,S,limit,roleReps:census.rows.length,roleOrbits:census.physical,singleCandidateSlots:census.possible,analytic:census.analytic,accepted,counters,numLeaf,visited,requested:[first,last],fail:fail.slice(0,12)};
}






const [g,first=0,last=Infinity]=process.argv.slice(2).map(Number);
console.log(JSON.stringify(prove(3,4*g,9,65536,24,first,last)));
