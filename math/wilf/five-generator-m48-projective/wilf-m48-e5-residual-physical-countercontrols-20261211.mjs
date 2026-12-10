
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


function audit48ResidualControls(chains){
 const m=48,N=m*K(),units=[];for(let u=1;u<m;u++)if(gcd(u,m)===1)units.push(u);
 function K(){return 79;}
 function di(R,X,o=-1){
  const d=Array(m).fill(Infinity),v=Array(m).fill(false);d[0]=0;
  for(let j=0;j<m;j++){
   let q=-1;for(let r=0;r<m;r++)if(!v[r]&&Number.isFinite(d[r])&&(q<0||d[r]<d[q]))q=r;
   if(q<0)break;v[q]=true;
   for(let i=0;i<R.length;i++)if(i!==o){const r=(q+R[i])%m;d[r]=Math.min(d[r],d[q]+X[i]);}
  }
  return d;
 }
 function link(R,X){
  const w=di(R,X),om=R.map((r,j)=>di(R,X,j)[r]);
  if(om.some((a,i)=>a<=X[i]))throw Error('expected true strict omission threshold');
  let max=0,S=0;for(const a of w){max=Math.max(max,a);S+=a;}
  return {w,om,max,S};
 }
 function mappedWitness(A,c){
  const r=A.map(a=>a%m),j=c.chain.indexOf(1),g=c.chain[0],U=units.filter(u=>u*r[0]%m===g);
  const C=profile(m,A),d=direct(C,true),v=link(r,A);
  if(v.w.some((x,i)=>x!==d.w[i]))throw Error('literal membership vs actual Dijkstra');
  const m0=units.filter(u=>u*g%m===g);
  if(m0.length!==U.length)throw Error('all normalizing units');
  const rs=U[0],prefix=r.slice(0,j+1).map(x=>x*rs%m),L=Array(prefix.length).fill(Infinity);
  for(const u of units){
   let a=0,t=0;for(let i=0;i<prefix.length;i++){const r=prefix[i]*u%m;a=i?a+((r-t+m)%m):m+r;t=r;L[i]=Math.min(L[i],a);}
  }
  if(L.some((x,j)=>x>A[j]))throw Error('local physical order cap');
  for(const u of U){
   const R=r.map(a=>a*u%m),t=link(R,A);
   if(v.w.some((x,i)=>t.w[i*u%m]!==x)||t.om.some((a,i)=>a!==v.om[i]))throw Error('price not kept under the unit reindexing');
  }
  const B=4*m*C.C-5*C.apSum;
  const scenarios=[c.Cmin*B>=N*C.C,Math.max(c.Hmin,L[j])*B>=N*A[j],(m+g)*B>=N*A[0],j===2&&L[1]*B>=N*A[1]];
  if(!scenarios.some(x=>x))throw Error('genuine compact control fails all score thresholds');
  return {A,chain:c.chain,C,W:C.W,L,scenarios};
 }
 const raw=[];for(const c of chains)for(const A of [c.CA,c.HA])raw.push(mappedWitness(A,c));
 const floor=[4,1,2,3],X=[0,1,1,1],p=link(floor,X);
 if(p.max!==1||p.S!==36||p.om.some(a=>a!==2))throw Error('strict fourth-coset primitive control');
 const family=[];
 const c=chains.find(x=>x.chain.join('-')==='4-1-1-1');
 for(const k of [12,100,1000]){
  const A=[52,48*k+1,48*k+2,48*k+3],r=mappedWitness(A,c),d=direct(r.C,true);
  const table=Array(m).fill(-1),bases=[0,...A.slice(1)];
  for(const a of bases)for(let j=0;j<12;j++){const y=a+j*52;table[y%m]=y;}
  if(d.w.some((x,i)=>x!==table[i])||r.C.C!==48*k+575||r.C.c!==48*k+528||r.W!==12*k+792)throw Error('actual four-coset formula');
  if(k===1000&&(r.scenarios[0]||r.scenarios[1]||!r.scenarios[2]))throw Error('real failure of ratio and absolute scale alone');
  family.push({...r,k});
 }
 // A true cheap-only section plus quotient shortest paths is not the full graph.
 const A=[51,54,146,289],z=profile(m,A),d=direct(z,true);
 if(!z||d.w[4]!==292||289+51!==340||2*146!==292||2*146<=289)throw Error('physical carry must beat separately chosen shortest quotient section');
 const ties=[];
 for(const B of [[51,52,57,103],[51,52,57,151]]){
  const d=di(B.slice(0,-1).map(a=>a%m),B.slice(0,-1)),x=B[3];
  const v=new Uint8Array(x+1);v[0]=1;
  for(let t=1;t<=x;t++)for(const a of [m,...B.slice(0,-1)])if(t>=a&&v[t-a]){v[t]=1;break;}
  if(d[x%m]!==103||!v[x]||profile(m,B))throw Error('real redundancy at equality or plus 48');
  ties.push({B,omitted:d[x%m]});
 }
 return {raw,family,looseProjected:{A,z,invalidLabel:340,realLabel:d.w[4],w:d.w},floor:{weights:X,residues:floor,om:p.om,D:p.max,T:p.S},ties};
}
console.log(JSON.stringify(audit48ResidualControls([{"chain":[2,1,1,1],"Cmin":275,"Hmin":51,"CA":[50,51,65,70],"HA":[50,51,97,103]},{"chain":[2,2,1,1],"Cmin":262,"Hmin":53,"CA":[50,60,61,67],"HA":[50,52,53,97]},{"chain":[3,1,1,1],"Cmin":251,"Hmin":52,"CA":[51,55,60,71],"HA":[51,52,97,98]},{"chain":[3,3,1,1],"Cmin":272,"Hmin":55,"CA":[57,60,61,77],"HA":[51,54,55,97]},{"chain":[4,1,1,1],"Cmin":275,"Hmin":53,"CA":[52,57,68,69],"HA":[52,53,97,98]},{"chain":[4,2,1,1],"Cmin":281,"Hmin":55,"CA":[52,62,63,69],"HA":[52,54,55,97]},{"chain":[4,4,1,1],"Cmin":287,"Hmin":57,"CA":[52,60,63,73],"HA":[52,56,57,97]},{"chain":[6,1,1,1],"Cmin":284,"Hmin":55,"CA":[54,55,58,81],"HA":[54,55,97,98]},{"chain":[6,2,1,1],"Cmin":287,"Hmin":57,"CA":[54,62,63,73],"HA":[54,56,57,97]},{"chain":[6,3,1,1],"Cmin":295,"Hmin":58,"CA":[54,57,59,100],"HA":[54,57,58,97]},{"chain":[6,6,1,1],"Cmin":321,"Hmin":61,"CA":[54,60,61,65],"HA":[54,60,61,97]},{"chain":[8,1,1,1],"Cmin":289,"Hmin":57,"CA":[56,59,69,71],"HA":[56,57,97,98]},{"chain":[8,2,1,1],"Cmin":295,"Hmin":59,"CA":[56,58,59,89],"HA":[56,58,59,97]},{"chain":[8,4,1,1],"Cmin":305,"Hmin":61,"CA":[56,60,69,79],"HA":[56,60,61,97]},{"chain":[8,8,1,1],"Cmin":335,"Hmin":65,"CA":[56,64,65,67],"HA":[56,64,65,97]},{"chain":[12,1,1,1],"Cmin":307,"Hmin":61,"CA":[60,61,65,80],"HA":[60,61,97,98]},{"chain":[12,2,1,1],"Cmin":302,"Hmin":63,"CA":[60,70,71,77],"HA":[60,62,63,97]},{"chain":[12,3,1,1],"Cmin":296,"Hmin":64,"CA":[60,63,67,83],"HA":[60,63,64,97]},{"chain":[12,4,1,1],"Cmin":326,"Hmin":65,"CA":[60,64,71,81],"HA":[60,64,65,97]},{"chain":[12,6,1,1],"Cmin":339,"Hmin":67,"CA":[60,66,67,70],"HA":[60,66,67,97]},{"chain":[12,12,1,1],"Cmin":449,"Hmin":73,"CA":[60,72,73,81],"HA":[60,72,73,97]}])));
