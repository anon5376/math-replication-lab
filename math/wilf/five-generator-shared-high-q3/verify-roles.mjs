
function gcd(a,b){return b?gcd(b,a%b):a;}
function inv(a,n){let x=0,d=1,b=n,u=a;while(u){const q=Math.floor(b/u);[b,u]=[u,b%u];[x,d]=[d,x-q*d];}if(b!==1)throw Error("unit inverse");return (x%n+n)%n;}
function expected(g){
 const n=4*g,k=z=>z.reduce((a,b)=>a*n+b,0), raw=new Map(), cs={finite:0,all:0};
 for(let a=1;a<n;a++)for(let b=1;b<n;b++){
  if(a===b||gcd(gcd(a,b),n)!==1)continue;
  for(let f=1;f<=3;f++)for(let p=0;p<=3;p++){
   if(f===2&&p%2===0)continue;
   cs.all++;
   if(gcd(a,g)!==1||gcd(b,g)!==1)continue;
   cs.finite++;
   const d=f*g,h=p*g,r=gcd(n,a),N=n/r,u=inv(a/r,N);
   let v=null;
   for(let q=u;q<n;q+=N)if(gcd(q,n)===1){
    const x=[a,b,d,h].map(z=>q*z%n);
    if(x[0]!==r)throw Error("normal form congruence");
    if(!v||k(v)>k(x))v=x;
   }
   if(!v)throw Error("empty physical normalization");
   raw.set(k(v),v);
  }
 }
 const roles=[...raw.keys()].sort((a,b)=>a-b).map(x=>raw.get(x));
 if(cs.finite!==roles.length*Array.from({length:n},(_,i)=>i).filter(i=>gcd(i,n)===1).length)throw Error("orbit is not free");
 return {g,roles,...cs};
}
function verify(rows){
 const out=[];
 for(const g of [...new Set(rows.map(R=>R.g))].sort((a,b)=>a-b)){
  const e=expected(g),seen=new Map(),a={g,all:e.all,finite:e.finite,expected:e.roles.length,closed:0,visited:0,nodes:0,leaves:0,directChecks:0,smallPriceLeaves:0,chordLeaves:0,deficitLeaves:0,geometryLeaves:0,massChecks:0,fail:[],unfinished:[]};
  for(const R of rows.filter(r=>r.g===g)){
   if(R.roleOrbits!==e.all||R.analytic.finiteRoles!==e.finite||R.roleReps!==e.roles.length)throw Error("physical/support census mismatch");
   if(R.requested[0]!==R.visited[0][0]||R.visited.some((v,i)=>v[0]!==R.requested[0]+i))throw Error("bad requested interval");
   if(!R.fail.length&&R.visited.length!==R.accepted)throw Error("visit not complete");
   if(R.counters.leaves!==R.numLeaf.reduce((a,b)=>a+b,0)||(!R.fail.length&&R.counters.nodes!==2*R.counters.leaves-R.accepted))throw Error("binary proof ledger");
   for(const v of R.visited){const i=v[0];
    if(seen.has(i)||JSON.stringify(v.slice(1))!==JSON.stringify(e.roles[i]))throw Error(JSON.stringify({g,i,v,w:e.roles[i]}));
    seen.set(i,v.slice(1));
   }
   a.closed+=R.accepted;a.nodes+=R.counters.nodes;a.leaves+=R.counters.leaves;a.directChecks+=R.counters.checks;a.smallPriceLeaves+=R.numLeaf[13];a.chordLeaves+=R.numLeaf[14];a.deficitLeaves+=(R.numLeaf[15]||0);a.geometryLeaves+=(R.numLeaf[16]||0);a.massChecks+=(R.counters.deficitChecks||0);a.fail.push(...R.fail);
  }
  a.visited=seen.size;
  for(let i=0;i<e.roles.length;i++)if(!seen.has(i))a.unfinished.push([i,...e.roles[i]]);
  if(a.unfinished.length+a.visited!==a.expected)throw Error("bad complement");
  a.complete=a.unfinished.length===0&&a.fail.length===0&&a.closed===a.expected;
  out.push(a);
 }
 return out;
}

const fs=await import("node:fs");const rows=process.argv.slice(2).flatMap(p=>fs.readFileSync(p,"utf8").split("\n").filter(Boolean).map(JSON.parse));console.log(JSON.stringify(verify(rows)));
