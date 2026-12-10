function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}

function all45OrderedChains(){
 const m=45,div=[1,3,5,9,15,45],G=[1,3,5,9,15];
 function phi(n){let p=0;for(let a=1;a<=n;a++)p+=gcd(a,n)===1;return p;}
 function classify(R){
  const d=[m];for(const a of R)d.push(gcd(d.at(-1),a));return d;
 }
 const actual={},normalized={};
 // Ordered full enumeration, with no unrealized primitive or cost assumptions.
 for(let a=1;a<m;a++)for(let b=1;b<m;b++)if(b!==a)for(let c=1;c<m;c++)if(c!==a&&c!==b)for(let d=1;d<m;d++)if(d!==a&&d!==b&&d!==c){
  const u=classify([a,b,c,d]);if(u[4]!==1)continue;const k=u.slice(1).join('-');
  actual[k]=(actual[k]??0)+1;if(a===u[1])normalized[k]=(normalized[k]??0)+1;
 }
 const formula={};
 function gen(u,weight){
  if(u.length===5){
   if(u[4]===1&&weight>0)formula[u.slice(1).join('-')]=weight;return;
  }
  const j=u.length,prev=u.at(-1);
  for(const d of div)if(prev%d===0){
   const n=d===prev?m/prev-j:(m/prev)*phi(prev/d);
   if(n>0)gen([...u,d],weight*n);
  }
 }
 gen([m],1);
 const rows=[],totalsByG={};
 for(const key of Object.keys(formula).sort((a,b)=>a.localeCompare(b,'en',{numeric:true}))){
  const chain=key.split('-').map(Number),g=chain[0],rank=chain.indexOf(1)+1;
  const stabilizer=g===1?6:rank===2?2:1; // canonical order only among unmarked later positions
  if(actual[key]!==formula[key]||normalized[key]*phi(m/g)!==actual[key]||normalized[key]%stabilizer)throw Error('direct vs divisor-chain support count');
  rows.push({chain,g,rank,normalized:normalized[key],role:normalized[key]/stabilizer,physical:actual[key]});
  const z=totalsByG[g]??(totalsByG[g]=Array.from({length:5},()=>[0,0,0]));
  z[rank][0]+=normalized[key];z[rank][1]+=normalized[key]/stabilizer;z[rank][2]+=actual[key];
 }
 if(Object.keys(actual).length!==rows.length||Object.keys(normalized).length!==rows.length||Object.keys(totalsByG).length!==G.length)throw Error('chain inventory is not exhaustive');
 return {m,rows,totalsByG,fullOrders:rows.reduce((z,r)=>z+r.physical,0),markedRoles:rows.reduce((z,r)=>z+r.role,0)};
}
const z=all45OrderedChains();if(z.rows.length!==21||z.fullOrders!==3232320||z.markedRoles!==199637)throw Error('m45 exact count');console.log(JSON.stringify(z));
