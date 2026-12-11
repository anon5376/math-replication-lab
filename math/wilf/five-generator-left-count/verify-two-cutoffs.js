const gcd=(a,b)=>b?gcd(b,a%b):a;
function apery(G){
 const m=G[0],d=Array(m).fill(Infinity),seen=Array(m).fill(false);d[0]=0;
 for(let i=0;i<m;i++){
  let r=-1;for(let t=0;t<m;t++)if(!seen[t]&&(r<0||d[t]<d[r]))r=t;
  if(!Number.isFinite(d[r]))break;seen[r]=true;
  for(const g of G.slice(1)){const t=(r+g)%m;d[t]=Math.min(d[t],d[r]+g);}
 }
 return d;
}
const ceilDiv=(a,b)=>-Math.floor(-a/b);
function two(G,cap=Infinity){
 const m=G[0],d=apery(G),sorted=d.slice().sort((a,b)=>a-b),H=sorted[m-2],M=sorted[m-1];
 if(!Number.isFinite(M))return [];
 const lower=Math.max(G.at(-1)+1,H-m+1), upper=Math.min(M-m,cap), boundary=H-m+1;
 const first=M+1+m*ceilDiv(lower-M-1,m);
 return [...new Set([boundary,first].filter(c=>lower<=c&&c<=upper))];
}
function brute(G,cap=Infinity){
 const m=G[0];if(G.reduce(gcd)!==1)return [];
 const limit=Math.min(cap,Math.max(...apery(G))-m),core=new Uint8Array(limit+m+1);core[0]=1;
 for(let n=1;n<core.length;n++)core[n]=G.some(g=>g<=n&&core[n-g]);
 if(G.some((g,i)=>G.slice(0,i).some(a=>core[g-a])))return [];
 const out=[];
 for(let c=G.at(-1)+1;c<=limit;c++){
  if(core[c-1])continue;
  const s=n=>n>=c||core[n];
  const right=[];
  for(let n=c;n<c+m;n++){
   let isPrime=true;
   for(let a=m;a*2<=n;a++)if(s(a)&&s(n-a)){isPrime=false;break;}
   if(isPrime)right.push(n);
  }
  if(right.length!==1)continue;
  const n=core.subarray(0,c).reduce((a,b)=>a+b),w=5*n-c;
  out.push({c,n,w,x:2122*w-609*c,right:right[0]});
 }
 return out;
}
function check(G,cap=Infinity){
 const v=brute(G,cap),t=two(G,cap),w=v.filter(x=>t.includes(x.c));
 if(v.length&&((Math.min(...v.map(x=>x.w))!==Math.min(...w.map(x=>x.w)))||
   (Math.min(...v.map(x=>x.x))!==Math.min(...w.map(x=>x.x)))||t.some(c=>!v.some(x=>x.c===c))))throw Error(JSON.stringify({G,cap,v,t}));
 return {v,t};
}
const rows=[
 [[36,37,61,94],[[309,351],[310,350]]],
 [[47,77,87,128],[[640,765],[670,880]]],
 [[110,565,587,625],[[5809,7006],[5824,7061],[5934,7496],[6044,7931],[6154,8366],[6264,8801]]]
];
for(const [G,expected] of rows){
 const {v,t}=check(G);
 if(JSON.stringify(v.map(z=>[z.c,z.w]))!==JSON.stringify(expected)||
    JSON.stringify(t)!==JSON.stringify(expected.slice(0,2).map(z=>z[0])))throw Error("control mismatch");
}
let seed=974681, feasible=0, bruteN=0, kept=0;
const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
for(let i=0;i<420;i++){
 const m=31+rnd(40), G=[m,...Array.from({length:3},()=>m+1+rnd(3*m)).sort((a,b)=>a-b)];
 if(new Set(G).size!==4)continue;
 const cap=i%2?Math.floor((15*(m-1)**2-1)/(m-5)):G.at(-1)+2+rnd(12*m);
 const {v,t}=check(G,cap); if(v.length){feasible++;bruteN+=v.length;kept+=t.length;}
}
if(feasible!==103||bruteN!==141||kept!==140)throw Error("seeded replay mismatch");
console.log("Three exact controls and 103 feasible seeded cores passed; 141 actual cutoffs, 140 selected checks.");
