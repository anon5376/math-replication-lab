
const ck=(x,s)=>{if(!x)throw Error(s);};
function g(a,b){if(a<0n)a=-a;while(b){[a,b]=[b,a%b];}return a;}
function q(a,b=1n){if(b<0n){a=-a;b=-b;}const d=g(a,b);return [a/d,b/d];}
const add=(a,b)=>q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),pow=(a,j)=>q(a[0]**BigInt(j),a[1]**BigInt(j));
const gt=(a,b)=>a[0]*b[1]>a[1]*b[0],fl=a=>a[0]/a[1],one=q(1n);
function choose(n,k){if(n<k)return 0n;let p=1n;for(let i=1n;i<=k;i++)p=p*(n-i+1n)/i;return p;}
const lo=q(1n,500n),hi=q(1n,125n),slope=q(3n,10n);
ck(gt(q(19n,choose(23n,4n)),lo),"rank 2-19 minimal missing edge charge");
for(let R=20n;R<50n;R++){
 const L=3n*R/10n;
 ck(gt(div(mul(q(choose(L,3n)-1n),sub(q(2n*R,5n),q(L))),q(choose(R+4n,4n))),lo),"finite exact terminal-rank cap charge");
}
const c50=sub(div(pow(q(6n,25n),3),q(6n)),q(1n,50n**3n));
const m50=div(pow(q(54n,50n),4),q(24n));
ck(gt(div(mul(c50,q(1n,10n)),m50),lo),"uniform rank>=50");
let c120=q(1n,6n),m120=q(1n,24n);
for(let i=1n;i<=3n;i++)c120=mul(c120,sub(slope,q(i,120n)));
for(let i=1n;i<=4n;i++)m120=mul(m120,add(one,q(i,120n)));
c120=sub(c120,q(1n,120n**3n));
ck(gt(div(mul(c120,q(1n,10n)),m120),hi),"uniform rank>=120");
const t=q(221n,10000n),A=q(2200n),s=q(3n,2n),a=q(207n,500n),K=sub(div(s,t),one),b=q(12n,5n);
const U0=add(one,div(add(s,div(q(15n,4n),A)),a));
const rBound=U=>add(div(s,mul(A,t)),mul(K,U));
const R0=fl(rBound(U0));ck(R0===309n,"initial high-A rank");
const Delta=(r)=>{
 const d=sub(q(2n,5n),div(add(b,mul(s,q(r+1n))),A));
 ck(gt(d,q(0n)),"strict paid-span denominator");return div(s,d);
};
const D0=Delta(R0);ck(gt(q(8n),D0),"initial high-A span");
const U1=add(q(4n),div(mul(q(3n),q(8n)),A)),R1=fl(rBound(U1));
ck(R1===268n,"transport-bootstrapped actual rank");
const D1=Delta(R1);ck(gt(q(7n),D1),"transport-bootstrapped actual span");
ck(gt(A,add(q(119n*7n),div(s,lo)))&&gt(A,add(q(268n*7n),div(s,hi))),"both actual rank-head contradiction ranges");
const hMax=add(div(s,t),mul(K,add(mul(add(one,div(s,a)),A),div(q(15n,4n),a))));
ck(gt(q(680843n),hMax),"strict linear conductor");
function enumeration(m,R){
 let total=0,win=0;
 const rankWords=[];
 function words(x,B){
  if(x.length===4){rankWords.push(x);return;}
  for(let a=0;a<=B;a++)words([...x,a],B-a);
 }
 words([],R);
 for(let a=1;a<m;a++)for(let b=a+1;b<m;b++)for(let c=b+1;c<m;c++)for(let d=c+1;d<m;d++){
  total++;const res=new Uint8Array(m);let yes=true;
  for(const [i,j,k,l] of rankWords){const r=(i*a+j*b+k*c+l*d)%m;if(res[r]){yes=false;break;}res[r]=1;}
  if(yes)win++;
 }
 ck(rankWords.length===m&&total===Number(choose(BigInt(m-1),4n))&&win===0,"independent full-rank residue control");
 return {m,R,total,win};
}
console.log(JSON.stringify({R0:Number(R0),R1:Number(R1),below:680843,highRankLower:Number(c120[0]*m120[1]*1000000n/(10n*c120[1]*m120[0]))/1000000,rank2:enumeration(15,2),rank3:enumeration(35,3)}));
