
let coverage;
{
 const stash=x=>{coverage=x;},emit=x=>{if(x.m<=83||(x.m%5===0)) console.log(x);};

function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
const C=Array.from({length:5},()=>new Int32Array(127));
for(let x=0;x<127;x++)C[0][x]=1;
for(let k=1;k<=4;k++)for(let x=1;x<127;x++)C[k][x]=C[k][x-1]+C[k-1][x-1];
const cid=(a,b,c,d)=>C[1][a-1]+C[2][b-1]+C[3][c-1]+C[4][d-1];
const result=[];
for(let m=70;m<=118;m++){
 const U=Array.from({length:m-1},(_,j)=>j+1).filter(u=>gcd(u,m)===1);
 const all=(1n<<BigInt(m))-1n,seen=new Uint8Array((C[4][m-1]+7)>>3);
 const cast=Array.from({length:m},(_,i)=>[BigInt(i),BigInt(m-i)]);
 function cover(a,b,c,d){
  let t=1n;const [Aa,Va]=cast[a],[Ab,Vb]=cast[b],[Ac,Vc]=cast[c],[Ad,Vd]=cast[d];
  for(let j=0;j<5;j++)t=(t|(t<<Aa)|(t>>Va)|(t<<Ab)|(t>>Vb)|(t<<Ac)|(t>>Vc)|(t<<Ad)|(t>>Vd))&all;
  return t===all;
 }
 let count=0,orb=0,fo=0,fl=0,visited=0;const list=[];
 for(let a=1;a<m;a++)for(let b=a+1;b<m;b++)for(let c=b+1;c<m;c++)for(let d=c+1;d<m;d++){
  count++;const id=cid(a,b,c,d);
  if(seen[id>>3]&(1<<(id&7)))continue;
  let sz=0;
  for(const u of U){
   let a0=a*u%m,b0=b*u%m,c0=c*u%m,d0=d*u%m;
   if(a0>b0)[a0,b0]=[b0,a0];if(c0>d0)[c0,d0]=[d0,c0];
   if(a0>c0)[a0,c0]=[c0,a0];if(b0>d0)[b0,d0]=[d0,b0];if(b0>c0)[b0,c0]=[c0,b0];
   const k=cid(a0,b0,c0,d0),q=1<<(k&7);
   if(!(seen[k>>3]&q)){seen[k>>3]|=q;sz++;visited++;}
  }
  orb++;
  if(cover(a,b,c,d)){fo++;fl+=sz;list.push([a,b,c,d,sz]);}
 }
 if(count!==visited||count!==C[4][m-1])throw Error("cover ledger");
 const r={m,count,orb,fo,fl,list};result.push(r);
 stash(result);emit({m,count,orb,fo,fl});
}

}

"use strict";
const ck=(v,s)=>{if(!v)throw Error(s);};
const sum=a=>a.reduce((s,v)=>s+v,0), dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0);
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
const key=x=>x.join(",");
function le(a,b){return a.every((v,i)=>v<=b[i]);}
const words=[];function gen(x,s){if(x.length===4){words.push(x);return;}for(let i=0;i<=s;i++)gen([...x,i],s-i);}
gen([],5);ck(words.length===126,"rank cap");
const units=Array.from({length:119},(_,m)=>Array.from({length:Math.max(0,m-1)},(_,i)=>i+1).filter(u=>gcd(m,u)===1));
const ax=Array.from({length:4},(_,j)=>Array.from({length:4},(_,i)=>i===j?1:0));
function rankMask(m,A){
 let t=1n,all=(1n<<BigInt(m))-1n;
 for(let k=0;k<5;k++){let u=t;for(const a of A)u|=((t<<BigInt(a))|(t>>BigInt(m-a)))&all;t=u;}
 return t===all;
}
function rankWordsCover(m,A){
 const list=Array.from({length:m},()=>[]);
 for(const w of words)list[dot(w,A)%m].push(w);
 return list;
}
function orbit(m,A){
 const M=new Map();
 for(const v of units[m]){const B=A.map(r=>v*r%m).sort((u,v)=>u-v);M.set(key(B),B);}
 return [...M.values()];
}
function makeLists(m,A){
 return rankWordsCover(m,A).map(L=>L.filter(w=>!L.some(u=>u!==w&&le(u,w))));
}
function heightLower(m,A){
 let H=Infinity;
 for(const B of orbit(m,A)){
  const P=B.map(r=>r+m),a=Array(m).fill(Infinity);
  for(const w of words){const g=dot(w,P),r=g%m;if(a[r]>g)a[r]=g;}
  H=Math.min(H,Math.max(...a));
 }
 return H;
}
function gauss(rows){
 let a=rows.map(r=>[...r[0],r[1]]),n=a.length;
 for(let j=0;j<n;j++){
  let p=j;for(let k=j+1;k<n;k++)if(Math.abs(a[k][j])>Math.abs(a[p][j]))p=k;
  if(Math.abs(a[p][j])<1e-10)return null;
  [a[p],a[j]]=[a[j],a[p]];const d=a[j][j];
  for(let k=j;k<=n;k++)a[j][k]/=d;
  for(let k=0;k<n;k++)if(k!==j){const u=a[k][j];if(u===0)continue;for(let l=j;l<=n;l++)a[k][l]-=u*a[j][l];}
 }
 return a.map(r=>r[n]);
}
function det(a){
 const b=a.map(r=>r.map(BigInt)),n=b.length;let sign=1n,d=1n;
 for(let i=0;i<n-1;i++){
  let j=i;while(j<n&&b[j][i]===0n)j++;
  if(j===n)return 0n;
  if(j!==i){[b[i],b[j]]=[b[j],b[i]];sign=-sign;}
  for(let j=i+1;j<n;j++)for(let k=i+1;k<n;k++)b[j][k]=(b[j][k]*b[i][i]-b[j][i]*b[i][k])/d;
  d=b[i][i];for(let j=i+1;j<n;j++)b[j][i]=0n;
 }
 return sign*b[n-1][n-1];
}
function multiplier(B){
 const t=B[0][0].map((_,i)=>B.map(z=>z[0][i]));let d=det(t);
 if(!d)return null;
 const values=[];
 for(let i=0;i<5;i++){
  const n=det(t.map((row,j)=>row.map((v,k)=>k===i?(j===4?1:0):v)));
  values.push(d<0n?-n:n);
 }
 return [d<0n?-d:d,values];
}
function scaledGoal(m,H){
 // D=2m(m+1); target Z/D <= 4 - [3(m-1)/(2H)].
 const M=BigInt(m),R=BigInt(H);
 return Number((8n*M*(M+1n)*R-3n*M*(M+1n)*(M-1n))/R);
}
let certified=0,branches=0,deepest=0,failControls=0;
function prove(m,A,goal,extra=[],depth=0){
 // On this branch true normalized weights satisfy x·gamma<=1 for every word in extra.
 const L=makeLists(m,A),f=10*(m+1);
 ck(L.every(B=>B.length),"actual covering support");
 const mandatory=L.filter(B=>B.length===1).map(B=>B[0]);
 const allowed=[...mandatory,...ax,...extra];
 const caps0=[...new Map([...mandatory,...extra].filter(w=>w.some(Boolean)).map(w=>[key(w),w])).values()];
 for(let j=0;j<4;j++)if(!caps0.some(w=>w[j]>0))caps0.push(ax[j]);
 const caps=caps0.filter(w=>!caps0.some(v=>v!==w&&le(w,v)));
 const rows=[...ax.map((x,j)=>[[...x.map(v=>-v),0],0,{kind:"nonnegative",j}]),...caps.map(w=>[[...w,0],1,{kind:"cap",w}])];
 function makeCut(X){
  const coeff=[0,0,0,0,1],choice=[];let rhs=0,total=0;
  for(const U of L){
   let v=1,w=null;for(const z of U){const e=dot(z,X);if(e<=v){v=e;w=z;}}
   choice.push(w);total+=f*v;
   if(w)for(let j=0;j<4;j++)coeff[j]-=f*w[j];else rhs+=f;
  }
  return {row:[coeff,rhs,{kind:"sum",choice}],actual:total};
 }
 function verifyDual(B,d,thetas){
  if(d<=0n||thetas.some(z=>z<0n))return false;
  let total=0n;const coeff=[0n,0n,0n,0n,0n];
  for(let i=0;i<5;i++){
   const [a,b,Z]=B[i],e=thetas[i];
   if(Z.kind==="nonnegative"){
    ck(b===0&&a.every((v,j)=>v===(j===Z.j?-1:0)),"valid positivity row");
   }else if(Z.kind==="cap"){
    ck(b===1&&a[4]===0&&a.slice(0,4).every((v,j)=>v===Z.w[j])&&allowed.some(w=>key(w)===key(Z.w)),"valid actual/conditionally selected cap");
   }else{
    const c=[0,0,0,0,1];let rhs=0;
    ck(Z.choice.length===m,"one genuine upper term per residue");
    for(let r=0;r<m;r++){
     const w=Z.choice[r];
     if(w===null){rhs+=f;continue;}
     ck(L[r].some(z=>key(z)===key(w)),"valid actual residue choice");
     for(let j=0;j<4;j++)c[j]-=f*w[j];
    }
    ck(b===rhs&&a.every((v,j)=>v===c[j]),"exact global residue cut row");
   }
   total+=BigInt(b)*e;for(let j=0;j<5;j++)coeff[j]+=BigInt(a[j])*e;
  }
  if(total>BigInt(goal)*d)return false;
  ck(coeff.every((x,j)=>x===(j===4?d:0n)),"exact dual vector equality");return true;
 }
 function opt(){
  let score=-Infinity,best=null;const n=rows.length;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)for(let l=k+1;l<n;l++)for(let q=l+1;q<n;q++){
   const B=[rows[i],rows[j],rows[k],rows[l],rows[q]],X=gauss(B);
   if(!X||X[4]<score-1e-7||rows.some(([a,b])=>dot(a,X)>b+1e-6))continue;
   if(X[4]>score+1e-7)score=X[4],best=X;
   if(X[4]<=goal+1e-7){const Q=multiplier(B);if(Q&&verifyDual(B,Q[0],Q[1]))return {cert:true};}
  }
  return {cert:false,best};
 }
 rows.push(makeCut([.25,.25,.25,.25]).row);
 const used=new Set([key(rows.at(-1)[0])+":"+rows.at(-1)[1]]);
 for(let p=0;p<15;p++){
  const z=opt();
  if(z.cert){certified++;return true;}
  if(!z.best)return false;
  const C=makeCut(z.best);
  if(C.actual>goal+1e-6){
   const missing=L.map((B,r)=>({B,r,v:Math.min(...B.map(w=>dot(w,z.best)))})).filter(o=>o.v>1+1e-7).sort((a,b)=>a.B.length-b.B.length||b.v-a.v||a.r-b.r);
   if(!missing.length||depth>=8){failControls++;return false;}
   // This optional numeric choice does not cover any branch: the true finite list does.
   const Q=L[missing[0].r];
   ck(Q.length>1&&Q.every(w=>!extra.some(u=>key(u)===key(w))),"new full disjunction with every true alternative");
   branches++;deepest=Math.max(deepest,depth+1);
   let ok=true;for(const w of Q)if(!prove(m,A,goal,[...extra,w],depth+1))ok=false;
   return ok;
  }
  const k=key(C.row[0])+":"+C.row[1];if(used.has(k))return false;
  used.add(k);rows.push(C.row);
 }
 return false;
}


const expect=[[70,326,7740],[71,146,10220],[72,176,3660],[73,60,4320],
 [74,70,2520],[75,89,3050],[76,25,900],[77,18,1050],[78,24,540],[79,10,780],
 [80,23,640],[81,5,270],[82,0,0],[83,5,410]];
let nLabels=0,nOrbits=0,nCover=0,nCoverLabels=0;
for(const {m,count,orb,fo,fl,list} of coverage){
 const R=expect[m-70]||[m,0,0];
 ck(R[0]===m&&fo===R[1]&&fl===R[2],"complete rank-five covering counts");
 nLabels+=count;nOrbits+=orb;nCover+=fo;nCoverLabels+=fl;
 for(const [a,b,c,d,sz] of list){
  const A=[a,b,c,d];
  ck(rankWordsCover(m,A).every(B=>B.length),"independent literal full coverage for every covering orbit");
  const H=heightLower(m,A),goal=scaledGoal(m,H);
  ck(prove(m,A,goal),"exact true rank-five head certificate");
 }
}
ck(nLabels===163724925&&nOrbits===3260140&&nCover===977&&nCoverLabels===36100,"exact independent ledgers");
ck(certified===977&&branches===0&&failControls===0,"all rank-five certificates close");
console.log(JSON.stringify({nLabels,nOrbits,nCover,nCoverLabels,certified,branches,deepest,failControls}));

