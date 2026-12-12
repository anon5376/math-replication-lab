
function simplex(P,obj){
 const n=P.length,N=4+n,A=[],B=Array.from({length:n},(_,i)=>4+i);
 for(let i=0;i<n;i++){const r=new Float64Array(N+1);for(let j=0;j<4;j++)r[j]=P[i][j];r[i+4]=1;r[N]=1;A.push(r);}
 const C=new Float64Array(N+1);for(let j=0;j<4;j++)C[j]=-obj[j];A.push(C);
 for(let t=0;t<256;t++){
  let s=0;while(s<N&&C[s]>=-1e-8)s++;
  if(s===N){
   const x=[0,0,0,0];for(let i=0;i<n;i++)if(B[i]<4)x[B[i]]=A[i][N];return {x,t};
  }
  let r=-1,v=Infinity;
  for(let i=0;i<n;i++)if(A[i][s]>1e-10){
   const q=A[i][N]/A[i][s];
   if(q<v-1e-9||Math.abs(q-v)<1e-9&&(r<0||B[i]<B[r])){r=i;v=q;}
  }
  if(r<0)return null;
  const h=A[r][s];for(let j=0;j<=N;j++)A[r][j]/=h;
  for(let i=0;i<=n;i++)if(i!==r){
   const q=A[i][s];if(Math.abs(q)<1e-12)continue;
   for(let j=0;j<=N;j++)A[i][j]-=q*A[r][j];
  }
  B[r]=s;
 }
 return null;
}

const signs=[];
for(let a=0;a<4;a++)for(let b=0;b<4;b++)if(a!==b)for(let c=0;c<4;c++)if(c!==a&&c!==b)for(let d=0;d<4;d++)if(d!==a&&d!==b&&d!==c){const U=[a,b,c,d];let inv=0;for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)inv+=+(U[i]>U[j]);signs.push([a,b,c,d,inv%2?-1:1]);}
function det(F){let v=0;const [A,B,C,D]=F;for(const [a,b,c,d,s] of signs)v+=s*A[a]*B[b]*C[c]*D[d];return v;}
const neg=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>i===j?-1:0));
function exact(P,S,m,lp){
 const c=S.map(v=>4*v),all=P.concat(neg);
 let act=all.filter((v,i)=>Math.abs(v.reduce((s,x,k)=>s+x*lp.x[k],0)-(i<P.length?1:0))<1e-7);
 function tryset(Q){
  for(let i=0;i<Q.length;i++)for(let j=i+1;j<Q.length;j++)for(let k=j+1;k<Q.length;k++)for(let l=k+1;l<Q.length;l++){
   const A=[Q[i],Q[j],Q[k],Q[l]],d=det(A);if(!d)continue;
   const V=[det([c,A[1],A[2],A[3]]),det([A[0],c,A[2],A[3]]),det([A[0],A[1],c,A[3]]),det([A[0],A[1],A[2],c])];
   if(V.some(x=>d*x<0))continue;
   let val=0;for(let q=0;q<4;q++)if(A[q].every(x=>x>=0))val+=Math.abs(V[q]);
   if(val>3*m*Math.abs(d))continue;
   for(let q=0;q<4;q++)if(A.reduce((s,x,j)=>s+V[j]*x[q],0)!==c[q]*d)throw Error("corrupt determinant");
   return true;
  }
  return false;
 }
 return tryset(act)||tryset(all);
}
const pop=new Uint8Array(65536);for(let i=1;i<65536;i++)pop[i]=pop[i&(i-1)]+1;
const pairs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
let overall={generated:0,tested:0,cert:0,small:0,best:0,exactWorst:null,miss:null,rows:[]};
for(let a=1;a<=3;a++)for(let b=a;b<=3;b++)for(let c=b;c<=3;c++)for(let d=c;d<=4;d++){
 const p=[a,b,c,d],Q=[];
 for(let i=0;i<=a;i++)for(let j=0;j<=b;j++)for(let k=0;k<=c;k++)for(let l=0;l<=d;l++)Q.push([i,j,k,l]);
 if(Q.length<31)continue;
 const B=Math.ceil(Q.length/32),step=[(b+1)*(c+1)*(d+1),(c+1)*(d+1),d+1,1];
 const masks=pairs.map(([j,k])=>{
  const r=[];for(let u=1;u<=p[j];u++)for(let v=1;v<=p[k];v++){
   const Z=new Uint32Array(B);
   for(let q=0;q<Q.length;q++)if(Q[q][j]>=u&&Q[q][k]>=v)Z[q>>>5]|=1<<(q&31);
   r.push({u,v,Z});
  }
  return r;
 });
 const rel=Array.from({length:7},()=>new Uint32Array(B));
 const rows={p,generated:0,tested:0,cert:0,small:0,best:0},choices=Array(6);
 for(let i=1;i<=a;i++)for(let j=1;j<=b;j++)for(let k=1;k<=c;k++)for(let l=1;l<=d;l++){
  if(a===b&&i>j||b===c&&j>k||c===d&&k>l)continue;
  const z=[i,j,k,l];
  if(d===4&&l!==1&&l!==2)continue;
  rel[0].fill(0);
  for(let q=0;q<Q.length;q++)if(Q[q].every((u,h)=>u>=z[h]))rel[0][q>>>5]|=1<<(q&31);
  const cand=masks.map((arr,id)=>{const [i,j]=pairs[id];return arr.filter(e=>{
   if(e.u<=z[i]&&e.v<=z[j])return false;
   if(d!==4||j!==3)return true;
   if(l===2)return e.v===1;
   return e.v===1||e.v===2&&e.u<z[i];
  });});
  function rec(r,upper=0){
   if(r===6){
    if(d===4&&l===1&&upper!==1)return;
    rows.generated++;
    const L=rel[r];let miss=0;
    for(let q=0;q<B;q++)miss+=pop[L[q]&65535]+pop[L[q]>>>16];
    const m=Q.length-miss;if(m<31){rows.small++;return;}
    rows.tested++;
    const S=[0,0,0,0],M=[];
    for(let k=0;k<Q.length;k++){
     if(L[k>>>5]&(1<<(k&31)))continue;
     const v=Q[k];
     for(let h=0;h<4;h++)S[h]+=v[h];
     let top=true;
     for(let h=0;h<4;h++)if(v[h]<p[h]){
      const q=k+step[h];
      if(!(L[q>>>5]&(1<<(q&31)))){top=false;break;}
     }
     if(top)M.push(v);
    }
    const lp=simplex(M,S);
    if(!lp)throw Error("missing discovery suggestion");
    const value=lp.x.reduce((s,v,i)=>s+v*S[i],0)/m;
    if(value>rows.best)rows.best=value;
    if(value>overall.best){overall.best=value;overall.exactWorst={p,z,choice:choices.map(e=>[e.u,e.v]),S,M,m,lp};}
    if(value>.75+1e-8||!exact(M,S,m,lp)){
     overall.miss={p,z,choice:choices.map(e=>[e.u,e.v]),S,M,m,lp,value};return;
    }
    rows.cert++;return;
   }
   for(const e of cand[r]){
    const next=upper+(d===4&&l===1&&pairs[r][1]===3&&e.v===2);if(next>1)continue;
    choices[r]=e;
    for(let b=0;b<B;b++)rel[r+1][b]=rel[r][b]|e.Z[b];
    rec(r+1,next);if(overall.miss)return;
   }
  }
  rec(0);if(overall.miss)break;
 }
 for(const name of ["generated","tested","cert","small"])overall[name]+=rows[name];
 overall.rows.push(rows);
 if(overall.miss)break;
}
if(overall.miss||overall.generated!==1047287||overall.tested!==1046816||overall.cert!==1046816||overall.small!==471)throw Error("incomplete geometry ledger");
console.log(JSON.stringify(overall));

