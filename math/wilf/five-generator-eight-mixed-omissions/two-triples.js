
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

const axes=[0,1,2,3],gate=[0,3],core=[1,2];
const out={generated:0,paidScanner:0,tested:0,cert:0,small:0,worst:0,rows:[],witness:null};
const pp=(i,j,u,v)=>{const z=[0,0,0,0];z[i]=u;z[j]=v;return z;};
function gateRows(p,a){
 const F=[];
 for(let u=1;u<=p[a];u++)for(let v=1;v<=p[1];v++)for(let w=1;w<=p[2];w++)
 for(let r=u+1;r<=p[a];r++)for(let x=1;x<=p[1];x++)
 for(let s=u+1;s<=p[a];s++)for(let y=1;y<=p[2];y++){
  const z=pp(a,1,u,v);z[2]=w;
  F.push([pp(a,1,r,x),pp(a,2,s,y),z]);
 }
 return F;
}
function hot(p,T,j){
 const C=T.filter(v=>v[j]),O=T.filter(v=>!v[j]);
 const L=[0,0,0,0],U=p.slice(),X=[0,0,0,0],path=axes.filter(i=>i!==j);
 for(const v of O)if(v.filter(Boolean).length===3){
  // If an outside triple exists, the other two omitted pairs use its gate.
  // The necessary distinct third blocker is therefore precisely {1,2}.
  U[1]=Math.min(U[1],v[1]-1);U[2]=Math.min(U[2],v[2]-1);
  const a=v[0]?0:3;L[a]=Math.max(L[a],v[a]);
 }else for(let i=0;i<4;i++)if(v[i])U[i]=Math.min(U[i],v[i]-1);
 function at(k){
  if(k<3){const i=path[k];for(let u=L[i];u<=U[i];u++){X[i]=u;if(at(k+1))return true;}return false;}
  let len=p[j]+1;const reduc=[];
  for(const z of C){
   let b=0,last=-1;
   for(const i of path)if(X[i]<z[i])b++,last=i;
   if(!b)len=Math.min(len,z[j]);
   if(b===1)reduc.push([last,z[j],z[last]-1]);
  }
  if(len<2||len>4)return false;
  const H=p.slice(),first=[0,0,0,0];let breaks=0,S=0;
  for(let u=1;u<len;u++){
   const K=H.slice();
   for(const [i,l,c] of reduc)if(l===u)K[i]=Math.min(K[i],c);
   for(const i of path)if(K[i]<H[i]){S+=(u-first[i])**2;first[i]=u;breaks++;H[i]=K[i];}
  }
  for(const i of path)S+=(len-first[i])**2;
  return len===2?breaks===3:breaks===4&&S<len*(len+2);
 }
 return at(0);
}
for(let a=1;a<=3;a++)for(let d=a;d<=4;d++)for(let b=1;b<=3;b++)for(let c=b;c<=4;c++){
 if(d===4&&c===4)continue;
 const p=[a,b,c,d],row={p,generated:0,paidScanner:0,small:0,tested:0,cert:0};
 const Q=[];
 for(let i=0;i<=a;i++)for(let j=0;j<=b;j++)for(let k=0;k<=c;k++)for(let l=0;l<=d;l++)Q.push([i,j,k,l]);
 if(Q.length<31)continue;
 const step=[(b+1)*(c+1)*(d+1),(c+1)*(d+1),d+1,1],LA=gateRows(p,0),LD=gateRows(p,3);
 for(let i=0;i<LA.length;i++)for(let j=(a===d?i:0);j<LD.length;j++)for(let u=1;u<=a;u++)for(let v=1;v<=d;v++){
  const T=[...LA[i],...LD[j],pp(0,3,u,v)];
  row.generated++;
  if(axes.some(k=>!hot(p,T,k))){row.paidScanner++;continue;}
  const P=new Uint8Array(Q.length),S=[0,0,0,0],M=[];let m=0;
  for(let k=0;k<Q.length;k++){
   const x=Q[k];if(T.some(z=>z[0]<=x[0]&&z[1]<=x[1]&&z[2]<=x[2]&&z[3]<=x[3]))continue;
   P[k]=1;m++;for(let j=0;j<4;j++)S[j]+=x[j];
  }
  if(m<31){row.small++;continue;}
  for(let k=0;k<Q.length;k++)if(P[k]){
   const x=Q[k];if(!x.some((v,j)=>v<p[j]&&P[k+step[j]]))M.push(x);
  }
  row.tested++;
  const lp=simplex(M,S);
  if(!lp||!exact(M,S,m,lp))throw Error(JSON.stringify({p,T,m,S,M,lp}));
  row.cert++;
  const f=lp.x.reduce((n,v,j)=>n+v*S[j],0)/m;
  if(f>out.worst)out.worst=f,out.witness={p,T,m,S,M,lp};
 }
 for(const k of ["generated","paidScanner","small","tested","cert"])out[k]+=row[k];
 out.rows.push(row);
}
if(out.generated!==12637667||out.paidScanner!==12637658||out.small!==0||out.tested!==9||out.cert!==9)throw Error("incomplete two-triple ledger");
console.log(JSON.stringify(out));

