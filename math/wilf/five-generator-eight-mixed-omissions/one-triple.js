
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

let out={generated:0,cert:0,small:0,worst:0,witness:null,branches:{complete:{generated:0,cert:0,small:0},TB:{generated:0,cert:0,small:0},TA:{generated:0,cert:0,small:0}}};
const pairs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
function go(p,T,pairList,mode){
 const Q=[];
 for(let i=0;i<=p[0];i++)for(let j=0;j<=p[1];j++)for(let k=0;k<=p[2];k++)for(let l=0;l<=p[3];l++)Q.push([i,j,k,l]);
 const step=[(p[1]+1)*(p[2]+1)*(p[3]+1),(p[2]+1)*(p[3]+1),p[3]+1,1];
 if(Q.length<31)return;
 const selected=[],max=p.indexOf(4);
 function rec(r,cap2=0){
  if(r===pairList.length){
   if(max>=0&&T[max]===1&&cap2!==1)return;
   const D=new Uint8Array(Q.length);
   let m=0;const S=[0,0,0,0],M=[];
   for(let k=0;k<Q.length;k++){
    const z=Q[k];
    if(T.every((v,j)=>v<=z[j]))continue;
    if(selected.some(x=>z[x.i]>=x.u&&z[x.j]>=x.v))continue;
    D[k]=1;m++;for(let j=0;j<4;j++)S[j]+=z[j];
   }
   out.generated++;out.branches[mode].generated++;
   if(m<31){out.small++;out.branches[mode].small++;return;}
   for(let k=0;k<Q.length;k++)if(D[k]){
    const z=Q[k];
    if(!z.some((v,j)=>v<p[j]&&D[k+step[j]]))M.push(z);
   }
   const A=simplex(M,S);
   if(!A||!exact(M,S,m,A))throw Error(JSON.stringify({p,T,choice:selected,m,S,M}));
   const f=A.x.reduce((s,z,j)=>s+z*S[j],0)/m;
   if(f>out.worst)out.worst=f,out.witness={p,T,m,selected:selected.slice(),S,M,x:A.x,mode};
   out.cert++;out.branches[mode].cert++;return;
  }
  const [i,j]=pairList[r];
  for(let u=1;u<=p[i];u++)for(let v=1;v<=p[j];v++){
   if(u<=T[i]&&v<=T[j])continue;
   if(mode==="complete"&&j===3&&v!==1)continue;
   if(r>0&&pairList[r-1][0]===i&&pairList[r-1][1]===j&&(u<=selected[r-1].u||v>=selected[r-1].v))continue;
   let f=cap2;
   if(max>=0&&(i===max||j===max)){
    const z=i===max?u:v,ext=i===max?j:i,w=i===max?v:u;
    if(ext===3&&z!==1)continue;
    if(T[max]===2){if(z!==1)continue;}
    else if(T[max]===1){
     if(z===2&&ext!==3&&w<T[ext])f++;else if(z!==1)continue;
     if(f>1)continue;
    }else continue;
   }
   selected.push({i,j,u,v});rec(r+1,f);selected.pop();
  }
 }
 rec(0);
}
for(let a=1;a<=3;a++)for(let b=a;b<=3;b++)for(let c=b;c<=4;c++){
 const p=[a,b,c,1];
 for(let u=1;u<=a;u++)for(let v=1;v<=b;v++)for(let w=1;w<=c;w++){
  if(a===b&&u>v||b===c&&v>w)continue;
  go(p,[u,v,w,0],pairs,"complete");
 }
}
for(let b=1;b<=3;b++)for(let u=1;u<=2;u++){
 for(let v=1;v<=b;v++)
  go([2,b,1,1],[u,v,1,0],[[0,1],[0,1],[0,2],[0,3],[1,3],[2,3]],"TB");
 go([2,b,1,1],[u,0,1,1],[[0,1],[0,1],[0,2],[0,3],[1,2],[1,3]],"TA");
}
if(out.generated!==64864||out.cert!==49722||out.small!==15142||out.branches.TB.cert||out.branches.TA.cert)throw Error("incomplete ledger");
console.log(JSON.stringify(out));

