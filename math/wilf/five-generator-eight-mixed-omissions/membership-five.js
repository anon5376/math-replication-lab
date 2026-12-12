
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

const ix=[0,1,2,3],SUP=[];
for(let v=0;v<16;v++){const i=ix.filter(k=>v>>k&1);if(i.length>=2)SUP.push({v,i});}
function perms(v){
 const seen=new Set(),r=[];
 function a(i){if(i===v.length){const key=v.join();if(!seen.has(key)){seen.add(key);r.push(v.slice());}return;}
  for(let j=i;j<v.length;j++){[v[i],v[j]]=[v[j],v[i]];a(i+1);[v[i],v[j]]=[v[j],v[i]];}
 }a(0);return r;
}
const opts={
 "3":[[1,[[1,1,1]]]],
 "5":[[2,perms([1,1,2,2,2])]],
 "4":[
  [1,[[1,1,1,1]]],
  [2,[...perms([1,1,1,2]),...perms([1,1,2,2]),...perms([1,2,2,2])]],
  [3,[...perms([1,1,1,2]),...perms([2,2,2,3]),...perms([1,2,2,3]),...perms([1,2,2,2])]],
  [4,perms([1,1,1,2])],[5,perms([1,1,1,2])]
 ]
};
const out={supports:0,raw:0,profiles:0,smallBox:0,paidScanner:0,small:0,cert:0,worst:0,rows:{},miss:null};
function hot(p,T,j){
 const I=ix.filter(i=>i!==j),C=T.filter(z=>z[j]),O=T.filter(z=>!z[j]),X=[0,0,0,0];
 function go(k){
  if(k<3){const i=I[k];for(let x=0;x<=p[i];x++){X[i]=x;if(go(k+1))return true;}return false;}
  const B=z=>I.reduce((m,i)=>m+(X[i]<z[i]?1<<i:0),0),pc=x=>(x&1)+((x>>1)&1)+((x>>2)&1)+((x>>3)&1);
  let mask0=0;
  for(const z of O){const b=B(z);if(!b)return false;if(pc(b)===2)mask0|=1<<b;}
  const stop=[],Y=[];let len=p[j]+1;
  for(const z of C){const b=B(z),count=pc(b);
   if(!count){len=Math.min(len,z[j]);stop.push(z);}
   if(count)Y.push([z,b,count]);
  }
  if(len<2||len>4)return false;
  const end=p.slice(),first=[0,0,0,0],initial=[0,0,0,0];let drops=0,S=0,mask1=mask0;
  for(const [z,b,n] of Y)if(n===2&&z[j]===1)mask1|=1<<b;
  for(let u=1;u<len;u++){
   const temp=end.slice();
   for(const [z,b,n] of Y)if(n===1&&z[j]===u){
    const i=I.find(i=>b===1<<i);temp[i]=Math.min(temp[i],z[i]-1);
   }
   for(const i of I)if(temp[i]<end[i]){
    const len=u-first[i];if(!first[i])initial[i]=len;
    S+=len*len;first[i]=u;end[i]=temp[i];drops++;
   }
  }
  for(const i of I){S+=(len-first[i])**2;if(!first[i])initial[i]=len;}
  const bp=[];for(let i=0;i<3;i++)for(let k=i+1;k<3;k++)bp.push([I[i],I[k],1<<((1<<I[i])|(1<<I[k]))]);
  if(len===2)return drops===3&&bp.every(([i,k,m])=>mask0&m);
  if(len<p[j]+1||drops!==4)return false;
  let need=len*(len+2)-S;if(need<=0)return false;
  for(const [i,k,m] of bp)if(!(mask0&m)){
   if(2*Math.min(initial[i],initial[k])*Math.max(0,len+1-initial[i]-initial[k])>=need)return false;
   if(len===3&&initial[i]===2&&initial[k]===2&&!(mask1&m))return false;
  }
  return true;
 }
 return go(0);
}
const counts=[0,0,0,0],L=[];
function occupations(){
 const T=Array.from({length:7},()=>[0,0,0,0]),P=[0,0,0,0];
 const at=ix.map(i=>L.map((r,j)=>SUP[r].v>>i&1?j:-1).filter(j=>j>=0));
 const pattern=counts.join(""),R=out.rows[pattern]??=( {supports:0,raw:0,profiles:0,paidScanner:0,smallBox:0,small:0,cert:0});
 out.supports++;R.supports++;
 function choose(j){
  if(j<4){
   for(const [p,AA] of opts[counts[j]]){
    if(j&&counts[j]===counts[j-1]&&P[j-1]>p)continue;
    P[j]=p;
    for(const a of AA){
     for(let i=0;i<a.length;i++)T[at[j][i]][j]=a[i];
     let ok=true;
     // Equal support slots may be canonically ordered lexicographically.
     for(let g=1;g<7;g++)if(L[g]===L[g-1]){
      let c=0;while(c<=j&&T[g][c]===T[g-1][c])c++;
      if(c<=j&&T[g][c]<T[g-1][c]){ok=false;break;}
     }
     if(ok)choose(j+1);
    }
   }
   return;
  }
  out.raw++;R.raw++;
  let mbox=P.reduce((s,x)=>s*(x+1),1);
  if(mbox<38){out.smallBox++;R.smallBox++;return;} // seven distinct omissions are outside D
  for(let a=0;a<7;a++)for(let b=0;b<7;b++)if(a!==b&&(SUP[L[a]].v&SUP[L[b]].v)===SUP[L[a]].v&&T[a].every((x,i)=>x<=T[b][i]))return;
  out.profiles++;R.profiles++;
  if(ix.some(j=>!hot(P,T,j))){out.paidScanner++;R.paidScanner++;return;}
  const Q=[],A=[];
  for(let i=0;i<=P[0];i++)for(let j=0;j<=P[1];j++)for(let k=0;k<=P[2];k++)for(let l=0;l<=P[3];l++)Q.push([i,j,k,l]);
  const B=new Uint8Array(Q.length),S=[0,0,0,0];let m=0;
  for(let q=0;q<Q.length;q++){
   const x=Q[q];if(T.some(z=>z.every((r,i)=>r<=x[i])))continue;
   B[q]=1;m++;for(let i=0;i<4;i++)S[i]+=x[i];
  }
  if(m<31){out.small++;R.small++;return;}
  const step=[(P[1]+1)*(P[2]+1)*(P[3]+1),(P[2]+1)*(P[3]+1),P[3]+1,1];
  for(let q=0;q<Q.length;q++)if(B[q]){
   const x=Q[q];if(!x.some((v,i)=>v<P[i]&&B[q+step[i]]))A.push(x);
  }
  const w=simplex(A,S);
  if(!w||!exact(A,S,m,w)){out.miss={P:P.slice(),T:T.map(v=>v.slice()),m,S,A,w};throw Error(JSON.stringify(out.miss));}
  const val=w.x.reduce((s,v,i)=>s+v*S[i],0)/m;
  if(val>out.worst)out.worst=val;
  out.cert++;R.cert++;
 }
 choose(0);
}
function suport(first,n){
 if(!n){
  if(counts[0]!==5||counts.some((v,i)=>v<3||i&&v>counts[i-1]))return;
  occupations();return;
 }
 for(let s=first;s<SUP.length;s++){
  const r=SUP[s];if(r.i.some(i=>counts[i]>=5))continue;
  L.push(s);for(const i of r.i)counts[i]++;
  suport(s,n-1);for(const i of r.i)counts[i]--;L.pop();
 }
}
suport(0,7);
if(out.miss||out.supports!==471||out.raw!==19911091||out.profiles!==317935||out.smallBox!==17922||out.paidScanner!==317761||out.small!==23||out.cert!==151)throw Error("incomplete membership-five ledger");
console.log(JSON.stringify(out));

