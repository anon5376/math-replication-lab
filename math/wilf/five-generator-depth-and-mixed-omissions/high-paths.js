"use strict";
const emit = x => console.log(JSON.stringify(x));
const stash = x => console.log(JSON.stringify(x));

const ck=(x,s)=>{if(!x)throw Error(s);};
const ord=[];
for(let a=0;a<=6;a++)for(let b=0;b<=6-a;b++)for(let c=0;c<=6-a-b;c++)for(let d=0;d<=6-a-b-c;d++)ord.push([a,b,c,d]);
ord.sort((x,y)=>x[0]+x[1]+x[2]+x[3]-y[0]-y[1]-y[2]-y[3]);
const A0=new Int8Array(ord.map(x=>x[0])),A1=new Int8Array(ord.map(x=>x[1])),A2=new Int8Array(ord.map(x=>x[2])),A3=new Int8Array(ord.map(x=>x[3]));
const rows=[];
for(let m=31;m<=69;m++){
 const cap=7*m+6, unseen=new Int32Array(m);let token=0,supports=0,first=0,leaves=0,branches=0,min=Infinity,near=null;
 const V=new Int32Array(m),Q=new Int32Array(m);
 function covers(a,b,c,d){
  token++;let ct=0;
  for(let k=0;k<210;k++){
   const v=A0[k]*a+A1[k]*b+A2[k]*c+A3[k]*d;if(v>cap)continue;
   const r=v%m;if(unseen[r]!==token){unseen[r]=token;if(++ct===m)return true;}
  }
  return false;
 }
 function costs(a){
  V.fill(cap+1);V[0]=0;
  for(let j=0;j<6;j++){
   Q.set(V);for(let r=0;r<m;r++)if(V[r]<=cap)for(const w of a){
    const t=V[r]+w,v=t%m;if(t<Q[v]&&t<=cap)Q[v]=t;
   }
   V.set(Q);
  }
  let H=0,G=0;for(let r=0;r<m;r++){
   const w=V[r];ck(w<=cap&&(w-r)%m===0,"directed weighted path replay");
   H=Math.max(H,w);G+=(w-r)/m;
  }
  return {H,g:G,W:4*(H-m+1)-5*G};
 }
 for(let a=1;a<m;a++)for(let b=a+1;b<m;b++)for(let c=b+1;c<m;c++)for(let d=c+1;d<m;d++){
  supports++;const X=[m+a,m+b,m+c,m+d];if(!covers(...X))continue;first++;
  function walk(j){
   if(j===4){
    leaves++;
    const v=costs(X);
    if(v.H>=6*m+6&&v.W<min){min=v.W;near={A:X.slice().sort((x,y)=>x-y),...v};}
    return;
   }
   const x=X[j];
   for(let u=x;u<=cap;u+=m){
    X[j]=u;branches++;
    if(!covers(...X))break;
    walk(j+1);
   }
   X[j]=x;
  }
  walk(0);
 }
 ck(min>=0,"independent no negative leaf");
 rows.push({m,supports,first,leaves,branches,min:Number.isFinite(min)?min:null,near});
 if(m%5===0)emit(rows.at(-1));
}
stash(rows);

