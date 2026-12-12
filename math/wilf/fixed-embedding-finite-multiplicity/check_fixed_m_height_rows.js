"use strict";
function ck(x,s){if(!x)throw Error(s);}
function lex(x,y){for(let i=0;i<x.length;i++)if(x[i]!==y[i])return x[i]-y[i];return 0;}
function apery(m,a) {
 const d=a.length,D=Array(m).fill(null),done=Array(m).fill(false);D[0]=[0,Array(d).fill(0)];
 for(let i=0;i<m;i++){
  let j=-1;for(let k=0;k<m;k++)if(!done[k]&&D[k]&&(j<0||D[k][0]<D[j][0]))j=k;
  if(j<0)return;done[j]=true;
  for(let t=0;t<d;t++){
   const w=D[j][0]+a[t],v=w%m,x=D[j][1].slice();x[t]++;
   if(!D[v]||w<D[v][0]||w===D[v][0]&&lex(x,D[v][1])<0)D[v]=[w,x];
  }
 }
 return D;
}
const plus=(a,b)=>a.map((x,i)=>x+b[i]),minus=(a,b)=>a.map((x,i)=>x-b[i]),
  meet=(a,b)=>a.map((x,i)=>Math.min(x,b[i])),rank=x=>x.reduce((a,b)=>a+b,0),
  mod=(x,m)=>(x%m+m)%m,key=x=>x.join(",");


function compositions(s,d,fn,p=[]){
 if(d===1){fn([...p,s]);return;}
 for(let j=0;j<=s;j++)compositions(s-j,d-1,fn,[...p,j]);
}
let tests=0, inequalities=0, nonprimitive=0;
for(const [m,a] of [[5,[6,7,13]],[13,[22,23,25]],[20,[23,27,29,32,35,36]],
 [12,[25,34,39]],[19,[41,49,52]],[26,[52+1,52+9,52+17]],[17,[100,113,142]]]){
 const D=apery(m,a),d=a.length,e=d+1,rr=a.map(x=>x%m),q=a.map(x=>Math.floor(x/m)),
        dot=(x,y)=>x.reduce((s,t,i)=>s+t*y[i],0);
 if(!D||new Set(rr).size!==d)continue;
 let H=0,star=0,genus=0,count=0,W2,lc=0;
 const rows=[],rvec=Array(d).fill(0),rc=Array(d).fill(0),lim=2*e*m*m;
 for(let r=0;r<m;r++){
  const [w,x]=D[r],ell=(dot(rr,x)-r)/m;
  ck(Number.isInteger(ell)&&ell>=0&&ell<=m-2&&rank(x)<=m-1,"true canonical finite word");
  if(w>H){H=w;star=r;}
  genus+=(w-r)/m;lc+=ell;
  x.forEach((t,i)=>{rvec[i]+=t;});
 }
 for(let s=0;s<m;s++)compositions(s,d,y=>{
  const r=mod(dot(rr,y),m),x=D[r][1],ly=(dot(rr,y)-r)/m,lx=(dot(rr,x)-r)/m;
  if(key(y)!==key(x)){
   const b=ly-lx-(lex(y,x)<0?1:0),a0=minus(x,y);
   ck(Math.abs(b)<=m&&a0.every(t=>Math.abs(t)<=m),"generic canonical row bound");
   ck(dot(a0,q)<=b,"canonical strict lex row");
   inequalities++;
  }
  for(let i=0;i<d;i++)if(r===rr[i]&&(y[i]!==1||rank(y)!==1)){
   if(dot(y,a)<=a[i])nonprimitive++;
  }
 });
 for(let r=0;r<m;r++) {
  const x=D[r][1],z=D[star][1],lx=(dot(rr,x)-r)/m,lz=(dot(rr,z)-star)/m, 
    rhs=lz-lx+Math.floor((star-r)/m),a0=minus(x,z);
  ck(Math.abs(rhs)<=m&&dot(a0,q)<=rhs,"actual maximum row");
 }
 const xx=D[star][1],lstar=(dot(rr,xx)-star)/m,
  w0=d*(m*lstar+star-m+1)-e*lc, W=d*(H-m+1)-e*genus,
  wc=xx.map((xi,i)=>d*m*xi-e*rvec[i]);
 ck(wc.every(x=>Math.abs(x)<=e*m*m)&&Math.abs(-1-w0)<=e*m*m,"single large Wilf row");
 ck(W===dot(wc,q)+w0,"exact Wilf row");
 tests++;
}
ck(nonprimitive>0,"equal-weight decomposable proposed generator checked");
console.log("Exact fixed-m ILP rows checked: "+tests+" sections, "+inequalities+" minimum comparisons; "+nonprimitive+" decomposable controls.");

