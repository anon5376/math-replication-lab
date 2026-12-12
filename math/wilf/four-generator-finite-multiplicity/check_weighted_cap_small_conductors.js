"use strict";
function ck(x,s){if(!x)throw Error(s);}
const F=32768, ppm=6253; // allowed actual span strictly less than 6.253 m.
const C=r=>(r+3)*(r+2)*(r+1)/6,V=r=>C(r)+Math.floor(r/2)*Math.ceil(r/2)*(r+1);
function fd(n,d){let q=Math.floor(n/d);while((q+1)*d<=n)q++;while(q*d>n)q--;return q;}
function comp(a,t){
 if(t<0)return 0;let n=0;
 for(let i=0;i*a[0]<=t;i++)for(let j=0;i*a[0]+j*a[1]<=t;j++)n+=1+fd(t-i*a[0]-j*a[1],a[2]);return n;
}
function pos(a,t,mask){
 const w=[];for(let j=0;j<3;j++)if(mask>>j&1){w.push(a[j]);t-=a[j];}
 if(t<0)return 0;
 if(w.length===0)return 1;
 if(w.length===1)return 1+fd(t,w[0]);
 if(w.length===2){let n=0;for(let i=0;i*w[0]<=t;i++)n+=1+fd(t-i*w[0],w[1]);return n;}
 return comp(w,t);
}
function sign(a,p,q){
 const U=Array.from({length:8},(_,i)=>pos(a,p,i)),V=Array.from({length:8},(_,i)=>pos(a,q,i));let n=0;
 for(let i=0;i<8;i++)for(let j=0;j<8;j++)if(!(i&j))n+=U[i]*V[j];return n;
}
let out=[], nodes=0, peak=0;
for(let R=1;R<=7;R++){
 const minm=Math.max(101,V(R)), u0=Math.max(1,Number(BigInt(F)*BigInt(1000*(minm-2)-ppm*(R+1))/BigInt(1000*(minm-2))));
 let stack=[[u0,F,u0,F,R*F,(R+1)*F,0]], stats=[0,0,0,0,0],witness=[];
 while(stack.length){
  const [a,b,c,d,h,k,z]=stack.pop();stats[0]++;peak=Math.max(peak,z);
  if(a>d){stats[1]++;continue;}
  const hi=comp([a,Math.max(a,c),F],k),lo=comp([Math.min(b,d),d,F],h);
  const L=Math.max(lo,minm),U=Math.min(246,hi);
  if(L>U){stats[2]++;continue;}
  if((F-Math.min(b,d))*(L-2)*1000>ppm*k){stats[3]++;continue;}
  let M=0;
  for(const p of [Math.floor(R/2)*F,Math.floor(h/2),Math.floor(h/2-F/4),Math.floor(h/2+F/4)]){
   if(p>=0&&p<=h)M=Math.max(M,sign([Math.min(b,d),d,F],p,h-p));
  }
  if(M>U){stats[4]++;continue;}
  const widths=[(b-a)*R,(d-c)*R,k-h],i=widths.indexOf(Math.max(...widths));
  if(z>70||widths[i]<=1){witness.push([a,b,c,d,h,k,L,U,M]);break;}
  if(i===0){const m=Math.floor((a+b)/2);stack.push([a,m,c,d,h,k,z+1],[m,b,c,d,h,k,z+1]);}
  if(i===1){const m=Math.floor((c+d)/2);stack.push([a,b,c,m,h,k,z+1],[a,b,m,d,h,k,z+1]);}
  if(i===2){const m=Math.floor((h+k)/2);stack.push([a,b,c,d,h,m,z+1],[a,b,c,d,m,k,z+1]);}
 }
 out.push([R,stats,witness]);nodes+=stats[0];
}

ck(out.every(x=>x[2].length===0),"all rational small boxes decided");
for(let R=1;R<=19;R++){
 const m0=Math.max(247,V(R)), num=61*(R+1)*(R+1),den=10*(m0-2)-61*(R+1);
 ck(den>0,"linear rank denominator");
 const k=fd(num+den-1,den);
 ck(m0>C(R+k),"large-m rank contradiction");
}
ck(20n*561n**3n>8n*761n**3n,"strict signed weighted volume cutoff");
ck(6547n*91n>2000n*297n,"strict low-G heavy bound");
ck(99n**3n*1000n>6n*6253n*16n**2n*101n,"low-G ordinary volume contradiction");
ck(594n*1000n<6253n*95n&&30n*490n<61n*241n,"adjacent remainder span bounds");
console.log("All "+nodes+" exact rational low-weighted-cap boxes excluded; maximum subdivision depth "+peak+".");
console.log("Nineteen exact large-m rank contradictions passed.");


