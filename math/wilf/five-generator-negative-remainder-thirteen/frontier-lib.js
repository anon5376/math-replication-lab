
const o=(v,...x)=>{if(!v)throw Error(JSON.stringify(x,(_,v)=>typeof v==="bigint"?v.toString():v))};
const J=(R,s)=>((R-1)*s-21)/3; // total j count 4*x
function circuit(R,s,j){
 const r=BigInt(R),q=BigInt(s),A=r*q-13n,B=8n*A+1n,w=(65n+8n*BigInt(j))*A-q;
 return A>=660n*q&&(183n*w>=8n*q*B||A*w>=32n*q*q*B);
}
function transfer(R,s,j){
 if(s<261)return false;
 const r=BigInt(R),q=BigInt(s),A=r*q-13n,B=8n*A+1n,w=(65n+8n*BigInt(j))*A-q;
 if(7n*w>=104n*B)return 8n*q*B+r*(w<q*B?w:q*B)>=14176n*B;
 return (8n*q*B+r*w-14176n*B)*r*w>=(416n*B-28n*w)*(q*B+(4n*r+3n)*w);
}
function cut(fn,R,s,M){
 let a=0,b=M;while(a<b){const j=(a+b)>>1;if(fn(R,s,j))b=j;else a=j+1;}
 o(!a||!fn(R,s,a-1),"last before cut",R,s,a); o(a===M||fn(R,s,a),"first cut",R,s,a);
 return a;
}
function row(R,s){
 const M=J(R,s);o(Number.isInteger(M)&&M>=4,"physical exact j",R,s,M);
 const c=cut(circuit,R,s,M),t=cut(transfer,R,s,M),n=Math.min(c,t);
 return {R,s,M,n,circ:M-c,ideal:c-n};
}
function bounds(lo,hi){
 let widths=0,leftwidths=0,total=0n,residual=0n,circ=0n,ideal=0n,smax=0,largest=null;
 const rows=[];
 for(let R=lo;R<=hi;R+=6){
  let w=0,r=0,rr=0,ll=0,cc=0,tt=0;
  for(let s=(R-1)%8;s<=2787;s+=8)if((R-1)*s>=33){
   const a=row(R,s); widths++;w++;total+=BigInt(a.M);rr+=a.M;circ+=BigInt(a.circ);cc+=a.circ;ideal+=BigInt(a.ideal);tt+=a.ideal;
   if(a.n){leftwidths++;r++;residual+=BigInt(a.n);ll+=a.n;smax=Math.max(smax,s);if(largest===null||a.n>largest.n)largest=a;}
  }
  rows.push({R,widths:w,leftwidths:r,total:rr,residual:ll,circ:cc,ideal:tt});
 }
 o(total===residual+circ+ideal,"disjoint price totals",total,residual,circ,ideal);
 return {widths,leftwidths,total,residual,circ,ideal,smax,largest,rows};
}

function heavy(R,s,j){
 const r=BigInt(R),q=BigInt(s),A=r*q-13n,B=8n*A+1n,w=(65n+8n*BigInt(j))*A-q;
 return A>=110n*q&&w>=4n*q*B&&3n*w*(A-84n*q-284n)>8n*q*A*B;
}
function makeavg(R,s){
 const q=BigInt(s),A=BigInt(R)*q-13n,B=8n*A+1n,x=BigInt(J(R,s))/4n,D=24n*q+22n,E=D+11n*q;
 if(s<3||A-q<=D)return null;
 const K=144n*A*A-384n*A*(q+D)-240n*E*E,qB=q*B,pre=288n*A*q;
 return j=>{
  const w=(65n+8n*BigInt(j))*A-q,D0=qB+w,G=pre*D0,M=w>qB?w:qB,a=w/4n;
  return B*w*2n*q*K-(50n*w+32n*x+12n*A)*G-26n*M*(G/q)-20n*D0*((q-1n)*A+3n*q*q)*(G/(q*A))+(21n*a+3n)*(G/2n);
 };
}
function exactInterval(f,N){
 if(!f||!N)return null;
 let lo=0,hi=N-1;
 while(lo<hi){const j=(lo+hi)>>1;if(f(j)<=f(j+1))lo=j+1;else hi=j;}
 const q=lo;if(f(q)<=0n)return null;
 lo=0;while(lo<hi){const j=(lo+hi)>>1;if(f(j)>0n)hi=j;else lo=j+1;} const L=lo;
 lo=q;hi=N;while(lo<hi){const j=(lo+hi)>>1;if(f(j)>0n)lo=j+1;else hi=j;} const U=lo;
 o(f(L)>0n&&f(U-1)>0n&&(!L||f(L-1)<=0n)&&(U===N||f(U)<=0n),"exact positive interval endpoints",L,U,q,N);
 return [L,U];
}
function frontier(R,s){
 const v=row(R,s),n=cut(heavy,R,s,v.n),f=makeavg(R,s),I=exactInterval(f,n),F=I?[[0,I[0]],[I[1],n]].filter(([l,h])=>l<h):n?[[0,n]]:[];
 return {...v,avg:I?I[1]-I[0]:0,heavy:v.n-n,left:F.reduce((a,[l,h])=>a+h-l,0),ranges:F,amin:I?.[0]??null};
}
function newbounds(lo,hi){
 let widths=0,leftwidths=0,total=0n,residual=0n,circ=0n,ideal=0n,heav=0n,avg=0n,smax=0,Rmax=0,largest=null;
 const rows=[],samples=[];
 for(let R=lo;R<=hi;R+=6){
  let w=0,r=0,rr=0,ll=0,cc=0,tt=0,hh=0,aa=0;
  for(let s=(R-1)%8;s<=2787;s+=8)if((R-1)*s>=33){
   const v=frontier(R,s);widths++;w++;total+=BigInt(v.M);rr+=v.M;circ+=BigInt(v.circ);cc+=v.circ;ideal+=BigInt(v.ideal);tt+=v.ideal;heav+=BigInt(v.heavy);hh+=v.heavy;avg+=BigInt(v.avg);aa+=v.avg;
   if(v.left){leftwidths++;r++;residual+=BigInt(v.left);ll+=v.left;smax=Math.max(smax,s);Rmax=R;if(largest===null||v.left>largest.left)largest=v;}
   if((R===658&&s===353)||(R<500&&v.avg>0&&samples.length<12))samples.push(v);
  }
  rows.push({R,widths:w,leftwidths:r,total:rr,residual:ll,circ:cc,ideal:tt,heavy:hh,avg:aa});
 }
 o(total===residual+circ+ideal+heav+avg,"disjoint price totals",total,residual,circ,ideal,heav,avg);
 return {widths,leftwidths,total,residual,circ,ideal,heavy:heav,avg,smax,Rmax,largest,rows,samples};
}

module.exports={frontier};
