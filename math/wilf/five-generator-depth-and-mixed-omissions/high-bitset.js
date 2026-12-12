"use strict";
const emit = x => console.log(JSON.stringify(x));
const stash = x => console.log(JSON.stringify(x));

const ck=(v,s)=>{if(!v)throw Error(s);};
const out=[];
const ws=[];for(let a=0;a<=6;a++)for(let b=0;b<=6-a;b++)for(let c=0;c<=6-a-b;c++)for(let d=0;d<=6-a-b-c;d++)ws.push([a,b,c,d]);
for(let m=31;m<=69;m++){
 const B=7*m+6,L=6*m+6,M=BigInt(m),full=(1n<<M)-1n,bits=(1n<<BigInt(B+1))-1n,sh=Array.from({length:B+1},(_,i)=>BigInt(i));
 function cover(a,b,c,d){
  let t=1n;const aa=sh[a],bb=sh[b],cc=sh[c],dd=sh[d];
  for(let k=0;k<6;k++)t=(t|(t<<aa)|(t<<bb)|(t<<cc)|(t<<dd))&bits;
  let r=t|(t>>M)|(t>>(2n*M))|(t>>(3n*M))|(t>>(4n*M))|(t>>(5n*M))|(t>>(6n*M))|(t>>(7n*M));return (r&full)===full?t:0n;
 }
 let sup=0,first=0,leaves=0,branch=0,under=0,bad=0,min=null,verified=0;
 const counts=[];
 for(let a=1;a<m;a++)for(let b=a+1;b<m;b++)for(let c=b+1;c<m;c++)for(let d=c+1;d<m;d++){
  sup++;const A=[m+a,m+b,m+c,m+d];if(!cover(...A))continue;first++;
  function visit(j,st){
   if(j===4){
    leaves++;
    // Bounded physical bitset gives the first legal integer in each residue; then replay actual sums.
    let seen=0n;const vv=Array(m).fill(-1);let H=0,g=0;
    for(let q=0;q<=7;q++){
     const part=((st>>BigInt(q*m))&full)&~seen;
     if(part)for(let r=0;r<m;r++)if(part&(1n<<BigInt(r))){vv[r]=q*m+r;H=Math.max(H,vv[r]);g+=q;}
     seen|=part;
    }
    ck(seen===full,"mask residue full");
    if(H<L)return;
    under++;
    const z=Array(m).fill(B+1);for(const [a,b,c,d] of ws){const v=a*A[0]+b*A[1]+c*A[2]+d*A[3];if(v<z[v%m])z[v%m]=v;}
    ck(z.every((x,j)=>x===vv[j]),"literal mass by all degree-six words");
    verified++;const W=4*(H-m+1)-5*g;
    if(!min||W<min.W)min={A:A.slice().sort((x,y)=>x-y),H,c:H-m+1,g,W};
    if(W<0)bad++;
    return;
   }
   const old=A[j];
   // Suffix heights stay at their first legal values; failure then prunes the whole upper suffix.
   for(let a=old;a<=B;a+=m){
    A[j]=a;branch++;
    const mask=cover(...A);if(!mask)break;
    visit(j+1,mask);
   }
   A[j]=old;
  }
  visit(0,0n);
 }
 ck(!bad,"negative found in low-H cap");
 const p={m,sup,first,leaves,branch,under,bad,min,verified};out.push(p);emit(p);
}
stash(out);

