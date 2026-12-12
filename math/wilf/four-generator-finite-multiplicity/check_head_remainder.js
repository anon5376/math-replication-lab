"use strict";
function ck(t,s){if(!t)throw Error(s);}
const mod=(n,d)=>(n%d+d)%d;
// Twice the exact integral of the ramp over [u,u+h] with integral endpoints.
function twiceRamp(usize,h,G){
 const q=Math.floor(usize/G),r=mod(usize,G), z=usize+h,
       s=Math.floor(z/G),t=mod(z,G);
 return (s-q)*G*G+t*t-r*r;
}
let tests=0;
for(const G of [35,64,113,191]) for(const eta of [1,2,5,7,20]){
 if(eta>=G)continue;
 for(const b of [0,1,2,15,31,67])for(let u=-G;u<2*G;u++){
  const ell=(b+1)*eta;let v=0;
  for(let k=0;k<=b;k++)v+=mod(u-k*eta,G);
  const ir=twiceRamp(u-b*eta,ell,G);
  ck(2*v*eta+(b+1)*eta*eta>=ir,"one-sided stepped remainder coupling");
  if(ell<=G)ck(ir>=ell*ell,"short interval optimal remainder integral");
  else ck(2*ir>=ell*G,"long interval mean remainder lower");
  tests++;
 }
}
ck(397n*531n>1645n*128n,"strict four-generator ratio margin");
const K=3500000002n;
ck(K*(K-1n)*(K-2n)/6n===7145833339458333334500000000n,"explicit count");
console.log("Exact remainder comparisons checked: "+tests+".");
