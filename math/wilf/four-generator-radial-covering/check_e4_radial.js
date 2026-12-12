"use strict";
const ck=(ok,s)=>{if(!ok)throw Error(s);};
const K=502068n,Kd=100000n,U=1707n,Ud=207n;
ck(K>4n*Kd&&K**3n*(U-2n*Ud)*Ud**2n>Kd**3n*(U+Ud)**3n,"exact aspect-and-head ratio");
function threshold(A,B,p,q){
 const x=q-p,y=2n*q;
 ck(0n<p&&p<q,"positive angular endpoint");
 ck(p*B*y*(y*y+y*x+x*x)<3n*(A-B)*x**3n*q,"radial chord at rational test value");
 return K**3n*B*q**3n/(6n*A*Kd**3n*p**3n);
}
const published=threshold(25n,18n,698074n,10000000n);
ck(published===44644n,"unexpected exact multiplicity cutoff");
console.log("Published covering bound: m <= "+published+".");
