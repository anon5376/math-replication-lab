"use strict";
function ck(q,s){if(!q)throw Error(s);}
const n=x=>{const[a,b=""]=String(x).split(".");return[BigInt(a+b),10n**BigInt(b.length)];};
const S=(x,y)=>[x[0]*y[1]-x[1]*y[0],x[1]*y[1]], D=(x,y)=>[x[0]*y[1],x[1]*y[0]],
 M=(x,y)=>[x[0]*y[0],x[1]*y[1]],A=(x,y)=>[x[0]*y[1]+x[1]*y[0],x[1]*y[1]];
const lt=(x,y)=>x[0]*y[1]<y[0]*x[1],pow=(x,k)=>[x[0]**BigInt(k),x[1]**BigInt(k)];
function expInterval(a,b){
 a=BigInt(a);b=BigInt(b);const T=10n**18n,N=40n,ce=(u,v)=>(u+v-1n)/v;
 let l=T,h=T,sl=T,sh=T;
 for(let j=1n;j<=N;j++){l=l*a/(b*j);h=ce(h*a,b*j);sl+=l;sh+=h;}
 sh+=ce(ce(h*a,b*(N+1n))*b*(N+2n),b*(N+2n)-a);
 return{sl,sh,T};
}
for(const d of [4,5]){
 const p=S(pow(S(n(1),D(n(".687"),n(d))),d),pow(S(n(1),D(n("1.35"),n(d))),d));
 ck(lt(n(".27"),p),"small exact cap feature probability");
}
const u=n(".687"),expo=A(u,D(M(u,u),M(n(2),S(n(6),u))));
ck(lt(expo,n(".732")),"uniform lower logarithm exponent");
const lo=expInterval(732,1000),hi=expInterval(135,100);
ck(lt(n(".48"),[lo.T,lo.sh])&&lt([hi.T,hi.sl],n(".26")),"uniform exponential caps");
ck(lt(M(M(M(n(6),n("1.415")),n(1100)),n("1.5")),n(14010)),"physical Gibbs error constant");
ck(lt(A(n(".002"),D(n(14010),n(10000000))),n(".004")),"total deep feature loss");
ck(lt(D(n(".5"),n(39999)),D(M(n(".26"),n(".01")),n(2))),"d=4 collision");
ck(lt(D(n(".5"),n(49999)),D(M(n(".216"),n(".016")),n(2))),"d>=5 collision");
let cnt=0;
for(let e=4n;e<=200n;e++){
 const C=4n*e*(e-1n)*(e-2n),H=C, d=e-1n;
 // true positive mass in long fibres and modular lower mean at the worst threshold:
 const p=[H-e*(e-2n),d*H],rem=[C,4n*e];
 ck(!lt(M(p,rem),[e-2n,2n]),"general head-remainder comparison");
 ck(C>=2n*e,"general max split");
 cnt++;
}
console.log("Exact feature, error, and paid algebra passed; "+cnt+" embedding remainder thresholds checked.");

