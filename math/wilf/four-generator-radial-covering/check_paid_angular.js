"use strict";
const ck=(ok,s)=>{if(!ok)throw Error(s);};
function gcd(a,b){if(a<0n)a=-a;while(b){const t=a%b;a=b;b=t;}return a;}
function Q(a,b=1n){if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return [a/g,b/g];}
const add=(a,b)=>Q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);
const neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
const pow=(a,k)=>Q(a[0]**BigInt(k),a[1]**BigInt(k));
const gt=(a,b)=>a[0]*b[1]>a[1]*b[0],P=(a,b)=>gt(a,b)?a:b;
const one=Q(1n),two=Q(2n),three=Q(3n),zero=Q(0n);
const A=Q(1293n,1707n),K=Q(4702n,1000n),th=Q(25n,18n),t0=Q(698074n,10000000n),t1=Q(7427n,100000n);
ck(250000n*207n**2n>18n**3n*1293n**2n,"H/a_max > 15 for m >= 30000");
const alpha=Q(59n,120n),M=div(Q(5n,2n),alpha),M2=div(three,alpha),K3=pow(K,3);
for(const r of [one,two])for(const s of [one,two,M]){
 ck(gt(K3,div(pow(add(two,add(r,s)),3),mul(r,s))),"aspect bound at literal corner");
}
ck(gt(K3,div(pow(add(two,M2),3),mul(two,sub(M2,two)))),"two large axes");
const u=div(sub(one,t1),two),u2=pow(u,2),u3=pow(u,3),du=add(one,add(u,u2));
const c=div(u3,du),cp=sub(one,div(add(one,mul(two,u)),pow(du,2)));
const base=mul(sub(th,one),c),coef=div(mul(A,K3),mul(Q(24n),t0));
let total=zero,positive=0;
for(let j=1n;j<=80n;j++){
 const eta=Q(j,4000n),v=add(u,eta);
 const B=div(mul(coef,pow(eta,2)),mul(mul(u,add(sub(u,eta),mul(A,t0))),pow(v,2)));
 const mass=P(zero,sub(sub(th,one),mul(B,sub(one,u3))));
 if(mass[0]>0n)positive++;
 total=add(total,mul(Q(1n,4000n),mass));
}
const lower=mul(three,add(base,mul(cp,total)));
ck(gt(lower,t1),"paid angular strata contradict t <= .07427");
const bound=div(K3,mul(mul(Q(6n),th),pow(t1,3))),floor=bound[0]/bound[1];
ck(floor===30450n&&floor>=30000n,"exact final multiplicity bound");
console.log("Paid radial lower bound "+(lower[0]*1000000n/lower[1])+"/1e6; positive strata "+positive+"; multiplicity <= "+floor+".");
