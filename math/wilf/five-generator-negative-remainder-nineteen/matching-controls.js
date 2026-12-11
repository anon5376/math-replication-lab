
const C=[[0,2,4],[0,2,1],[0,-1,1]],mod=(x,m)=>(x%m+m)%m;
let checks=0;
for(let R=4;R<=12346;R+=6)for(const F of C)for(let t=0;t<4;t++){
 const nu=(R-1)/3;const X=[...new Set(F.flatMap(f=>[0,1,2,3].flatMap(k=>[0,1].map(i=>mod(nu*(3*k+6*i+f)+2*i,4*R)).filter(u=>u%4===t).map(u=>(u-t)/4))))].sort((a,b)=>a-b);
 const d=Math.max(...X.map((z,j)=>(X[j+1]??X[0]+R)-z));
 if(d!==(R+2)/6)throw [R,F,t,X,d];checks++;
}
if( (160n-38n)*340n<=41392n )throw Error("exact refined rational seventeen/nineteen guard arithmetic");
console.log(JSON.stringify({matchingFineGapChecks:checks,firstR:4,lastR:12346}));
