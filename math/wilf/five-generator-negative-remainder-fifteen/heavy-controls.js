
const F=require('./physical-core.js'),D=require('./frontier-lib.js');
const mod=(x,m)=>(x%m+m)%m,fl=(x,m)=>x>=0n?x/m:(x-m+1n)/m,ce=(x,m)=>-fl(-x,m);
function one(R,s,T){
 const S=F.ascii(R,s,15,T,-1),{A,a,B,w,m,x,u}=S,AB=A*B,q0=S.s;
 const Q=AB+6n*w<2n*AB+3n*w?AB+6n*w:2n*AB+3n*w;
 const I=D.actualHeavy(R,s,Number(4n*x)),installed=I.some(([l,h])=>l<=T/2&&T/2<h);
 const score=(64n*Q-40n*AB-207n*w-24n*(84n*q0+332n)*B)*w-64n*Q*q0*B;
 F.ok(installed===(A>=37n&&q0*Q+(14n*q0+54n)*w<A*w&&score>0n),"arithmetic disjoint exact heavy cuts",R,s,T,I,score);
 const G=F.graph(F.toN(S)),W=F.actualW(F.toN(S),G);
 if(!installed)return {R,s,T,installed,score,W:W.W};
 const g=ce(q0*Q,12n*w),r=fl(5n*A-13n*q0,12n)-g;
 const j=Number(mod(7n*a+8n*r*B,m)),Y=BigInt(G[j]),v=(Y-7n*a)/8n;
 F.ok(F.direct(F.toN(S),Number(Y))&&!F.direct(F.toN(S),Number(Y-m)),"literal heavy phase head and predecessor gap",R,s,T,r,Y);
 F.ok(12n*(v+2n*x+(g+1n)*B)+(14n*q0+30n)*B>=Q,"physical head above charged true gap",R,s,T,r,Y,v,Q);
 const twiceIdeal=4n*AB+150n*a; // six times twice(4 AB/12+12.5a)
 const twiceActual=2n*BigInt(W.g)+m-1n;
 F.ok(6n*twiceActual<=twiceIdeal+8n*((14n*q0+42n)*B+12n*u),"actual mean including forward shift",R,s,T,r,W,twiceIdeal,twiceActual);
 F.ok(24n*w*BigInt(W.W)>score,"true original W exceeds exact-priced test",R,s,T,r,W,score);
 return {R,s,T,installed,score,r,Y,W:W.W,branch:3n*w<=AB?1:2};
}
const rows=[[40,13,308],[40,13,310],[40,13,312],[40,13,314],[40,13,318],[46,15,332],[46,15,426],[76,9,422],[106,3,78],[112,5,340],[478,191,0],[478,191,1194]].map(a=>one(...a));
F.ok(rows.filter(x=>x.installed).length===10,"strict adverse controls on both branches",rows);
console.log(F.how(rows));
