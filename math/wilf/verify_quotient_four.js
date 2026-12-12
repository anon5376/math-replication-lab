// Exact integer checkers for the quotient-by-four theorem. Run with Node.
{
const out=[];
((console)=>{
function gcd(m,v){while(v){[m,v]=[v,m%v]}return m}
function check(M,v){const F=M*v-M-v,P=F+1,ps=[2,5,9],K=[3,6,10];
let costs=[];for(const p of ps){const A=new Int32Array(P+1);for(let t=1;t<=P;t++){const L=Math.ceil(t/v),D=Array(L+1).fill(1e9);D[0]=0;for(let e=0;e<Math.min(p,L);e++){const q=D.slice();for(let i=0;i<L;i++){const h=Math.ceil((t-i*v)/M);for(let j=i+1;j<=L;j++)q[j]=Math.min(q[j],D[i]+(j-i)*h);}for(let j=0;j<=L;j++)D[j]=q[j];}A[t]=D[L];}costs.push(A);}
const cap=K.map(k=>Math.min(P,(M-Math.ceil(M/k))*v));let n=0,bad=0,least=1e9,wit;
for(let a=Math.max(4*M+1,Math.floor((12*F+3)/15)+1);9*a<20*F+29;a++){if(!(a%2))continue;let yl=Math.max(0,a-4*cap[0],2*a-4*cap[1],3*a-4*cap[2]),yr=Math.floor((15*a-12*F-4)/8);
for(let y=yl;y<=yr;y++){const t1=Math.ceil(Math.max(0,a-y)/4),t2=Math.ceil(Math.max(0,2*a-y)/4),t3=Math.ceil(Math.max(0,3*a-y)/4);
const W2=12*F+3-15*a+8*y+10*(costs[0][t1]+costs[1][t2]+costs[2][t3]);n++;if(W2<least){least=W2;wit=[a,y,t1,t2,t3]};if(W2<0)bad++;}}
return {M,v,least,bad,n,wit};}
const cut=[213,119,87,20,19,19,19,18,18,17];
let pairs=0,n=0,bad=0,min=Infinity;
for(let M=8;M<=17;M++)for(let v=M+1;v<cut[M-8];v++)if(gcd(M,v)===1){
  let q=check(M,v); pairs++; n+=q.n; bad+=q.bad; min=Math.min(min,q.least);
}
console.log({pairs,n,bad,min});
})({log:(x)=>out.push(x)});
if (!(out.length===1 && out[0].pairs===225 && out[0].n===38078471 && out[0].bad===0 && out[0].min===20)) throw Error("four/equal verification failed");
console.log("four/equal", JSON.stringify(out));
}
{
const out=[];
((console)=>{
function laws(K,kind,cs,unit=1){
  const [A,B,C]=cs; let o=0;
  if(kind==="none")return Math.max(...A)+Math.max(...B)+Math.max(...C);
  if(kind==="double"){for(let j=0;j<B.length;j++){
    let i=Math.floor(j/2), left=0,right=0;for(let t=1;t<=Math.min(A.length-1,i);t++)left=Math.max(left,A[t]);for(let t=1;t<=Math.min(C.length-1,i);t++)right=Math.max(right,C[t]);
    o=Math.max(o,B[j]+Math.max(left+Math.max(...C),right+Math.max(...A)));}return o;}
  let CE=C.slice();for(let j=C.length-2;j>=0;j--)CE[j]=Math.max(CE[j],CE[j+1]);for(let i=0;i<A.length;i++)for(let j=0;j<B.length&&i+j<C.length;j++)o=Math.max(o,A[i]+B[j]+CE[i+j]);return o;}
function vac(M,K){let p=K-1,cap=M-Math.ceil(M/K),A=[];for(let x=0;x<=2*cap;x++){const z=x/2,n=Math.ceil(z),k=Math.min(n,p)||1,r=n%k,b=Math.floor(n/k),Q=r*(b+1)**2+(k-r)*b*b;A.push(2*M*z-(2*n*z-n*n+Q));}return A;}
const models=[[[2,4,6],"sum"],[[3,4,5],"double"],[[1,3,3],"none"],[[3,3,3],"none"]];
function full(M,v,K){const F=M*v-M-v,P=F+1,cap=Math.min(P,(M-Math.ceil(M/K))*v),p=K-1,ds=[0],A=[0];for(let t=1;t<=cap;t++){let n=Math.ceil(t/v),d=Array(n+1).fill(10**8);d[0]=0;for(let r=0;r<Math.min(p,n);r++){let e=d.slice();for(let i=0;i<n;i++)for(let j=i+1;j<=n;j++)e[j]=Math.min(e[j],d[i]+(j-i)*Math.ceil((t-i*v)/M));d=e;}ds.push(d[n]);}
for(let r=1;r<=4*cap;r++)A.push(r-4*ds[Math.ceil(r/4)]);return A;}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
let mins=[Infinity,Infinity,Infinity,Infinity],n=[0,0,0,0],bad=[];
for(let M=8;M<=26;M++)for(let k=0;k<4;k++){let [K,kind]=models[k], h=laws(K,kind,K.map(x=>vac(M,x))), den=12*M*(M-1)-5*h,lim=Math.ceil((12*M*M-3*M)/den);
 if (!(den>0)) throw Error('nonpositive scale');
 for(let v=M+1;v<lim;v++)if(gcd(M,v)===1){let H=laws(K,kind,K.map(x=>full(M,v,x)));let bound=24*(M*v-M-v)+6-5*H;n[k]++;mins[k]=Math.min(mins[k],bound);if(bound<0)bad.push([M,v,k,bound]);}}
console.log({mins,n,bad});
function residual(M,v,kind,K,ys){const F=M*v-M-v,C=24*F+6,As=K.map(x=>full(M,v,x)),T=Array(10200).fill(false);T[0]=true;for(let n=0;n<T.length;n++)T[n]||=(n>=M&&T[n-M])||(n>=v&&T[n-v]);
 let best=Infinity,n=0,raw=0,crit=[],bests=[Infinity,Infinity,Infinity];for(let y=0;y<=ys;y++){const opts=As.map((A,i)=>{let os=[];for(let a=4*M+1;a<=y+A.length-1;a++)if(a%4===i+1){let r=a-y,b=r<0?r:A[r];if(b!==undefined)os.push({a,b});}return os.sort((a,b)=>b.b-a.b);});
 for(let aa of opts[0]){if(C+y-5*(aa.b+opts[1][0].b+opts[2][0].b)>=0)break;for(let bb of opts[1]){if(C+y-5*(aa.b+bb.b+opts[2][0].b)>=0)break;for(let cc of opts[2]){let bound=C+y-5*(aa.b+bb.b+cc.b);if(bound>=0)break;let [a,b,c]=[aa.a,bb.a,cc.a];if(kind==="double"&&b!==2*Math.min(a,c))continue;if(a>b+c||c>a+b||b>2*a||b>2*c)continue;raw++;if(kind==="double"&&a<3*c&&c<3*a&&T[(3*c-a)/4]){let V=full(M,v,2),r=a-y;if(r>=V.length||C+y-5*((r<0?r:V[r])+bb.b+cc.b)>=0)continue;}n++;if(bound<best){best=bound;crit=[a,b,c,y];}}}}}return {M,v,kind,n,best,crit,raw};}
for(let [v,k,ys] of [[11,1,17],[13,1,41],[15,1,5],[21,1,17],[11,3,17]]){let [K,r]=models[k];console.log(residual(8,v,r,K,ys));}
})({log:(x)=>out.push(x)});
if (!(out.length===6 && String(out[0].n)==='1,50,0,12' && out[0].bad.length===5 && out.slice(1).every(x=>x.n===0) && out[2].raw===22)) throw Error("four/mixed/canonical verification failed");
console.log("four/mixed/canonical", JSON.stringify(out));
}
{
const out=[];
((console)=>{
function laws(K,kind,cs,unit=1){
  const [A,B,C]=cs; let o=0;
  if(kind==="none")return Math.max(...A)+Math.max(...B)+Math.max(...C);
  if(kind==="double"){for(let j=0;j<B.length;j++){
    let i=Math.floor(j/2), left=0,right=0;for(let t=1;t<=Math.min(A.length-1,i);t++)left=Math.max(left,A[t]);for(let t=1;t<=Math.min(C.length-1,i);t++)right=Math.max(right,C[t]);
    o=Math.max(o,B[j]+Math.max(left+Math.max(...C),right+Math.max(...A)));}return o;}
  let CE=C.slice();for(let j=C.length-2;j>=0;j--)CE[j]=Math.max(CE[j],CE[j+1]);for(let i=0;i<A.length;i++)for(let j=0;j<B.length&&i+j<C.length;j++)o=Math.max(o,A[i]+B[j]+CE[i+j]);return o;}
function vac(M,K){let p=K-1,cap=M-Math.ceil(M/K),A=[];for(let x=0;x<=2*cap;x++){const z=x/2,n=Math.ceil(z),k=Math.min(n,p)||1,r=n%k,b=Math.floor(n/k),Q=r*(b+1)**2+(k-r)*b*b;A.push(2*M*z-(2*n*z-n*n+Q));}return A;}
const models=[[[2,4,6],"sum"],[[3,4,5],"double"],[[1,3,3],"none"],[[3,3,3],"none"]];
function full(M,v,K){const F=M*v-M-v,P=F+1,cap=Math.min(P,(M-Math.ceil(M/K))*v),p=K-1,ds=[0],A=[0];for(let t=1;t<=cap;t++){let n=Math.ceil(t/v),d=Array(n+1).fill(10**8);d[0]=0;for(let r=0;r<Math.min(p,n);r++){let e=d.slice();for(let i=0;i<n;i++)for(let j=i+1;j<=n;j++)e[j]=Math.min(e[j],d[i]+(j-i)*Math.ceil((t-i*v)/M));d=e;}ds.push(d[n]);}
for(let r=1;r<=4*cap;r++)A.push(r-4*ds[Math.ceil(r/4)]);return A;}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
let mins=[Infinity,Infinity,Infinity,Infinity],n=[0,0,0,0],bad=[];
for(let M=8;M<=26;M++)for(let k=0;k<4;k++){let [K,kind]=models[k], h=laws(K,kind,K.map(x=>vac(M,x))), den=12*M*(M-1)-5*h,lim=Math.ceil((12*M*M-3*M)/den);
 if (!(den>0)) throw Error('nonpositive scale');
 for(let v=M+1;v<lim;v++)if(gcd(M,v)===1){let H=laws(K,kind,K.map(x=>full(M,v,x)));let bound=24*(M*v-M-v)+6-5*H;n[k]++;mins[k]=Math.min(mins[k],bound);if(bound<0)bad.push([M,v,k,bound]);}}
console.log({mins,n,bad});
function residual(M,v,kind,K,ys){const F=M*v-M-v,C=24*F+6,As=K.map(x=>full(M,v,x)),T=Array(10200).fill(false);T[0]=true;for(let n=0;n<T.length;n++)T[n]||=(n>=M&&T[n-M])||(n>=v&&T[n-v]);
 let best=Infinity,n=0,raw=0,crit=[],bests=[Infinity,Infinity,Infinity];for(let y=0;y<=ys;y++){const opts=As.map((A,i)=>{let os=[];for(let a=4*M+1;a<=y+A.length-1;a++)if(a%4===3-i){let r=a-y,b=r<0?r:A[r];if(b!==undefined)os.push({a,b});}return os.sort((a,b)=>b.b-a.b);});
 for(let aa of opts[0]){if(C+y-5*(aa.b+opts[1][0].b+opts[2][0].b)>=0)break;for(let bb of opts[1]){if(C+y-5*(aa.b+bb.b+opts[2][0].b)>=0)break;for(let cc of opts[2]){let bound=C+y-5*(aa.b+bb.b+cc.b);if(bound>=0)break;let [a,b,c]=[aa.a,bb.a,cc.a];if(kind==="double"&&b!==2*Math.min(a,c))continue;if(a>b+c||c>a+b||b>2*a||b>2*c)continue;raw++;if(kind==="double"&&a<3*c&&c<3*a&&T[(3*c-a)/4]){let V=full(M,v,2),r=a-y;if(r>=V.length||C+y-5*((r<0?r:V[r])+bb.b+cc.b)>=0)continue;}n++;if(bound<best){best=bound;crit=[a,b,c,y];}}}}}return {M,v,kind,n,best,crit,raw};}
for(let [v,k,ys] of [[11,1,17],[13,1,41],[15,1,5],[21,1,17],[11,3,17]]){let [K,r]=models[k];console.log(residual(8,v,r,K,ys));}
})({log:(x)=>out.push(x)});
if (!(out.length===6 && String(out[0].n)==='1,50,0,12' && out[0].bad.length===5 && out.slice(1).every(x=>x.n===0) && out[2].raw===15)) throw Error("four/mixed/reflected verification failed");
console.log("four/mixed/reflected", JSON.stringify(out));
}
