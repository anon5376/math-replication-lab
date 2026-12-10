// Exact integer checkers for the quotient-by-five theorem. Run with Node.
{
const out=[];
((console)=>{
function prepare(M,d,e){let P=[];for(let k=1;k<=4;k++){let b=[];for(let i=0;i<=k;i++)for(let j=0;i+j<=k;j++)b.push([i,j,(i*d+j*e)%M]);P.push(b);}return P}
function cert(M,hiM,d,e,Q){const g=prepare(M,d,e);let nodes=0,depth=0,fail=null;const cache=new Map();function scores(z,w){let key=z*(e*Q+1)+w,s=cache.get(key);if(s)return s;
let T=[0],D=0;for(let list of g){let h=Array(M).fill(0);for(let [i,j,r] of list){if(r>0)h[M-r-1]=Math.max(h[M-r-1],r*Q-i*z-j*w);}for(let j=M-2;j>=0;j--)h[j]=Math.max(h[j],h[j+1]);let t=M*Q;for(let j=0;j<M;j++){D+=h[j];t=Math.min(t,j*Q+h[j]);}T.push(t);}s={T,D};cache.set(key,s);return s;}
function go(z0,z1,w0,w1,dep){nodes++;depth=Math.max(dep,depth);let {T}=scores(z0,w0),{D}=scores(z1,w1);
for(let i=0;i<=2;i++)for(let j=3;j<=4;j++){let E=((15*(M-1)*(M+1)-15*M+3)*M*Q+10*(M+1)*D)*(j-i)-20*M*(M+1)*((2*j-5)*T[i]+(5-2*i)*T[j]);if(E>=0)return true;}
if(z1-z0<=1&&w1-w0<=1){fail=[z0,z1,w0,w1];return false;}
if(z1-z0>=w1-w0){let b=Math.floor((z0+z1)/2);return go(z0,b,w0,w1,dep+1)&&go(b,z1,w0,w1,dep+1);}else{let b=Math.floor((w0+w1)/2);return go(z0,z1,w0,b,dep+1)&&go(z0,z1,b,w1,dep+1);}}
let ok=go(0,d*Q,0,e*Q,0);return {ok,nodes,depth,fail};}let Q=64,pairs=0,nodes=0,depth=0;for(let M=7;M<=38;M++)for(let d=1;d<M;d++)for(let e=d+1;e<M;e++){let r=cert(M,M,d,e,Q);if(!r.ok)throw Error([M,d,e,JSON.stringify(r.fail)]);pairs++;nodes+=r.nodes;depth=Math.max(depth,r.depth);}console.log({pairs,nodes,depth});
})({log:(x)=>out.push(x)});
if (!(out.length===1 && out[0].pairs===8416 && out[0].nodes===92788 && out[0].depth===8)) throw Error("five/equal verification failed");
console.log("five/equal", JSON.stringify(out));
}
{
const out=[];
((console)=>{
function words(A){let out=Array.from({length:5},()=>[]);for(let a=0;a<=4;a++)for(let b=0;b<=4-a;b++)for(let c=0;c<=4-a-b;c++){let r=(A[0]*a+A[1]*b+A[2]*c)%5;if(!r)continue;let ok=true;for(let i=0;i<=a;i++)for(let j=0;j<=b;j++)for(let k=0;k<=c;k++)if(i+j+k>0&&(i*A[0]+j*A[1]+k*A[2])%5===0)ok=false;if(ok)out[r].push([a,b,c]);}return out;}
function g(M,R,Q=32,maxnodes=2e6){
let arr=words(R).slice(1), S=M-1, req0=5*M*(M+1)*Q*S+3*M*Q*(5*M-1), scale=10*(M+1), nn=0, passed=0, survivors=[],de=0, minalpha=0;
function check(L,U){
 let h0=L[0],h1=U[0];if(h1<2*Math.min(...L.slice(1)))return 1;
 if(R[0]===R[1]&&L[1]>U[2])return 1;
 if(Math.max(...L.slice(1))>h1)return 1;
 let need=req0, sum0=0, bounds=[],maxMin=0;
 for(let B of arr){let caps=[],minhi=1e10,lo=[],top=0;for(let [i,j,k] of B){let A=i*L[1]+j*L[2]+k*L[3],B=i*U[1]+j*U[2]+k*U[3];minhi=Math.min(minhi,B);let C=Math.min(M,Math.floor((h1-A)/Q)+1);if(C>0){top=Math.max(top,(h1-h0)+(B-A));caps.push(C);lo.push([C,h0-B]);}}
 maxMin=Math.max(maxMin,minhi);
 let n=M,cost=0;for(let c of caps.sort((a,b)=>a-b)){let d=Math.min(c,n);cost+=d*(2*c-d-1)*Q/2;n-=d;if(n===0)break;}
 if(n>0)return 1;
 // Cost from a single translated run, or greedy upper-slack residual bound.
 let c0=Math.max(0,(h0-minhi)*M-M*S*Q/2,cost-top*M);bounds.push({c0,lo});sum0+=c0;
 }
 if(h0>maxMin+S*Q||scale*sum0>=need)return 1;
 if(Math.max(...U.map((u,i)=>u-L[i]))>2*Q)return 0;
 let sum=0;for(let {c0,lo} of bounds){
 let dp=Array(M+1).fill(1e15);dp[0]=0;
 for(let [C,a] of lo){for(let n=M;n>=1;n--){let v=dp[n];for(let d=1;d<=Math.min(n,C);d++)v=Math.min(v,dp[n-d]+d*Math.max((d-1)*Q,a)-d*(d-1)*Q/2);dp[n]=v;}}
 sum+=Math.max(c0,dp[M]);}return scale*sum>=need;
}
function rec(L,U,d){nn++;de=Math.max(de,d);if(nn>maxnodes)return false;if(check(L,U)){passed++;return true;}
 let j=0;for(let i=1;i<4;i++)if(U[i]-L[i]>U[j]-L[j])j=i;
 if(U[j]-L[j]<=1){survivors.push([L,U]);return true;}
 let a=L.slice(),b=U.slice();a[j]=b[j]=Math.floor((L[j]+U[j])/2);
 return rec(L,b,d+1)&&rec(a,U,d+1);}
let hi=((2*M+1)*Q), ok=rec([S*Q,0,0,0],[hi,hi,hi,hi],0);return {M,R,Q,ok,nn,passed,de,survivors};}
function build(M,R,s,t,u){let p5=words(R),gs=[];for(let r=1;r<=4;r++){let b=[];for(let p of p5[r]){let k=(p[0]*R[0]+p[1]*R[1]+p[2]*R[2]-r)/5,phase=(s*p[1]+t*p[2]+u*k)%M;b.push([...p,phase]);}gs.push(b);}return gs;}

function phaseCover(M,R,Q0,cells,Q=64){
 let counts=0,maxDepth=0,bad=[],lower=Infinity, qratio=Q/Q0;
 const mult=10*(M+1), target=5*M*(M+1)*Q*(M-1)+3*M*(5*M-1)*Q, base=(M-1)*Q;
 for(let s=0;s<M;s++)for(let t=0;t<M;t++)for(let u=0;u<M;u++){
 let G=build(M,R,s,t,u),cache=new Map();
 function rows(A){let key=A.join(","),o=cache.get(key);if(o)return o;
 let H=base,W=[];for(let aw of G){let D=Array(M).fill(1e12);for(let [i,j,k,r] of aw)D[r]=Math.min(D[r],i*A[0]+j*A[1]+k*A[2]);for(let z=0;z<2*M;z++){let j=(z+1)%M;D[j]=Math.min(D[j],D[z%M]+Q);}for(let w of D){H=Math.max(H,w);W.push(w);}}
 o=[H,W];cache.set(key,o);return o;}
 function go(L,U,d){counts++;maxDepth=Math.max(maxDepth,d);
 let [HL]=rows(L.slice(1)),[HU,W]=rows(U.slice(1));if(HL>U[0]||HU<L[0])return;let H=Math.max(HL,L[0]),D=0;for(let w of W)D+=Math.max(0,H-w);if(mult*D>=target)return;
 let k=0;for(let i=1;i<4;i++)if(U[i]-L[i]>U[k]-L[k])k=i;if(U[k]-L[k]<=1){bad.push({s,t,u,L,U,HL,HU,D});return;}
 let L1=L.slice(),U1=U.slice();L1[k]=U1[k]=Math.floor((L[k]+U[k])/2);go(L,U1,d+1);go(L1,U,d+1);}
 for(let [L,U] of cells)go(L.map(x=>x*qratio),U.map(x=>x*qratio),0);}
 return {M,R,Q0,Q,counts,maxDepth,bad};
}
const patterns=[[1,1,2],[1,1,3],[1,1,4],[1,2,3]];let nstage1=0,nstage2=0,maxDepth=0,stages=[];
for(let M=7;M<=102;M++)for(let R of patterns){
 let box=g(M,R,8,1000000);if(!box.ok)throw Error("uncertified branch "+[M,R]);nstage1+=box.nn;maxDepth=Math.max(maxDepth,box.de);
 if(box.survivors.length){let ex=phaseCover(M,R,8,box.survivors,64);if(ex.bad.length)throw Error(JSON.stringify(ex.bad[0]));nstage2+=ex.counts;stages.push([M,R.join(""),box.survivors.length,ex.counts,ex.maxDepth]);}
}console.log({nstage1,maxDepth,nstage2,stages});
})({log:(x)=>out.push(x)});
if (!(out.length===1 && out[0].nstage1===1945646 && out[0].nstage2===33256 && out[0].maxDepth===29 && out[0].stages.reduce((s,x)=>s+x[2],0)===94)) throw Error("five/mixed verification failed");
console.log("five/mixed", JSON.stringify(out));
}
