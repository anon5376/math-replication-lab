"use strict";
// Offline certificate for Wilf on the positive remainder-three construction.
// Run: node remainder-three-master.js [--full | --ideal | --finite | --controls | --quick]
function checkIdeal(quick){

const ok=(v,...z)=>{if(!v)throw z},mod=(x,m)=>(x%m+m)%m;
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
function frac(a,b){if(b<0){a=-a;b=-b;}const d=gcd(a,b);return [a/d,b/d];}
const cmp=(a,b)=>a[0]*b[1]-b[0]*a[1],key=a=>a.join("/"),ZERO=[0,1];
const menu=[[[0,0],[2,1],[4,2]],[[0,0],[2,1],[1,1]],[[0,0],[-1,0],[1,1]]];
const count=[2,3,3],phase=[1,4,7];
function starts(R,i){
 const nu=(R+1)/3;
 return menu[i].flatMap(([f,l])=>[0,1].flatMap(u=>[0,1,2,3].map(k=>[mod(nu*(3*k+6*u+f)-2*u,4*R),l+k])));
}
function lowerHull(lines){
 lines.sort((x,y)=>y[0]-x[0]||x[1]-y[1]); const h=[];
 for(let j=0;j<lines.length;j++){
  const [a,b]=lines[j];if(j&&a===lines[j-1][0])continue;
  let t=null;
  while(h.length){
   const q=h.at(-1);t=frac(b-q.b,q.a-a);if(q.t===null||cmp(t,q.t)>0)break;h.pop();
  }
  h.push({a,b,t:h.length?t:null});
 }
 return h;
}
const median=(a,b)=>[a[0]+b[0],a[1]+b[1]];
const sum=(l,r)=>(l+r)*(r-l+1)/2;

function compile(R,pure){
 const L=pure?[1,1]:ZERO,top=pure?[(R+1)/3+1,1]:[1,1],strips=[],ev=new Map([[key(top),{t:top,u:[]}]]);
 function flag(t,id,v){
  const K=key(t);if(!ev.has(K))ev.set(K,{t,u:[]});ev.get(K).u.push([id,v]);
 }
 let activePieces=0;
 for(let i=0;i<3;i++)for(let t=0;t<4;t++){
  const base=starts(R,i).map(([o,g])=>{const c=(o-o%4)/4+Number(t<o%4);return [mod(c,R),mod(t-o,4),g];});
  const cut=[...new Set([0,R,...base.map(x=>x[0])])].sort((a,b)=>a-b);
  for(let z=0;z+1<cut.length;z++){
   const a=cut[z],b=cut[z+1]-1,id=strips.length,nn=b-a+1,sm=sum(a,b);strips.push({i,t});
   const list=base.map(([o,k,g])=>{const c=mod(a-o,R)-a;return pure?[g,k+4*c]:[g+4*c,k];});
   const h=lowerHull(list);let j=0;
   while(j+1<h.length&&cmp(h[j+1].t,L)<=0)j++;
   for(let j0=j;j0<h.length;j0++){
    const z=j0===j?L:h[j0].t;if(cmp(z,top)>=0)break;
    const {a:pa,b:pb}=h[j0],SA=nn*pa+(pure?0:4*sm),SB=nn*pb+(pure?4*sm:0);
    flag(z,id,{SA:count[i]*SA,SB:count[i]*SB,h:[pa+(pure?0:4*b),pb+(pure?4*b:0),4*b+t]});activePieces++;
   }
  }
 }
 return {events:[...ev.values()].sort((a,b)=>cmp(a.t,b.t)),strips,activePieces};
}
function certificate(R,pure,audit=false){
 const {events,strips,activePieces}=compile(R,pure),kap=4,den=16*kap*R,target=2*den,extra=R===2?0:R*den/4,act=[];
 let SA=0,SB=0,last=-1,checks=0;
 for(let j=0;j+1<events.length;j++){
  const L=events[j].t,H=events[j+1].t;
  for(const [i,n] of events[j].u){if(act[i]){SA-=act[i].SA;SB-=act[i].SB;}SA+=n.SA;SB+=n.SB;act[i]=n;}
  const scale=128*(kap*R-1),ca=-70*kap*R-5*kap*SA-(pure?0:extra),cb=-80*kap*R-5*kap*SB-target-(pure?extra:0);
  function good(i){const h=act[i].h,a=ca+phase[strips[i].i]*den+scale*h[0],b=cb+scale*(h[1]+1);
   return nonneg(a,b,L)&&nonneg(a,b,H);}
  if(last<0||!good(last)){last=act.findIndex((_,i)=>good(i));}
  ok(last>=0,"positive exact interval unresolved",R,pure,L,H,SA,SB);
  if(audit){
   const [n,d]=median(L,H);let ag=0,hj=Infinity;
   for(let i=0;i<3;i++){
    const O=starts(R,i);
    for(let j=0;j<4*R;j++){
     let v=Infinity;for(const [u,g] of O){const x=mod(j-u,4*R),t=x%4,p=(x-t)/4;v=Math.min(v,(g+(pure?0:4*p))*n+(t+(pure?4*p:0))*d);}
     ag+=count[i]*v;if(i===strips[last].i&&j===act[last].h[2])hj=v;
    }
   }
   ok(ag===SA*n+SB*d&&hj===act[last].h[0]*n+act[last].h[1]*d,"positive literal all-start audit",R,pure,L,H,ag);checks++;
  }
 }
 return {R,pure,events:events.length-1,activePieces,strips:strips.length,checks};
}
function nonneg(a,b,z){
 const x=a*z[0],y=b*z[1];
 return Math.abs(x)+Math.abs(y)<=Number.MAX_SAFE_INTEGER?x+y>=0:BigInt(a)*BigInt(z[0])+BigInt(b)*BigInt(z[1])>=0n;
}

const r2=[certificate(2,false,true),certificate(2,true,true)];
const list=quick?[8,512,1634,2204]:Array.from({length:367},(_,i)=>8+6*i);
let events=r2.reduce((a,x)=>a+x.events,0),pieces=r2.reduce((a,x)=>a+x.activePieces,0),audits=3;const checked=[];
for(const R of list)for(const pure of [false,true]){
 const z=certificate(R,pure,[8,512,1634,2204].includes(R));events+=z.events;pieces+=z.activePieces;audits+=z.checks;if(z.checks)checked.push(z);
}
ok(events===3+6*list.length&&audits===27&&(quick||pieces===224102),"ideal coverage",events,pieces,audits);
return {aspects:list.length+1,events,pieces,audits,r2,checked};
}
function checkFinite(quick){

const md=(x,m)=>(x%m+m)%m,ok=(b,...x)=>{if(!b)throw x};
function src(R,s,T){
 const A=R*s+3,J=(A+s)/4,x=(J-3)/3,B=8*A+1,u=(17*A+1)/2,Z=3*B+T*A,p=Z+x,h=Z+2*x,a=Z+3*x,b=5*a-8*x,w=4*a,m=8*A;
 ok(R%6===2&&(R+1)*s%8===1&&Number.isInteger(x)&&x>=1&&Number.isSafeInteger(w)&&T>=0&&T%2===0&&T<8*x&&a%2===1&&J<u%A&&B<u&&u<p&&p<(3+x)*B&&h<(3+2*x)*B&&a<J*B&&a>8*A&&b>8*u&&2*u===B+9*A,"source",R,s,T);
 return {R,s,T,A,J,x,B,u,Z,p,h,a,b,w,m};
}
const FS=(S,i)=>[[0,S.h,2*S.h],[0,S.h,S.p],[0,-S.x,S.p]][i];
function menu(S,i){const {u,a,A}=S;return FS(S,i).flatMap(f=>[0,1].flatMap(j=>[0,1,2,3].map(k=>{let C=f+j*u+k*a;return {C,r0:md(C,A)};})));}

function opt(S,r,i){
 const {A,s,R,B,w}=S;let y=Infinity;
 for(const {C,r0} of menu(S,i)){
  const v=md(r-r0,A),p=Math.floor(v/s),t=v%s;
  y=Math.min(y,C+(w>=s*B?v*B:Math.min(p*w+t*B,(p+R*Math.ceil((s-t)/3)+1)*w+(t+3*Math.ceil((s-t)/3)-s)*B)));
 }return y;
}
const alphabet=[[[0,0],[1,1],[2,2]],[[0,0],[1,1],[1,2]],[[0,0],[0,1],[1,2]]];
function cellsFor(S,i){
 const {A,R,s,B,u,a,x}=S,C=[];
 const obs=alphabet[i].flatMap(([L,X])=>[0,1].flatMap(j=>[0,1,2,3].map(k=>{const g=L+k,b=j*u-X*x;return {g,b,r0:md(g*a+b,A)};})));
 function prune(a){a.sort((x,y)=>x[0]-y[0]||x[1]-y[1]);const p=[];let e=Infinity;
  for(const [k,b] of a)if(b<e){e=b;p.push(k,b);}
  return p;
 }
 for(let t=0;t<s;t++){
  const n=Math.floor((A-1-t)/s)+1,cuts=[...new Set([0,n,...obs.map(o=>Math.min(n,Math.max(0,Math.ceil((o.r0-t)/s))))])].sort((x,y)=>x-y);
  for(let z=0;z<cuts.length-1;z++){
   const l=cuts[z],r=cuts[z+1]-1,P=[],G=[];
   for(const {g,b,r0} of obs){
    const v=md(l*s+t-r0,A),p=Math.floor(v/s),j=v%s;
    P.push([g,b+v*B]);
    const wrap=Math.ceil((s-j)/3);G.push([g+4*p,b+j*B],[g+4*(p+R*wrap+1),b+(j+3*wrap-s)*B]);
   }
   C.push({d:r-l,r,t,P:prune(P),G:prune(G)});
  }
 }
 ok(C.length<=25*s,"positive original fine cells",S,i,C.length);return C;
}
function fastRows(S0){
 const C=[0,1,2].map(i=>cellsFor(S0,i)),{s,B}=S0,alpha=s*B;
 return function(S){
  const heavy=S.w>=alpha,up=heavy?alpha:S.w,X=C.map(arr=>{
   let small=0,large=0n,H=0,rmax=-1;for(const {d,r,t,P,G} of arr){
    const set=heavy?P:G;let u=Infinity;
    for(let i=0;i<set.length;i+=2)u=Math.min(u,set[i]*S.a+set[i+1]);
    const end=u+d*up;
    const seg=(d%2===1?(d+1)/2*(u+end):(d+1)*((u+end)/2));
    if(small+seg>3000000000000000){large+=BigInt(small);small=0;}small+=seg;
    if(end>H){H=end;rmax=r*s+t;}
   }
   ok(Number.isSafeInteger(small)&&Number.isSafeInteger(H),"positive exact source sum",S,H,small);
   return {SUM:large+BigInt(small),H,rmax};
  });
  const hs=X.map((q,i)=>[1,4,7][i]*S.a+8*q.H),H=Math.max(...hs),I=hs.indexOf(H),F=H-S.m,den=2n*BigInt(S.A);
  const G=7n*BigInt(S.a)*BigInt(S.A)+2n*(2n*BigInt(X[0].SUM)+3n*BigInt(X[1].SUM)+3n*BigInt(X[2].SUM))-BigInt(S.m-1)*BigInt(S.A);
  ok(G%den===0n&&Number.isSafeInteger(H),"actual genus",S,H,G.toString(),den.toString());
  const g=G/den,W=4n*BigInt(F+1)-5n*g;return {F,g,W,H,I,r:X[I].rmax};
 };
}

function fastRStrides(S0){
 const {A,R,s,B,u,a,x}=S0,groups=[];
 function prune(a){a.sort((u,v)=>u[0]-v[0]||u[1]-v[1]);let b=Infinity;const L=[];
  for(const [k,z]of a)if(z<b){b=z;L.push(k,z);}return L;}
 for(let i=0;i<3;i++){
  const obs=alphabet[i].flatMap(([L,X])=>[0,1].flatMap(j=>[0,1,2,3].map(k=>{const g=L+k,b=j*u-X*x;return {g,b,o:md(g*a+b,A)};})));
  const c=[...new Set([0,A,...obs.flatMap(z=>Array.from({length:Math.floor((A-1)/s)+1},(_,j)=>md(z.o+j*s,A)))])].sort((a,b)=>a-b),all=[];
  for(let z=0;z+1<c.length;z++)for(let f=0;f<3;f++){
   const l=c[z]+f,h=c[z+1]-1;if(l>h)continue;
   const d=Math.floor((h-l)/3),P=[],G=[],D=[];
   for(const {g,b,o} of obs){const v=md(l-o,A),p=Math.floor(v/s),tt=v%s,j=Math.ceil((s-tt)/3);
    ok(v+3*d<A&&Math.floor((v+3*d)/s)===p,"stride constant old p",S0,i,l,d,v);
    P.push([g,b+v*B]);G.push([g+4*p,b+tt*B]);D.push([g+4*(p+R*j+1),b+(tt+3*j-s)*B]);
   }
   all.push({l,d,P:prune(P),G:prune(G),D:prune(D)});
  }
  groups.push(all);
 }
 return function(S){
  const heavy=S.w>=s*B,up=3*B,down=-R*S.w,den=up-down;
  const add=(n,y,z)=>n%2===0?n/2*(y+z):n*((y+z)/2);
  const ph=groups.map(A=>{
   let large=0n,small=0,H=0,rmax=-1;
   function storeSum(v){if(small+v>3000000000000000){large+=BigInt(small);small=0;}small+=v;}
   for(const c of A){
    const d=c.d,L=heavy?c.P:c.G;let U=Infinity,D=Infinity;
    for(let j=0;j<L.length;j+=2)U=Math.min(U,L[j]*S.a+L[j+1]);
    if(!heavy)for(let j=0;j<c.D.length;j+=2)D=Math.min(D,c.D[j]*S.a+c.D[j+1]);
    const V=D-U,k=heavy?d:Math.min(d,Math.max(-1,(V-md(V,den))/den)),z=k+1;
    if(k>=0){const q=U+up*k;storeSum(add(k+1,U,q));if(q>H){H=q;rmax=c.l+3*k;}}
    if(z<=d){const q=D+down*z;storeSum(add(d-z+1,q,D+down*d));if(q>H){H=q;rmax=c.l+3*z;}}
   }
   return {H,SUM:large+BigInt(small),rmax};
  });
  const hs=ph.map((p,i)=>[1,4,7][i]*S.a+8*p.H),H=Math.max(...hs),I=hs.indexOf(H),F=H-S.m,den0=2n*BigInt(A),
   G0=7n*BigInt(S.a)*BigInt(A)+2n*(2n*ph[0].SUM+3n*ph[1].SUM+3n*ph[2].SUM)-BigInt(S.m-1)*BigInt(A);
  ok(G0%den0===0n,"stride original genus",S,G0.toString());
  const g=G0/den0,W=4n*BigInt(F+1)-5n*g;return {H,I,F,g,W,r:ph[I].rmax};
 };
}

const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
function frac(a,b){if(b<0){a=-a;b=-b;}const d=gcd(a,b);return [a/d,b/d];}
const cmp=(a,b)=>a[0]*b[1]-b[0]*a[1],key=a=>a.join("/"),ZERO=[0,1];
const modeMenu=[[[0,0],[2,1],[4,2]],[[0,0],[2,1],[1,1]],[[0,0],[-1,0],[1,1]]];
const count=[2,3,3],phase=[1,4,7];
function starts(R,i){
 const nu=(R+1)/3;
 return modeMenu[i].flatMap(([f,l])=>[0,1].flatMap(u=>[0,1,2,3].map(k=>[md(nu*(3*k+6*u+f)-2*u,4*R),l+k])));
}
function lowerHull(lines){
 lines.sort((x,y)=>y[0]-x[0]||x[1]-y[1]); const h=[];
 for(let j=0;j<lines.length;j++){
  const [a,b]=lines[j];if(j&&a===lines[j-1][0])continue;
  let t=null;
  while(h.length){
   const q=h.at(-1);t=frac(b-q.b,q.a-a);if(q.t===null||cmp(t,q.t)>0)break;h.pop();
  }
  h.push({a,b,t:h.length?t:null});
 }
 return h;
}
const median=(a,b)=>[a[0]+b[0],a[1]+b[1]];
const sum=(l,r)=>(l+r)*(r-l+1)/2;

function compile(R,pure){
 const L=pure?[1,1]:ZERO,top=pure?[(R+1)/3+1,1]:[1,1],strips=[],ev=new Map([[key(top),{t:top,u:[]}]]);
 function flag(t,id,v){
  const K=key(t);if(!ev.has(K))ev.set(K,{t,u:[]});ev.get(K).u.push([id,v]);
 }
 let activePieces=0;
 for(let i=0;i<3;i++)for(let t=0;t<4;t++){
  const base=starts(R,i).map(([o,g])=>{const c=(o-o%4)/4+Number(t<o%4);return [md(c,R),md(t-o,4),g];});
  const cut=[...new Set([0,R,...base.map(x=>x[0])])].sort((a,b)=>a-b);
  for(let z=0;z+1<cut.length;z++){
   const a=cut[z],b=cut[z+1]-1,id=strips.length,nn=b-a+1,sm=sum(a,b);strips.push({i,t});
   const list=base.map(([o,k,g])=>{const c=md(a-o,R)-a;return pure?[g,k+4*c]:[g+4*c,k];});
   const h=lowerHull(list);let j=0;
   while(j+1<h.length&&cmp(h[j+1].t,L)<=0)j++;
   for(let j0=j;j0<h.length;j0++){
    const z=j0===j?L:h[j0].t;if(cmp(z,top)>=0)break;
    const {a:pa,b:pb}=h[j0],SA=nn*pa+(pure?0:4*sm),SB=nn*pb+(pure?4*sm:0);
    flag(z,id,{SA:count[i]*SA,SB:count[i]*SB,h:[pa+(pure?0:4*b),pb+(pure?4*b:0),4*b+t]});activePieces++;
   }
  }
 }
 return {events:[...ev.values()].sort((a,b)=>cmp(a.t,b.t)),strips,activePieces};
}

function model(R){
 const agg=[],kap=4,den=16*kap*R;
 for(const pure of [false,true]){
  const {events,strips}=compile(R,pure),act=[];let sa=0,sb=0;
  for(let k=0;k+1<events.length;k++){
   const L=events[k].t,H=events[k+1].t;
   for(const [i,p]of events[k].u){if(act[i]){sa-=act[i].SA;sb-=act[i].SB;}sa+=p.SA;sb+=p.SB;act[i]=p;}
   const ca=-70*kap*R-5*kap*sa,cb=-80*kap*R-5*kap*sb,scale=128*(kap*R-1);
   const E=act.map((p,i)=>[ca+phase[strips[i].i]*den+scale*p.h[0],cb+scale*(p.h[1]+1)]);
   agg.push({L,H,E});
  }
 }
 return {den,agg};
}
const bi=BigInt,floor=(n,d)=>n>=0n?n/d:(n-d+1n)/d,ceil=(n,d)=>-floor(-n,d);
function uncovered(S,m){
 const end=4*S.x-1;if(S.s<63)return [[0,end]];
 const ds=bi(S.s)*bi(S.B),w=bi(S.w),h=8n*bi(S.A),U=bi(S.B)*bi(m.den)*936n,bands=[];
 for(const {L,H,E} of m.agg){
  let a=Math.max(0,Number(ceil(bi(L[0])*ds-bi(L[1])*w,bi(L[1])*h))),b=Math.min(end,Number(floor(bi(H[0])*ds-bi(H[1])*w,bi(H[1])*h)));
  for(const [x,y]of E){
   if(a>b)break;const c=U-bi(y)*ds-bi(x)*w;
   if(x>0)b=Math.min(b,Number(floor(c,bi(x)*h)));
   else if(x<0)a=Math.max(a,Number(ceil(-c,-bi(x)*h)));
   else if(c<0n){b=a-1;break;}
  }
  if(a<=b)bands.push([a,b]);
 }
 bands.sort((a,b)=>a[0]-b[0]);const env=[];
 for(const p of bands){if(env.length&&p[0]<=env.at(-1)[1]+1)env.at(-1)[1]=Math.max(env.at(-1)[1],p[1]);else env.push(p);}
 return env;
}
function smart(lo,hi){
 let cases=0,prices=0,modelSafe=0,intervals=0,endpoints=0,min=null,where=null,pruned=0;
 for(let R=lo;R<=hi;R+=6){
  const M=model(R);
  for(let s=1;s<=Math.max(61,Math.floor((936-3*R)/2));s+=2){
   if((R+1)*s%8!==1||(R+1)*s<21)continue;
   const S=src(R,s,0),todo=uncovered(S,M),n=todo.reduce((a,[i,j])=>a+j-i+1,0);
   cases++;modelSafe+=4*S.x-n;
   if(!n){pruned++;continue;}
   const run=(s>=4*R?fastRStrides:fastRows)(S),memo=new Map();let found=0;
   function g(j){if(!memo.has(j))memo.set(j,run(src(R,s,2*j)));return memo.get(j);}
   while(todo.length){
    const [i,j]=todo.pop(),a=g(i),b=g(j),w=4n*bi(a.F+1)-5n*b.g;
    if(w>0n){found+=j-i+1;intervals++;if(min===null||w<min){min=w;where=[R,s,2*i,2*j];}}
    else{ok(i<j,"actual failed singleton",R,s,2*i,w.toString());const p=(i+j)>>1;todo.push([i,p],[p+1,j]);}
   }
   ok(found===n,"actual all-prices model complement",R,s,found,n);prices+=found;endpoints+=memo.size;
  }
 }
 return {lo,hi,cases,prices,modelSafe,intervals,endpoints,min:min.toString(),where,pruned};
}

function direct(S,y){
 if(y<0)return false;
 for(let j=0;j*S.b<=y;j++){
  const v=y-j*S.b;let i=0;while(md(v-i*S.a,8))i++;
  for(;i*S.a<=v;i+=8){const h=(v-i*S.a)/8;if(h>=md(h,S.A)*S.B||h>=S.u+md(h-S.u,S.A)*S.B)return true;}
 }
 return false;
}
function graph(S){
 const {A,m, B,u,a,b}=S,nodes=[8*B,8*u,a,b],at=new Float64Array(m);at.fill(Infinity);at[0]=0;const h=[];
 const add=(r,v)=>{let i=h.length;h.push([r,v]);while(i){const p=(i-1)>>1;if(h[p][1]<=v)break;h[i]=h[p];i=p;}h[i]=[r,v];};
 function pop(){const f=h[0],e=h.pop();if(h.length){let i=0;while(2*i+1<h.length){let j=2*i+1;if(j+1<h.length&&h[j+1][1]<h[j][1])j++;if(h[j][1]>=e[1])break;h[i]=h[j];i=j;}h[i]=e;}return f;}
 add(0,0);while(h.length){const [r,z]=pop();if(at[r]!==z)continue;for(const p of nodes){const rr=(r+p)%m,w=z+p;if(w<at[rr]){at[rr]=w;add(rr,w);}}}
 return at;
}


function physical(R,s,T){
 const S=src(R,s,T),cells=(s>=4*R?fastRStrides:fastRows)(src(R,s,0)),z=cells(S),D=graph(S);
 let H=-Infinity,sum=0n;
 for(const v of D){H=Math.max(H,v);sum+=bi(v);}
 const den=2n*bi(S.m),X=2n*sum-bi(S.m-1)*bi(S.m);
 ok(X%den===0n,"source raw genus",S);
 const r=(( [1,4,7][z.I] )*S.a+8*z.r*S.B)%S.m;
 ok(H===z.H&&X/den===z.g&&D[r]===H&&direct(S,H)&&!direct(S,H-S.m),"independent original graph and gap",S,z,H);
 return {R,s,T,F:z.F,g:z.g.toString(),W:z.W.toString()};
}
function band(l,h,firstS=1,maxS=27,shape=false){
 let cases=0,prices=0,intervals=0,endpoints=0,small=null,loc=null,rzero=0;
 for(let R=l;R<=h;R+=6)for(let s=firstS;s<=(shape?Math.max(maxS,Math.floor((936-3*R)/2)):maxS);s+=2){
  if((R+1)*s%8!==1||(R+1)*s<21)continue;
  const S=src(R,s,0),d=S.x,act=(s>=4*R?fastRStrides:fastRows)(S),mem=new Map();let local=0;
  function calc(t){if(!mem.has(t))mem.set(t,act(src(R,s,2*t)));return mem.get(t);}
  const todo=[[0,4*d-1]];
  while(todo.length){
   const [i,j]=todo.pop(),L=calc(i),H=calc(j),b=4n*BigInt(L.F+1)-5n*H.g;
   if(b>0n){local+=j-i+1;intervals++;if(small===null||b<small){small=b;loc=[R,s,2*i,2*j];}}
   else{ok(i<j,"actual unresolved singleton",R,s,2*i,b.toString(),L);const d=(i+j)>>1;todo.push([i,d],[d+1,j]);}
  }
  ok(local===4*d,"complete actual pricing",R,s,d,local);prices+=local;cases++;endpoints+=mem.size;
 }
 return {l,h,firstS,maxS,shape,cases,prices,intervals,endpoints,min:small.toString(),loc};
}

if(quick){
 const a=band(2,2,11,879,false),b=smart(8,32),c=band(836,2204,1,1,false);
 ok(a.prices===47960&&b.prices===9543&&b.modelSafe===403089&&c.prices===28728,"finite quick coverage",a,b,c);
 return {a,b,c,control:physical(320,1,50)};
}
const z0=band(2,2,11,879,false),zPlus=band(836,2204,1,1,false);
ok([z0.cases,z0.prices,z0.intervals,z0.endpoints,z0.min].join()==="109,47960,420,840,693","first aspect",z0);
ok([zPlus.cases,zPlus.prices,zPlus.intervals,zPlus.endpoints,zPlus.min].join()==="57,28728,282,564,9051","large literal s1",zPlus);
const expect=[
 [8,32,274,9543,403089,322,639,"4119"],[38,62,245,19867,790709,286,569,"17356"],
 [68,92,218,32896,987072,315,630,"14130"],[98,152,351,100696,1927504,669,1338,"32784"],
 [158,302,404,459728,1605536,1784,3568,"12683"],[308,506,264,1114144,0,2598,5196,"115"],
 [512,710,263,1658896,0,2707,5414,"112755"],[716,830,155,1238440,0,1617,3234,"54660"]
];
const rows=expect.map(([l,h,...X])=>{
 const z=smart(l,h);ok([z.cases,z.prices,z.modelSafe,z.intervals,z.endpoints,z.min].join()===X.join(),"exact original medium finite block",z,X);return z;
});
const total=[z0,...rows,zPlus].reduce((u,z)=>[u[0]+z.cases,u[1]+z.prices,u[2]+(z.modelSafe??0),u[3]+z.intervals,u[4]+z.endpoints],[0,0,0,0,0]);
ok(total.join()==="2340,4710898,5713910,11000,21992","exact finite original total",total);
const controls=[[2,163,0],[2,163,78],[26,3,0],[320,1,0],[320,1,50],[896,1,296],[896,1,590]].map(q=>physical(...q));
return {z0,rows,zPlus,total,controls};

}
function literalWinding(){

const mod=(x,m)=>(x%m+m)%m,ok=(b,...p)=>{if(!b)throw p;};
function source(R,s,T=0){
 const A=R*s+3,J=(A+s)/4,x=(J-3)/3,B=8*A+1,u=(17*A+1)/2,Z=3*B+T*A,p=Z+x,h=p+x,a=h+x,b=5*a-8*x,w=4*a,m=8*A;
 ok(R%6===2&&(R+1)*s%8===1&&Number.isInteger(x)&&x>=1&&T%2===0&&T>=0&&T<8*x&&A%2===1&&a%2===1&&J<u%A&&B<u&&u<p&&p<(x+3)*B&&h<(2*x+3)*B&&a<J*B&&2*u===B+9*A&&a>8*A&&b>8*u,"true source",R,s,T);
 return {R,s,T,A,J,x,B,u,Z,p,h,a,b,w,m};
}
function terms(S,t,r){
 const {A,R,s,h,x,p,u,a,w,B}=S,fs=t<2?[0,h,2*h]:t<5?[0,h,p]:[0,-x,p],out=[];
 for(let j=0;j<3;j++)for(let i=0;i<2;i++)for(let k=0;k<4;k++){
  const o=fs[j]+i*u+k*a,v=mod(r-o,A),q=v%s,p0=(v-q)/s,z=Math.ceil((s-q)/3),b=q+3*z-s,na=p0+R*z+1;
  out.push({o,v,q,z,b,na,j,i,k,x0:o+p0*w+q*B,pure:o+v*B,seam:o+na*w+b*B});
 }
 return out;
}
function direct(S,y){
 if(y<0)return false;
 for(let j=0;j*S.b<=y;j++){
  const v=y-j*S.b;let i=0;while(mod(v-i*S.a,8))i++;
  for(;i*S.a<=v;i+=8){const h=(v-i*S.a)/8;if(h>=mod(h,S.A)*S.B||h>=S.u+mod(h-S.u,S.A)*S.B)return true;}
 }
 return false;
}
function graph(S){
 const {A,m, B,u,a,b}=S,nodes=[8*B,8*u,a,b],at=new Float64Array(m);at.fill(Infinity);at[0]=0;const h=[];
 const add=(r,v)=>{let i=h.length;h.push([r,v]);while(i){const p=(i-1)>>1;if(h[p][1]<=v)break;h[i]=h[p];i=p;}h[i]=[r,v];};
 function pop(){const f=h[0],e=h.pop();if(h.length){let i=0;while(2*i+1<h.length){let j=2*i+1;if(j+1<h.length&&h[j+1][1]<h[j][1])j++;if(h[j][1]>=e[1])break;h[i]=h[j];i=j;}h[i]=e;}return f;}
 add(0,0);while(h.length){const [r,z]=pop();if(at[r]!==z)continue;for(const p of nodes){const rr=(r+p)%m,w=z+p;if(w<at[rr]){at[rr]=w;add(rr,w);}}}
 return at;
}

function foil(R,s,L){
 const S=source(R,s),{A,a,w,B,x,m}=S,r=A-3*L+1,D=graph(S),H=D.reduce((a,b)=>Math.max(a,b),0),sum=D.reduce((a,b)=>a+BigInt(b),0n);
 ok(s>(52*R+12)*L+40&&s%3!==0&&L>=2&&w<s*B,"winding domain",S,L);
 const heads=[];
 for(let t=0;t<8;t++){
  let got=Infinity,reduced=Infinity,previous=Infinity,fake=Infinity,bfree=Infinity,all=[];
  for(const z of terms(S,t,r)){
   reduced=Math.min(reduced,z.x0,z.pure,z.seam);fake=Math.min(fake,z.x0,z.pure,z.seam-z.b*B);
   bfree=Math.min(bfree,z.x0,z.pure);
   for(let jj=1;jj<=3;jj++)if(mod(jj*s-z.q,3)===0){
    const l=(jj*s-z.q)/3,N=Math.floor((z.v+l*A)/s);
    bfree=Math.min(bfree,z.o+N*w);break;
   }
   for(let i=0;i<=L+4;i++){
    const y=z.v+i*A,N=Math.floor(y/s),q=y%s,pr=z.o+N*w+q*B;
    if(i<L-1)previous=Math.min(previous,pr);
    if(pr<got){got=pr;all=[];}if(pr===got)all.push([z.j,z.i,z.k,N,i,q]);
   }
  }
  const Y=(t+32*R*L)*a+8*B,rr=(t*a+8*r*B)%m;
  ok(t*a+8*got===Y&&t*a+8*reduced===Y&&D[rr]===Y&&direct(S,Y)&&!direct(S,Y-m)&&bfree>got&&previous>got&&fake<got&&JSON.stringify(all)===JSON.stringify([[0,0,0,R*L,L-1,1]]),"literal all-origin winding foil",S,L,t,Y,got,all,previous,fake,bfree,D[rr]);
  heads.push({t,Y,earlier:t*a+8*previous,bfree:t*a+8*bfree,wrongOmitB:t*a+8*fake});
 }
 const F=H-m,g0=(2n*sum-BigInt(m-1)*BigInt(m))/(2n*BigInt(m)),W=4n*BigInt(F+1)-5n*g0;
 return {R,s,L,A,r,F,g:g0.toString(),W:W.toString(),heads};
}
const out=[[2,283,2],[2,1211,10],[2,11651,100],[8,905,2],[14,2263,3]].map(q=>foil(...q));
return out;
}
function physicalTransfer(){

const mod=(x,m)=>(x%m+m)%m,ok=(b,...p)=>{if(!b)throw p;};
function source(R,s,T=0){
 const A=R*s+3,J=(A+s)/4,x=(J-3)/3,B=8*A+1,u=(17*A+1)/2,Z=3*B+T*A,p=Z+x,h=p+x,a=h+x,b=5*a-8*x,w=4*a,m=8*A;
 ok(R%6===2&&(R+1)*s%8===1&&Number.isInteger(x)&&x>=1&&T%2===0&&T>=0&&T<8*x&&A%2===1&&a%2===1&&J<u%A&&B<u&&u<p&&p<(x+3)*B&&h<(2*x+3)*B&&a<J*B&&2*u===B+9*A&&a>8*A&&b>8*u,"true source",R,s,T);
 return {R,s,T,A,J,x,B,u,Z,p,h,a,b,w,m};
}
function terms(S,t,r){
 const {A,R,s,h,x,p,u,a,w,B}=S,fs=t<2?[0,h,2*h]:t<5?[0,h,p]:[0,-x,p],out=[];
 for(let j=0;j<3;j++)for(let i=0;i<2;i++)for(let k=0;k<4;k++){
  const o=fs[j]+i*u+k*a,v=mod(r-o,A),q=v%s,p0=(v-q)/s,z=Math.ceil((s-q)/3),b=q+3*z-s,na=p0+R*z+1;
  out.push({o,v,q,z,b,na,j,i,k,x0:o+p0*w+q*B,pure:o+v*B,seam:o+na*w+b*B});
 }
 return out;
}
function direct(S,y){
 if(y<0)return false;
 for(let j=0;j*S.b<=y;j++){
  const v=y-j*S.b;let i=0;while(mod(v-i*S.a,8))i++;
  for(;i*S.a<=v;i+=8){const h=(v-i*S.a)/8;if(h>=mod(h,S.A)*S.B||h>=S.u+mod(h-S.u,S.A)*S.B)return true;}
 }
 return false;
}
function graph(S){
 const {A,m, B,u,a,b}=S,nodes=[8*B,8*u,a,b],at=new Float64Array(m);at.fill(Infinity);at[0]=0;const h=[];
 const add=(r,v)=>{let i=h.length;h.push([r,v]);while(i){const p=(i-1)>>1;if(h[p][1]<=v)break;h[i]=h[p];i=p;}h[i]=[r,v];};
 function pop(){const f=h[0],e=h.pop();if(h.length){let i=0;while(2*i+1<h.length){let j=2*i+1;if(j+1<h.length&&h[j+1][1]<h[j][1])j++;if(h[j][1]>=e[1])break;h[i]=h[j];i=j;}h[i]=e;}return f;}
 add(0,0);while(h.length){const [r,z]=pop();if(at[r]!==z)continue;for(const p of nodes){const rr=(r+p)%m,w=z+p;if(w<at[rr]){at[rr]=w;add(rr,w);}}}
 return at;
}


function physicalRow(S,i){
 const t0=[1,4,7][i],{A,s,w,B}=S,fs=i===0?[0,S.h,2*S.h]:i===1?[0,S.h,S.p]:[0,-S.x,S.p];
 const anchors=fs.flatMap(f=>[0,1].flatMap(j=>[0,1,2,3].map(k=>f+j*S.u+k*S.a)));
 let total=0n,H=-Infinity,r0=-1,nn=0;
 const heavy=w>=s*B,rate=heavy?s*B:w;
 for(let t=0;t<s;t++){
  const n=Math.floor((A-1-t)/s)+1;
  const cuts=[...new Set([0,n,...anchors.map(o=>Math.min(n,Math.max(0,Math.ceil((mod(o,A)-t)/s))))])].sort((a,b)=>a-b);
  for(let q=0;q+1<cuts.length;q++){
   const l=cuts[q],r=cuts[q+1]-1,d=r-l;
   let z=Infinity;
   for(const o of anchors){
    const v=mod(l*s+t-o,A),tt=v%s,p=(v-tt)/s;
    if(heavy)z=Math.min(z,o+v*B);
    else{
     const k=Math.ceil((s-tt)/3),bb=tt+3*k-s;
     z=Math.min(z,o+p*w+tt*B,o+(p+S.R*k+1)*w+bb*B);
    }
   }
   total+=BigInt(d+1)*(2n*BigInt(z)+BigInt(rate)*BigInt(d))/2n;
   const y=z+d*rate;if(y>H){H=y;r0=r*s+t;}
   nn++;
  }
 }
 ok(r0>=0&&nn<=25*s&&Number.isSafeInteger(H),"literal q-strip maximum",S,i,nn,H,r0);
 return {total,H,r0,nn};
}
function exact(S,control=false){
 const V=[0,1,2].map(i=>physicalRow(S,i)),M=Math.max(...V.map((c,i)=>[1,4,7][i]*S.a+8*c.H)),F=M-S.m,div=2n*BigInt(S.A);
 const G=7n*BigInt(S.a)*BigInt(S.A)+2n*(2n*V[0].total+3n*V[1].total+3n*V[2].total)-BigInt(S.m-1)*BigInt(S.A);
 ok(G%div===0n,"original genus exact",S,G.toString());
 const g=G/div,W=4n*BigInt(F+1)-5n*g;
 if(control){const D=graph(S);let h=-Infinity,t=0n;for(const v of D){h=Math.max(h,v);t+=BigInt(v);}
  const gv=(2n*t-BigInt(S.m-1)*BigInt(S.m))/(2n*BigInt(S.m));
  ok(h===M&&gv===g,"independent true graph and genus",S,h,M,gv.toString(),g.toString());}
 return {F,g,W,M};
}
function opt(S,r){
 const q=terms(S,7,r);
 return Math.min(...q.map(y=>S.w>=S.s*S.B?y.pure:Math.min(y.x0,y.seam)));
}
const idealMenu=[[[0,0],[2,1],[4,2]],[[0,0],[2,1],[1,1]],[[0,0],[-1,0],[1,1]]];
function idealQ4(S,i,c){
 const {R,s,w,B}=S,e=1,unit=s*B,nu=(R+1)/3;let Q=Infinity;
 for(const [f,L] of idealMenu[i])for(let j=0;j<2;j++)for(let k=0;k<4;k++){
  const mu=nu*(3*k+6*j+f)-2*e*j,v=mod(c-mu,4*R),p=Math.floor(v/4),t=v%4;
  Q=Math.min(Q,(L+k)*w+t*unit+4*(e===1?p*Math.min(w,unit):Math.min(p*unit,(R-p)*w)));
 }return Q;
}

function transfer(R,s,T){
 const S=source(R,s,T),{A,B,w,u,x,a,m}=S,kap=4,den=16*kap*R,unit=s*B,
 M=[0,1,2].map(i=>Array.from({length:4*R},(_,j)=>idealQ4(S,i,j)));
 const sum=M.reduce((a,row,i)=>a+[2,3,3][i]*row.reduce((a,b)=>a+b,0),0),mu=14*R*w+16*R*unit+sum;
 let N=null,I=-1,J=-1;
 for(let i=0;i<3;i++)for(let j=0;j<4*R;j++){
  const H4=M[i][j]+unit,Y=BigInt(den*[1,4,7][i])*BigInt(w)+128n*BigInt(kap*R-1)*BigInt(H4)-5n*BigInt(kap)*BigInt(mu);
  if(N===null||Y>N){N=Y;I=i;J=j;}
 }
 const tgt=2n*BigInt(den)*BigInt(unit)+(R===2?0n:BigInt(R*den/4)*BigInt(Math.min(w,unit)));
 ok(N>=tgt,"actual enhanced remainder-three ideal margin",S,I,J,N.toString(),tgt.toString());
 const H4=M[I][J]+unit,k=R===2?21:9,pad=R===2?26:15,c=R===2?36:10,W0=BigInt(R)*BigInt(w),
  rr=BigInt((J+1)*s-c)*W0-3n*BigInt(H4),r=Number(rr/(4n*W0)),t=[1,4,7][I];
 const arr=terms(S,t,r),P=Math.min(...arr.map(u=>w>=unit?u.pure:Math.min(u.x0,u.seam))),Y=t*a+8*P,Z=exact(S,R===2||R===8);
 ok(r>=0&&r<A&&BigInt(4*P-H4+4*k*B+8*x)*W0+3n*BigInt(H4)*BigInt(B)>=0n,"real buffered remainder-three lower",S,r,Y,H4,I,J);
 ok(16n*BigInt(R)*Z.g+8n*BigInt(R*(m-1))<=BigInt(mu)+128n*BigInt(R*(pad*B+u)),"actual true mean",S,r,Y,mu,Z.g.toString());
 ok(direct(S,Y)&&!direct(S,Y-m),"actual predecessor gap",S,r,Y);
 return {R,s,T,t,r,Y,F:Z.F,g:Z.g.toString(),W:Z.W.toString(),price:[w,unit]};
}
const P=[[278,63,0],[278,63,100],[278,63,102],[8,457,888],[8,457,890],[2,883,0],[2,883,1740],[2,883,1742]].map(q=>transfer(...q));
return P;
}
function physicalLargeAspect(){

const mod=(x,m)=>(x%m+m)%m,ok=(b,...p)=>{if(!b)throw p;};
function source(R,s,T=0){
 const A=R*s+3,J=(A+s)/4,x=(J-3)/3,B=8*A+1,u=(17*A+1)/2,Z=3*B+T*A,p=Z+x,h=p+x,a=h+x,b=5*a-8*x,w=4*a,m=8*A;
 ok(R%6===2&&(R+1)*s%8===1&&Number.isInteger(x)&&x>=1&&T%2===0&&T>=0&&T<8*x&&A%2===1&&a%2===1&&J<u%A&&B<u&&u<p&&p<(x+3)*B&&h<(2*x+3)*B&&a<J*B&&2*u===B+9*A&&a>8*A&&b>8*u,"true source",R,s,T);
 return {R,s,T,A,J,x,B,u,Z,p,h,a,b,w,m};
}
function terms(S,t,r){
 const {A,R,s,h,x,p,u,a,w,B}=S,fs=t<2?[0,h,2*h]:t<5?[0,h,p]:[0,-x,p],out=[];
 for(let j=0;j<3;j++)for(let i=0;i<2;i++)for(let k=0;k<4;k++){
  const o=fs[j]+i*u+k*a,v=mod(r-o,A),q=v%s,p0=(v-q)/s,z=Math.ceil((s-q)/3),b=q+3*z-s,na=p0+R*z+1;
  out.push({o,v,q,z,b,na,j,i,k,x0:o+p0*w+q*B,pure:o+v*B,seam:o+na*w+b*B});
 }
 return out;
}
function direct(S,y){
 if(y<0)return false;
 for(let j=0;j*S.b<=y;j++){
  const v=y-j*S.b;let i=0;while(mod(v-i*S.a,8))i++;
  for(;i*S.a<=v;i+=8){const h=(v-i*S.a)/8;if(h>=mod(h,S.A)*S.B||h>=S.u+mod(h-S.u,S.A)*S.B)return true;}
 }
 return false;
}
function graph(S){
 const {A,m, B,u,a,b}=S,nodes=[8*B,8*u,a,b],at=new Float64Array(m);at.fill(Infinity);at[0]=0;const h=[];
 const add=(r,v)=>{let i=h.length;h.push([r,v]);while(i){const p=(i-1)>>1;if(h[p][1]<=v)break;h[i]=h[p];i=p;}h[i]=[r,v];};
 function pop(){const f=h[0],e=h.pop();if(h.length){let i=0;while(2*i+1<h.length){let j=2*i+1;if(j+1<h.length&&h[j+1][1]<h[j][1])j++;if(h[j][1]>=e[1])break;h[i]=h[j];i=j;}h[i]=e;}return f;}
 add(0,0);while(h.length){const [r,z]=pop();if(at[r]!==z)continue;for(const p of nodes){const rr=(r+p)%m,w=z+p;if(w<at[rr]){at[rr]=w;add(rr,w);}}}
 return at;
}


function physicalRow(S,i){
 const t0=[1,4,7][i],{A,s,w,B}=S,fs=i===0?[0,S.h,2*S.h]:i===1?[0,S.h,S.p]:[0,-S.x,S.p];
 const anchors=fs.flatMap(f=>[0,1].flatMap(j=>[0,1,2,3].map(k=>f+j*S.u+k*S.a)));
 let total=0n,H=-Infinity,r0=-1,nn=0;
 const heavy=w>=s*B,rate=heavy?s*B:w;
 for(let t=0;t<s;t++){
  const n=Math.floor((A-1-t)/s)+1;
  const cuts=[...new Set([0,n,...anchors.map(o=>Math.min(n,Math.max(0,Math.ceil((mod(o,A)-t)/s))))])].sort((a,b)=>a-b);
  for(let q=0;q+1<cuts.length;q++){
   const l=cuts[q],r=cuts[q+1]-1,d=r-l;
   let z=Infinity;
   for(const o of anchors){
    const v=mod(l*s+t-o,A),tt=v%s,p=(v-tt)/s;
    if(heavy)z=Math.min(z,o+v*B);
    else{
     const k=Math.ceil((s-tt)/3),bb=tt+3*k-s;
     z=Math.min(z,o+p*w+tt*B,o+(p+S.R*k+1)*w+bb*B);
    }
   }
   total+=BigInt(d+1)*(2n*BigInt(z)+BigInt(rate)*BigInt(d))/2n;
   const y=z+d*rate;if(y>H){H=y;r0=r*s+t;}
   nn++;
  }
 }
 ok(r0>=0&&nn<=25*s&&Number.isSafeInteger(H),"literal q-strip maximum",S,i,nn,H,r0);
 return {total,H,r0,nn};
}
function exact(S,control=false){
 const V=[0,1,2].map(i=>physicalRow(S,i)),M=Math.max(...V.map((c,i)=>[1,4,7][i]*S.a+8*c.H)),F=M-S.m,div=2n*BigInt(S.A);
 const G=7n*BigInt(S.a)*BigInt(S.A)+2n*(2n*V[0].total+3n*V[1].total+3n*V[2].total)-BigInt(S.m-1)*BigInt(S.A);
 ok(G%div===0n,"original genus exact",S,G.toString());
 const g=G/div,W=4n*BigInt(F+1)-5n*g;
 if(control){const D=graph(S);let h=-Infinity,t=0n;for(const v of D){h=Math.max(h,v);t+=BigInt(v);}
  const gv=(2n*t-BigInt(S.m-1)*BigInt(S.m))/(2n*BigInt(S.m));
  ok(h===M&&gv===g,"independent true graph and genus",S,h,M,gv.toString(),g.toString());}
 return {F,g,W,M};
}
function opt(S,r){
 const q=terms(S,7,r);
 return Math.min(...q.map(y=>S.w>=S.s*S.B?y.pure:Math.min(y.x0,y.seam)));
}
function mild(R,s,T){
 const S=source(R,s,T),{A,B,w,a,x,u,m}=S,Z=exact(S,s<=17),C=R/12,D=s/4;
 ok(R>=2204&&w<=s*B,"remainder three moderate scope",S);
 let H,q,t,loss,U;
 if(s<=403){
  H=C*w;q=Math.floor(C)-3;t=0;loss=7*w+x;U=H/2+10*w+s*B;
 }else{
  const V=D*B;H=C*w+V+Math.min(C*w,V);q=Math.floor(C)-4;
  const b=11+Math.ceil(3*H/(R*w));t=Math.floor(2*D)-b;
  loss=8*w+25*B+V/24+x;U=H/2+11*w+24*B;
 }
 const r=q*s+t,y=opt(S,r),Y=7*a+8*y;
 ok(y>=H-loss-1e-2&&Number(Z.g)+(m-1)/2<=3.5*a+8*U+1e-2,"original two-sided moderate",S,Y,Z.F,Z.W.toString(),H,loss);
 ok(direct(S,Y)&&!direct(S,Y-m),"moderate literal predecessor gap",S,r,Y);
 return {R,s,T,r,Y,F:Z.F,g:Z.g.toString(),W:Z.W.toString(),price:[w,s*B]};
}
function heavy(R,s,T0){
 const z=source(R,s),T=T0==="max"?8*z.x-2:T0,S=source(R,s,T),{A,B,a,w,x,u,m}=S,E=Math.ceil(13*s/12+12),D=A*B/12,la=a/D,H=D*(1+Math.min(2*la,la+1));
 const r=Math.floor(5*A/12)-E-1,Y=7*a+8*opt(S,r),Z=exact(S,s<=17);
 ok(R>=2204&&w>=s*B&&A/12>2*E+2&&la<2&&opt(S,r)>=H-(2*E+2)*B-2*x-1e-2,"physical heavy true head",S,r,Y,H);
 ok(Number(Z.g)+(m-1)/2<=D*(4+12.5*la)+8*((2*E+1)*B+u)+1e-2&&direct(S,Y)&&!direct(S,Y-m),"heavy real three-residue all gaps",S,Z.F,Z.g.toString(),r,Y);
 return {R,s,T,r,Y,F:Z.F,g:Z.g.toString(),W:Z.W.toString(),price:[w,s*B]};
}
const q={
 mild:[[2204,13,0],[2210,403,780],[2204,405,0],[2204,405,784]].map(x=>mild(...x)),
 heavy:[[2204,13,2],[2216,1,0],[2216,1,"max"],[2210,403,782],[2204,405,786]].map(x=>heavy(...x))
};return q;

}
function main(mode,emit){
 if(!["--full","--ideal","--finite","--controls","--quick"].includes(mode))throw new Error("Unknown mode: "+mode);
 if(mode==="--full"||mode==="--ideal"||mode==="--quick")emit({ideal:checkIdeal(mode==="--quick")});
 if(mode==="--full"||mode==="--finite"||mode==="--quick")emit({finite:checkFinite(mode==="--quick")});
 if(mode==="--full"||mode==="--controls"||mode==="--quick"){
  emit({literalWinding:literalWinding()});
  emit({physicalTransfer:physicalTransfer()});
  emit({physicalLargeAspect:physicalLargeAspect()});
 }
}
if(typeof module!=="undefined")module.exports={main,checkIdeal,checkFinite,literalWinding,physicalTransfer,physicalLargeAspect};
if(typeof require!=="undefined"&&typeof module!=="undefined"&&require.main===module)main(process.argv[2]||"--full",q=>console.log(JSON.stringify(q)));
