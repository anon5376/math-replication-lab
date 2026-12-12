"use strict";
// Offline verifier for The Negative Signed Aspect Construction.
// Run: node negative-signed-master.js [--full|--ideal|--finite|--controls|--quick]
function idealRun(quick) {

const ok=(v,...z)=>{if(!v)throw z},mod=(x,m)=>(x%m+m)%m;
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
function frac(a,b){if(b<0){a=-a;b=-b;}const d=gcd(a,b);return [a/d,b/d];}
const cmp=(a,b)=>a[0]*b[1]-b[0]*a[1],key=a=>a.join("/"),ZERO=[0,1];
const menu=[[[0,0],[2,1],[4,2]],[[0,0],[2,1],[1,1]],[[0,0],[-1,0],[1,1]]];
const count=[2,3,3],phase=[1,4,7];
function starts(R,i){
 const nu=(R-1)/3;
 return menu[i].flatMap(([f,l])=>[0,1].flatMap(u=>[0,1,2,3].map(k=>[mod(nu*(3*k+6*u+f)+2*u,4*R),l+k])));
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
function compile(R){
 const top=[(R-1)/3+1,1],strips=[],events=new Map([[key(top),{t:top,u:[]}]]);
 function flag(t,id,rec){
  const K=key(t);if(!events.has(K))events.set(K,{t,u:[]});events.get(K).u.push([id,rec]);
 }
 events.set("1/1",{t:[1,1],u:[]});let localPieces=0,maxNum=0,maxDen=0;
 for(let i=0;i<3;i++)for(let t=0;t<4;t++){
  const base=starts(R,i).map(([v,g])=>{
   const p=(v-v%4)/4+(t<v%4?1:0);return {p:mod(p,R),f:mod(t-v,4),g};
  });
  const qs=[...new Set([0,R,...base.map(o=>o.p)])].sort((a,b)=>a-b);
  for(let j=0;j+1<qs.length;j++){
   const l=qs[j],r=qs[j+1]-1,id=strips.length;strips.push({i,t,l,r});
   const F=[],D=[];
   for(const {p,f,g} of base){const c=mod(l-p,R)-l;F.push([g,f+4*c]);D.push([g+4*(R-c),f]);}
   const fu=lowerHull(F),du=lowerHull(D),aff=new Map([[key(ZERO),ZERO],[key(top),top]]);
   for(const p of [...fu,...du])if(p.t&&cmp(p.t,ZERO)>0&&cmp(p.t,top)<0)aff.set(key(p.t),p.t);
   const ac=[...aff.values()].sort(cmp);let uf=0,df=0; 
   for(let j0=0;j0+1<ac.length;j0++){
    const L=ac[j0],H=ac[j0+1];
    while(uf+1<fu.length&&cmp(fu[uf+1].t,L)<=0)uf++;
    while(df+1<du.length&&cmp(du[df+1].t,L)<=0)df++;
    const A=fu[uf],B=du[df],slope=B.a-A.a,ice=B.b-A.b;
    const z=[L,H];
    for(let q=l;q<=r;q++){
     const aa=slope-4*q,bb=ice-4*q;if(!aa)continue;
     const t=frac(-bb,aa);if(cmp(t,L)>0&&cmp(t,H)<0)z.push(t);
    }
    z.sort(cmp);
    for(let k=0;k+1<z.length;k++){
     if(cmp(z[k],z[k+1])===0)continue;
     const [num,den]=median(z[k],z[k+1]),h=Math.max(l-1,Math.min(r,((slope*num+ice*den)-mod(slope*num+ice*den,4*(num+den)))/(4*(num+den)))),heads=[];
     const nU=h-l+1,nD=r-h;
     const SA=nU*A.a+nD*B.a-4*sum(h+1,r),SB=nU*A.b+nD*B.b+4*sum(l,h);
     if(nU)heads.push([A.a,A.b+4*h,4*h+t]);
     if(nD)heads.push([B.a-4*(h+1),B.b,4*(h+1)+t]);
     maxNum=Math.max(maxNum,Math.abs(z[k][0]));maxDen=Math.max(maxDen,z[k][1]);
     flag(z[k],id,{SA:count[i]*SA,SB:count[i]*SB,heads});localPieces++;
    }
   }
  }
 }
 return {R,top,events:[...events.values()].sort((a,b)=>cmp(a.t,b.t)),strips,localPieces,maxNum,maxDen};
}
function nonnegBig(a,b,t){return BigInt(a)*BigInt(t[0])+BigInt(b)*BigInt(t[1])>=0n;}
function nonneg(a,b,t){
 const c=a*t[0],d=b*t[1];
 return Math.abs(c)+Math.abs(d)<=Number.MAX_SAFE_INTEGER?c+d>=0:nonnegBig(a,b,t);
}
function certificate(R,trace=false){
 const {top,events,strips,localPieces,maxNum,maxDen}=compile(R);
 const action=Array(strips.length).fill(null),k=7,den=16*k*R,target=(R===4?43/16:23/8)*den;
 let SA=0,SB=0,last=-1,lastSub=-1,ngraph=0;
 for(let e=0;e+1<events.length;e++){
  const L=events[e].t,H=events[e+1].t;
  for(const [id,w] of events[e].u){if(action[id]){SA-=action[id].SA;SB-=action[id].SB;}action[id]=w;SA+=w.SA;SB+=w.SB;}
  const extra=(R===4?0:0.25)*R*den,cA=-70*k*R-5*k*SA-(cmp(L,[1,1])<0?extra:0),cB=-80*k*R-5*k*SB-target-(cmp(L,[1,1])>=0?extra:0),D=128*(k*R-1);
  function pass(id,h){
   if(!action[id])return false;
   const x=action[id].heads[h];if(!x)return false;
   const a=cA+phase[strips[id].i]*den+D*x[0],b=cB+D*(x[1]+1);
   return nonneg(a,b,L)&&nonneg(a,b,H);
  }
  let good=last>=0&&pass(last,lastSub);
  if(!good)for(let id=0;!good&&id<strips.length;id++){
   for(let h=0;h<action[id].heads.length;h++)if(pass(id,h)){last=id;lastSub=h;good=true;break;}
  }
  ok(good,"uncovered exact lambda interval",R,L,H,SA,SB);
  if(trace&&(e===0||e===1||e===events.length-2||e%Math.max(17,Math.floor(events.length/4))===1)){
   // Independent literal ideal 24-start sum at an interior rational, all actual quarter cells.
   const [n,d]=median(L,H);let literal=0;
   for(let i=0;i<3;i++){
    const Os=starts(R,i);
    for(let j=0;j<4*R;j++){
     let q0=Infinity;
     for(const [v,l] of Os){
      const u=mod(j-v,4*R),p=(u-u%4)/4,t=u%4;
      q0=Math.min(q0,l*n+(t+4*p)*d,(l+4*(R-p))*n+t*d);
     }
     literal+=count[i]*q0;
    }
   }
   ok(literal===SA*n+SB*d,"literal ideal mean",R,L,H,literal,SA*n+SB*d);
   const t=action[last].heads[lastSub],O=starts(R,strips[last].i);let y=Infinity;
   for(const [v,l] of O){const z=mod(t[2]-v,4*R),p=(z-z%4)/4,f=z%4;
    y=Math.min(y,l*n+(f+4*p)*d,(l+4*(R-p))*n+f*d);}
   ok(y===t[0]*n+t[1]*d,"literal ideal head",R,t,y,t[0]*n+t[1]*d);ngraph++;
  }
 }
 return {R,strips:strips.length,cuts:events.length-1,localPieces,ngraph,maxNum,maxDen};
}
function range(l,h,audit=[]){
 let n=0,c=0,p=0,ss=0,mn=0,md=0;const ends=[];
 for(let R=l;R<=h;R+=6){const z=certificate(R,audit.includes(R));if(R===l||R===h||z.ngraph)ends.push(z);
 n++;c+=z.cuts;p+=z.localPieces;ss=Math.max(ss,z.strips);mn=Math.max(mn,z.maxNum);md=Math.max(md,z.maxDen);}
 return {l,h,n,priceIntervals:c,localPieces:p,maxStrips:ss,maxNum:mn,maxDen:md,ends};
}

const small=certificate(4,true);
ok(small.cuts===3&&small.localPieces===80,"R=4 exact ideal seam",small);
const expected=[
 [10,502,83,7429,288932],
 [508,1102,100,27250,1007200],
 [1108,1702,100,47250,1727200],
 [1708,2302,100,67250,2447200],
 [2308,2902,100,87250,3167200],
 [2908,3502,100,107250,3887200],
 [3508,4102,100,127250,4607200],
 [4108,4702,100,147250,5327200],
 [4708,4852,25,39937,1444300]
];
if(quick){const a=range(508,568,[508,568]);ok(a.n===11&&a.localPieces===75548,"ideal quick scope",a);return {small,a};}
const rows=expected.map(([l,h,n,intervals,pieces])=>{
 const a=range(l,h,[l,h]);ok(a.n===n&&a.priceIntervals===intervals&&a.localPieces===pieces,"exact ideal count",a);
 return a;
});
const tot=rows.reduce((z,r)=>[z[0]+r.n,z[1]+r.priceIntervals,z[2]+r.localPieces,z[3]+r.ends.reduce((v,a)=>v+a.ngraph,0)],[0,0,0,0]);
ok(tot.join(",")==="808,658116,23903632,105","exact enhanced aggregate",tot);
return {small,rows,tot:[tot[0]+1,tot[1]+small.cuts,tot[2]+small.localPieces,tot[3]+small.ngraph]};
}
function exactOriginalRun(quick) {

const md=(x,m)=>(x%m+m)%m,ok=(b,...x)=>{if(!b)throw x};
function src(R,s,T){
 const A=R*s-1,J=(A-s)/4,x=(J-2)/3,B=8*A+1,u=(17*A+1)/2,Z=2*B+T*A,p=Z+x,h=Z+2*x,a=Z+3*x,b=5*a-8*x,w=4*a,m=8*A;
 ok(R%6===4&&(R-1)*s%8===5&&Number.isInteger(x)&&x>=1&&Number.isSafeInteger(w)&&T>=0&&T%2===0&&T<8*x&&a%2===1&&J<u%A&&B<u&&u<p&&p<(2+x)*B&&h<(2+2*x)*B&&a<J*B&&a>8*A&&b>8*u&&2*u===B+9*A,"source",R,s,T);
 return {R,s,T,A,J,x,B,u,Z,p,h,a,b,w,m};
}
const FS=(S,i)=>[[0,S.h,2*S.h],[0,S.h,S.p],[0,-S.x,S.p]][i];
function menu(S,i){const {u,a,A}=S;return FS(S,i).flatMap(f=>[0,1].flatMap(j=>[0,1,2,3].map(k=>{let C=f+j*u+k*a;return {C,r0:md(C,A)};})));}
function opt(S,r,i){
 const {A,s,R,B,w}=S;let y=Infinity;
 for(const {C,r0} of menu(S,i)){
  const v=md(r-r0,A),p=Math.floor(v/s),t=v%s;
  y=Math.min(y,C+v*B,C+(R-p)*w+(t+1)*B,C+(R*(s-t)-p-1)*w);
 }return y;
}
function row(S,i){
 const {A,R,s,B,w}=S,all=menu(S,i),a=s*B,d=-w;let SUM=0n,H=0,rmax=-1,n=0;
 for(let t=0;t<s;t++){
  const qn=R-Number(t===s-1);
  const cuts=[...new Set([0,qn,...all.map(o=>Math.min(qn,Math.max(0,Math.ceil((o.r0-t)/s))))])].sort((x,y)=>x-y);
  for(let z=0;z<cuts.length-1;z++){
   const l=cuts[z],r=cuts[z+1]-1;let U=Infinity,D=Infinity;
   for(const {C,r0} of all){
    const v=md(l*s+t-r0,A),p=Math.floor(v/s),b=v%s;
    U=Math.min(U,C+v*B);D=Math.min(D,C+(R-p)*w+(b+1)*B,C+(R*(s-b)-p-1)*w);
   }
   const w0=D-U,p0=(w0-md(w0,a-d))/(a-d),stop=Math.min(r-l,Math.max(-1,p0)),go=stop+1;
   if(stop>=0){SUM+=BigInt(stop+1)*(2n*BigInt(U)+BigInt(a)*BigInt(stop))/2n;const y=U+a*stop;if(y>H){H=y;rmax=(l+stop)*s+t;}}
   if(go<=r-l){SUM+=BigInt(r-l-go+1)*(2n*BigInt(D)+BigInt(d)*BigInt(go+r-l))/2n;const y=D+d*go;if(y>H){H=y;rmax=(l+go)*s+t;}}
   n++;
  }
 }
 ok(n<=25*s&&Number.isSafeInteger(H)&&rmax>=0,"phase range",S,i,n,rmax,H);
 return {SUM,H,rmax,cells:n};
}
function score(S,truth=false){
 const X=[0,1,2].map(i=>row(S,i)),heads=X.map((q,i)=>[1,4,7][i]*S.a+8*q.H),H=Math.max(...heads),I=heads.indexOf(H),r=X[I].rmax,F=H-S.m,J=2n*BigInt(S.A),G=7n*BigInt(S.a)*BigInt(S.A)+2n*(2n*X[0].SUM+3n*X[1].SUM+3n*X[2].SUM)-BigInt(S.m-1)*BigInt(S.A);
 ok(G%J===0n&&Number.isSafeInteger(H),"original genus",S,H,G.toString());
 const g=G/J,W=4n*BigInt(F+1)-5n*g;
 if(truth){for(let i=0;i<3;i++){
   let h=-Infinity,s=0n;for(let r0=0;r0<S.A;r0++){const z=opt(S,r0,i);h=Math.max(h,z);s+=BigInt(z);}
   ok(X[i].SUM===s&&X[i].H===h,"direct original phase weight",S,i,h,s.toString(),X[i]);
 }}
 return {F,g,W,H,I,r};
}

const alphabet=[[[0,0],[1,1],[2,2]],[[0,0],[1,1],[1,2]],[[0,0],[0,1],[1,2]]];
function cellsFor(S,i){
 const {A,R,s,B,u,a,x}=S,C=[];
 const obs=alphabet[i].flatMap(([L,X])=>[0,1].flatMap(j=>[0,1,2,3].map(k=>{
  const g=L+k,b=j*u-X*x;return {g,b,r0:md(g*a+b,A)};
 })));
 function prune(a){a.sort((x,y)=>x[0]-y[0]||x[1]-y[1]);const p=[];let b=Infinity;
  for(const [k,d] of a)if(d<b){b=d;p.push(k,d);}
  return p;
 }
 for(let t=0;t<s;t++){
  const n=R-Number(t===s-1),cuts=[...new Set([0,n,...obs.map(o=>Math.min(n,Math.max(0,Math.ceil((o.r0-t)/s))))])].sort((x,y)=>x-y);
  for(let z=0;z<cuts.length-1;z++){
   const l=cuts[z],d=cuts[z+1]-1-l,U=[],D=[];
   for(const {g,b,r0} of obs){
    const v=md(l*s+t-r0,A),p=Math.floor(v/s),j=v%s;
    U.push([g,b+v*B]);
    D.push([g+4*(R-p),b+(j+1)*B],[g+4*(R*(s-j)-p-1),b]);
   }
   C.push({d,l,t,U:prune(U),D:prune(D)});
  }
 }
 ok(C.length<=25*s,"source fixed fine cells",S,i,C.length);return C;
}
function fastRows(S0){
 const C=[0,1,2].map(i=>cellsFor(S0,i)),{s,B}=S0,up=s*B,LIM=3000000000000000;
 function evalRow(S,arr){
  let small=0,large=0n,H=0,rmax=-1;const a=S.a,down=-S.w,den=up-down;
  function put(n,x,y){const sig=(n%2===0?n/2*(x+y):n*((x+y)/2));if(small+sig>LIM){large+=BigInt(small);small=0;}small+=sig;}
  for(const {d,l,t,U,D} of arr){
   let u=Infinity,v=Infinity;for(let i=0;i<U.length;i+=2)u=Math.min(u,U[i]*a+U[i+1]);
   for(let i=0;i<D.length;i+=2)v=Math.min(v,D[i]*a+D[i+1]);
   const dd=v-u,p=(dd-md(dd,den))/den,z=Math.min(d,Math.max(-1,p)),v0=z+1;
   if(z>=0){const last=u+up*z;put(z+1,u,last);if(last>H){H=last;rmax=(l+z)*s+t;}}
   if(v0<=d){const first=v+down*v0,last=v+down*d;put(d-v0+1,first,last);if(first>H){H=first;rmax=(l+v0)*s+t;}}
  }
  return {SUM:large+BigInt(small),H,rmax};
 }
 return function(S){
  const X=C.map(i=>evalRow(S,i)),heads=X.map((q,i)=>[1,4,7][i]*S.a+8*q.H),H=Math.max(...heads),I=heads.indexOf(H),F=H-S.m,J=2n*BigInt(S.A),
  G=7n*BigInt(S.a)*BigInt(S.A)+2n*(2n*X[0].SUM+3n*X[1].SUM+3n*X[2].SUM)-BigInt(S.m-1)*BigInt(S.A);
  ok(G%J===0n&&Number.isSafeInteger(H),"fast original genus",S,H,G.toString());
  const g=G/J,W=4n*BigInt(F+1)-5n*g;return {F,g,W,H,I,r:X[I].rmax};
 };
}
function band(l,h,firstS=1,maxS=23,shape=false){
 let cases=0,prices=0,intervals=0,endpoints=0,small=null,loc=null,rzero=0;
 for(let R=l;R<=h;R+=6)for(let s=firstS;s<=(shape?Math.max(maxS,Math.floor((4160-14*R)/23)):maxS);s+=2){
  if((R-1)*s%8!==5)continue;
  const S=src(R,s,0),d=S.x,act=fastRows(S),mem=new Map();let local=0;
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

function auditPhysical(R,s,T){
 const S=src(R,s,T),a=fastRows(src(R,s,0))(S),b=score(S,true),D=graph(S);let H=0,G=0n;
 for(const q of D){H=Math.max(H,q);G+=BigInt(q);}
 const gm=2n*BigInt(S.m),nn=2n*G-BigInt(S.m-1)*BigInt(S.m);ok(nn%gm===0n,"raw genus",S);
 const g=nn/gm,tag=([1,4,7][a.I]*S.a+8*a.r*S.B)%S.m;
 ok(a.H===b.H&&a.g===b.g&&a.H===H&&a.g===g&&D[tag]===H&&direct(S,H)&&!direct(S,H-S.m),"literal physical summit and gap",S,a,b,H,g.toString());
 return {R,s,T,F:a.F,g:a.g.toString(),W:a.W.toString()};
}

const expected=[
 [4,4,7,193,false,24,2304,103,206,"212"],
 [10,52,1,23,true,162,123920,1291,2582,"3615"],
 [58,502,1,23,true,485,874844,4542,9084,"9945"],
 [508,1102,1,23,false,300,962400,2855,5710,"9857"],
 [1108,1702,1,23,false,300,1682400,3054,6108,"569265"],
 [1708,2302,1,23,false,300,2402400,3186,6372,"225838"],
 [2308,2902,1,23,false,300,3122400,3277,6554,"3158325"],
 [2908,3502,1,23,false,300,3842400,3357,6714,"4024799"],
 [3508,4102,1,23,false,300,4562400,3430,6860,"1416438"],
 [4108,4702,1,23,false,300,5282400,3467,6934,"4378107"],
 [4708,4852,1,23,false,75,1447668,874,1748,"13898645"]
];
const physical=[[814,1,268],[814,1,534],[166,1,0],[166,1,24],[508,7,0],[4852,7,92]].map(q=>auditPhysical(...q));
if(quick){const r4=band(4,4,7,193),pilot=band(508,568);ok(r4.prices===2304&&r4.intervals===103&&pilot.prices===72324&&pilot.intervals===300,"finite quick scope",r4,pilot);return {physical,r4,pilot};}
const rows=expected.map(([l,h,s,t,shape,...e])=>{
 const q=band(l,h,s,t,shape);ok([q.cases,q.prices,q.intervals,q.endpoints,q.min].join()===e.join(),"exact signed finite count",q,e);return q;
});
const tot=rows.reduce((v,q)=>[v[0]+q.cases,v[1]+q.prices,v[2]+q.intervals,v[3]+q.endpoints],[0,0,0,0]);
ok(tot.join(",")==="2846,24305536,29436,58872","exact finite aggregate",tot);
return {physical,rows,tot};
}
function priceAndWindingControls(){

const md=(x,m)=>(x%m+m)%m,ok=(b,...x)=>{if(!b)throw x};
function source(e,R,s,T){
 const A=R*s+e,B=8*A+1,u=(17*A+1)/2,n=e===1?4:2,J=(A+e*s)/4,x=(J-n)/3,Z=n*B+T*A,p=Z+x,h=Z+2*x,a=Z+3*x,b=5*a-8*x,w=4*a,m=8*A;
 ok((R+e)%3===0&&(R+e)*s%8===(e===1?3:5)&&x>=1&&Number.isInteger(x)&&T>=0&&T%2===0&&T<8*x&&a%2===1&&A%2===1&&J<u%A&&B<u&&u<p&&p<(n+x)*B&&h<(n+2*x)*B&&a<J*B&&a>8*A&&b>8*u&&2*u===B+9*A,"old and original",e,R,s,T);
 return {e,R,s,T,A,B,u,n,J,x,Z,p,h,a,b,w,m};
}
function os(S,i){
 const F=[[0,S.h,2*S.h],[0,S.h,S.p],[0,-S.x,S.p]][i];
 return F.flatMap((f,jb)=>[0,1].flatMap(j=>[0,1,2,3].map(k=>({c:f+j*S.u+k*S.a,jb,j,k}))));
}
function phase(S,i,r){
 const {A,s,R,a,w,B,e}=S,menu=os(S,i),t0=[1,4,7][i];
 let win=null,min=Infinity;
 for(const {c,jb,j,k} of menu){
  const v=md(r-c,A),p=Math.floor(v/s),t=v%s,X=[[v*B,0,v,0]];
  if(e===1){
   X.push([p*w+t*B,p,t,0],[(p+R*(s-t)+1)*w,p+R*(s-t)+1,0,s-t]);
  }else{
   if(t<s-1)X.push([(R-p)*w+(t+1)*B,R-p,t+1,1]);
   X.push([(R*(s-t)-p-1)*w,R*(s-t)-p-1,0,s-t]);
  }
  for(const [q,N,cB,z] of X)if(c+q<min){min=c+q;win={jb,ju:j,ca:md(t0-5*jb,8)+8*(k+4*N),cB,z};}
 }
 const Y=t0*a+8*min;
 ok(Y===win.jb*S.b+8*win.ju*S.u+win.ca*a+8*win.cB*B,"literal fact",S,i,r,win,Y);
 return {min,Y,win};
}
function exactRow(S,i){
 const {e,R,s,A,B,w}=S,orig=os(S,i).map(z=>z.c),rho=BigInt(R)*BigInt(w),Dp=BigInt(B)+rho;
 const cuts=[...new Set([0,A,...orig.flatMap(o=>Array.from({length:R+Number(e===1)},(_,p)=>md(o+p*s,A)))])].sort((a,b)=>a-b);
 let su=0n,H=-1,r0=-1;
 function line(c,d,l,h){return h<l?0n:BigInt(h-l+1)*(2n*c+d*BigInt(l+h))/2n;}
 for(let j=0;j+1<cuts.length;j++){
  const l=cuts[j],d=cuts[j+1]-l-1;let up=Infinity,dn=null;
  for(const o of orig){
   const v=md(l-o,A),p=Math.floor(v/s),t=v%s;ok(v+d<A&&Math.floor((v+d)/s)===p,"piece",S,v,d);
   let u0,d0;
   if(e===1){
    if(w>=s*B)u0=o+v*B;
    else{u0=o+p*w+t*B;d0=BigInt(o)+BigInt(p+R*(s-t)+1)*BigInt(w);}
   }else{
    u0=o+Math.min(v*B,(R-p)*w+(t+1)*B);d0=BigInt(o)+BigInt(R*(s-t)-p-1)*BigInt(w);
   }
   if(u0<up)up=u0;if(d0!==undefined&&(dn===null||d0<dn))dn=d0;
  }
  const al=BigInt(up),num=dn===null?null:dn-al;
  const j0=dn===null?d:Math.min(d,Number(num>=0n?num/Dp:(num-Dp+1n)/Dp)),j1=Math.max(j0+1,0);
  su+=line(al,BigInt(B),0,j0)+line(dn,-rho,j1,d);
  if(j0>=0&&up+B*j0>H){H=up+B*j0;r0=l+j0;}
  if(j1<=d){const y=Number(dn-rho*BigInt(j1));if(y>H){H=y;r0=l+j1;}}
 }
 return {su,H,r0};
}
function exact(S){
 const {A,m,a}=S,rs=[0,1,2].map(i=>exactRow(S,i)),Hs=rs.map((z,i)=>[1,4,7][i]*a+8*z.H),H=Math.max(...Hs),F=H-m,
 v=7n*BigInt(a)*BigInt(A)+2n*(2n*rs[0].su+3n*rs[1].su+3n*rs[2].su)-BigInt(m-1)*BigInt(A),den=2n*BigInt(A);
 ok(v%den===0n,"exact genus",S);
 const g=v/den,W=4n*BigInt(F+1)-5n*g;
 return {H,F,g,W,i:Hs.indexOf(H),r:rs[Hs.indexOf(H)].r0};
}
function allLower(e,R,{ss,last}){
 let total=0,intervals=0,calls=0,sN=0,split=0,wMin=null,tMin=null,actualAtMin=null;
 for(let s=ss;s<=last;s+=8){
  const x=source(e,R,s,0).x;
  const memo=new Map(),stack=[[0,4*x-1]];
  function get(j){if(!memo.has(j))memo.set(j,exact(source(e,R,s,2*j)));return memo.get(j);}
  let local=0;
  while(stack.length){
   const [l,h]=stack.pop(),L=get(l),H=get(h),lowest=4n*BigInt(L.F+1)-5n*H.g;
   if(lowest>0n){
    local+=h-l+1;intervals++;
    if(wMin===null||lowest<wMin){wMin=lowest;tMin=[s,2*l,2*h];actualAtMin=[L.W.toString(),H.W.toString()];}
   }else{
    ok(l<h,"source failure",e,R,s,2*l,lowest.toString());
    const mid=(l+h)>>1;stack.push([l,mid],[mid+1,h]);split++;
   }
  }
  ok(local===4*x,"coverage",e,R,s,local,x);total+=local;calls+=memo.size;sN++;
 }
 return {e,R,total,intervals,calls,sN,split,minLower:wMin.toString(),where:tMin,actualAtMin};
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
function ctrl(e,R,s,T){
 const S=source(e,R,s,T),Z=exact(S),p=phase(S,Z.i,Z.r),D=graph(S);
 let H=0,g=0n;for(const d of D){H=Math.max(H,d);g+=BigInt(d);}
 ok((2n*g-BigInt(S.m-1)*BigInt(S.m))%(2n*BigInt(S.m))===0n,"graph genus integer");
 g=(2n*g-BigInt(S.m-1)*BigInt(S.m))/(2n*BigInt(S.m));
 const rr=([1,4,7][Z.i]*S.a+8*Z.r*S.B)%S.m;
 ok(H===Z.H&&g===Z.g&&p.Y===H&&D[rr]===H&&direct(S,H)&&!direct(S,H-S.m),"original graph control",S,Z,p,H);
 return {e,R,s,T,F:Z.F,g:Z.g.toString(),W:Z.W.toString(),phase:Z.i,z:p.win.z};
}

const idealMenu=[[[0,0],[2,1],[4,2]],[[0,0],[2,1],[1,1]],[[0,0],[-1,0],[1,1]]];
function idealQ4(S,i,c){
 const {e,R,s,w,B}=S,unit=s*B,nu=(R+e)/3;let Q=Infinity;
 for(const [f,L] of idealMenu[i])for(let j=0;j<2;j++)for(let k=0;k<4;k++){
  const mu=nu*(3*k+6*j+f)-2*e*j,v=md(c-mu,4*R),p=Math.floor(v/4),t=v%4;
  Q=Math.min(Q,(L+k)*w+t*unit+4*(e===1?p*Math.min(w,unit):Math.min(p*unit,(R-p)*w)));
 }return Q;
}
function checkTransfer(e,R,s,T){
 const S=source(e,R,s,T),{B,w,u,x,m,A,a}=S,kap=e===1?15:7,den=16*kap*R,unit=s*B;
 const M=[0,1,2].map(i=>Array.from({length:4*R},(_,j)=>idealQ4(S,i,j)));
 const sum=M.reduce((s,v,i)=>s+[2,3,3][i]*v.reduce((a,b)=>a+b,0),0);
 const mNum=14*R*w+16*R*unit+sum;
 let N=null,I=-1,J=-1;
 for(let i=0;i<3;i++)for(let j=0;j<4*R;j++){
  const hn=M[i][j]+unit,Z=BigInt(den*[1,4,7][i])*BigInt(w)+128n*BigInt(kap*R-1)*BigInt(hn)-5n*BigInt(kap)*BigInt(mNum);
  if(N===null||Z>N){N=Z;I=i;J=j;}
 }
 const b0=BigInt(den)*BigInt(unit),varx=BigInt(den*R)*BigInt(Math.min(w,unit));
 ok(8n*N>=23n*b0+2n*varx,"enhanced ideal head score",S,N,I,J);
 const H4=M[I][J]+unit,dw=BigInt(R)*BigInt(w),nR=BigInt((J+1)*s-7)*dw-BigInt(H4),r=Number(nR/(4n*dw)); ok(nR>=0n&&r<A,"adaptive true probe range",S,I,J,r);
 const y=phase(S,I,r),z=exact(S),k=6,U=7;
 ok(BigInt(4*y.min-H4+4*k*B+8*x)*BigInt(R*w)+BigInt(H4)*BigInt(B)>=0n,"true physical probe lower",S,I,J,r,y,H4);
 ok(16n*BigInt(R)*z.g+8n*BigInt(R*(m-1))<=BigInt(mNum)+128n*BigInt(R*(U*B+u)),"true physical mean upper",S,z,mNum);
 ok(direct(S,y.Y)&&!direct(S,y.Y-m),"literal transfer gap",S,I,J,r,y);
 return {e,R,s,T,r,phase:I,probe:y.Y,win:y.win,idealNumerator:N.toString(),idealDenominator:den*unit,lambda:[w,unit],strongDeficit:(23n*b0+6n*varx-8n*N).toString(),actualF:z.F,actualG:z.g.toString(),W:z.W.toString()};
}
function foil(e,R,s,T,i,j){
 const S=source(e,R,s,T),r=Math.floor((j+1)*s/4)-1,y=phase(S,i,r),H4=idealQ4(S,i,j)+s*S.B,r0=(r*8*S.B+[1,4,7][i]*S.a)%S.m;
 const G=graph(S);ok(G[r0]===y.Y&&direct(S,y.Y)&&!direct(S,y.Y-S.m)&&H4-4*y.min>80*S.B&&y.win.z>=1,"literal unbuffered foil",S,i,j,r,y,H4);
 return {e,R,s,T,i,j,r,Y:y.Y,reduced:y.min,idealHeadNumerator:H4,denominator:4,win:y.win};
}
function winding(e,R,s,L){
 const S=source(e,R,s,0),r=e===1?S.A-L:s-L,y=phase(S,0,r);
 ok(y.Y===(1+32*(R*L-Number(e===-1)))*S.a&&y.win.z===(e===1?L-1:L)&&direct(S,y.Y)&&!direct(S,y.Y-S.m),"literal old high winding",S,y);
 return {e,R,s,L,r,Y:y.Y,win:y.win};
}

function moderate(R,s,T){
 const S=source(-1,R,s,T),{A,B,a,w,x,m,u}=S,al=s*B,be=w,C=R/12,D=s/4,V=D*B,mi=Math.min(al,be),sum=al+be,Om=C*al*be/sum,theta=Math.max(al,be)/sum,active=V<C*mi,
 H=active?Om+(1+theta)*V:2*Om+V,mean=active?Om/2+V-V*V/(2*C*sum):H/2;
 ok(s>=25&&R>=4852&&be<=8*al,"refined moderate scope",S,be,al);
 const peak=active?(al>=be?(be*C+V)/sum:C+(be*C-V)/sum):2*be*C/sum;
 const q=md(al<=be?Math.floor(peak)-3:Math.ceil(peak)+3,R),bt=2+Math.ceil(H/(R*be)),t=s<33?Math.floor(D-11/4):Math.floor(D)-bt,r=q*s+t;
 const Q=phase(S,2,r),z=exact(S);
 ok(Q.min>=H-8*mi-7*B-V/24-x-1e-3&&Number(z.g)+(m-1)/2<=3.5*a+8*(mean+52*mi+7*B)+1e-3,"true moderate transferred bounds",S,Q,z,H,mean);
 ok(direct(S,Q.Y)&&!direct(S,Q.Y-m),"moderate literal source and gap",S,r,Q);
 return {R,s,T,r,Y:Q.Y,W:z.W.toString(),lambda:[be,al],minimum:Q.min};
}
function heavy(R,s,T0){
 const ref=source(-1,R,s,0),T=T0==="max"?8*ref.x-2:T0,S=source(-1,R,s,T),{A,B,w,a,x,u,m}=S,E=Math.ceil(13*s/12+3),D=B*A/12,lam=a/D,H=D*(1+Math.min(2*lam,lam+1)),g=Math.ceil(s*H/w);
 ok(w>=8*s*B&&A/12>2*E+g+s&&lam<=2&&R>=328&&s>=25,"heavy literal scope",R,s,T);
 const z=exact(S),hi=Math.floor(5*A/12)-E-g,r=hi-md(hi-Math.floor(s/8),s),qo=phase(S,2,r);
 for(const {c} of os(S,2)){
  const v=md(r-c,A),p=Math.floor(v/s),t=v%s,first=(R-p)*w+(t+1)*B,last=(R*(s-t)-p-1)*w;
  ok(first>=H&&last>=H&&A-v>=g&&s-t>=2,"both actual barriers",R,s,T,r,v,p,t,g,first,last,H);
 }
 ok(qo.min>=H-(2*E+g+s)*B-2*x-1e-3&&direct(S,qo.Y)&&!direct(S,qo.Y-m),"heavy literal head/gap",R,s,T,r,qo,H);
 const bound=2*A*B/3-(144*E+32*s+72)*B-64*x-40*u-12*A+1.5;
 ok(Number(z.W)>bound&&bound>0,"heavy proven bound",R,s,T,z.W,bound);
 return {R,s,T,E,r,Y:qo.Y,W:z.W.toString(),lambda:[w,s*B]};
}
const Q=[
 [-1,526,25,0],[-1,526,25,32],[-1,526,25,34],[-1,508,39,60],[-1,508,39,62],[-1,508,247,476],[-1,508,247,478]
].map(a=>checkTransfer(...a));
const aggressive=Q.filter(z=>z.R===508&&BigInt(z.strongDeficit)>0n);
ok(aggressive.length>0,"actual price foil to three-quarter-enhancement",Q);
const independent=ctrl(-1,508,39,60);
ok(Q[3].W===independent.W&&Q[3].actualF===independent.F&&Q[3].actualG===independent.g,"original source three-quarter foil independently replayed",Q[3],independent);
const M=[[4870,25,0],[4870,25,32],[4870,25,34],[4870,25,382]].map(a=>moderate(...a));
const H=[[334,25,384],[334,25,"max"],[4870,25,384],[4870,25,"max"]].map(a=>heavy(...a));
function corrections(){
 const S=source(-1,526,25,0),{A,J,x}=S,loRaw=x+2+(A+1)/2+2*J,hiRaw=3*J;
 const te=[[0,loRaw,3,-11],[hiRaw,hiRaw,-3,3]];
 return te.map(([r,raw,c,d4])=>{const v=md(r-raw,A),U=(v-r+raw)/A;
  ok(-4*U-c===d4,"actual correlated sharp endpoints",S,r,raw,c,v,U,d4);
  return {r,raw,c,v,U,d4};});
}
return {Q,aggressive,M,H,corrections:corrections(),foils:[foil(1,8,1123,0,0,3),foil(-1,10,245,0,0,35)],winding:[winding(1,2,14041,100),winding(-1,4,14999,100)]};
}
function largeAspectNoFineControls(){

const md=(x,m)=>(x%m+m)%m,ok=(b,...x)=>{if(!b)throw x};
function src(R,s,T){
 const A=R*s-1,J=(A-s)/4,x=(J-2)/3,B=8*A+1,u=(17*A+1)/2,Z=2*B+T*A,p=Z+x,h=Z+2*x,a=Z+3*x,b=5*a-8*x,w=4*a,m=8*A;
 ok(R%6===4&&(R-1)*s%8===5&&Number.isInteger(x)&&x>=1&&Number.isSafeInteger(w)&&T>=0&&T%2===0&&T<8*x&&a%2===1&&J<u%A&&B<u&&u<p&&p<(2+x)*B&&h<(2+2*x)*B&&a<J*B&&a>8*A&&b>8*u&&2*u===B+9*A,"source",R,s,T);
 return {R,s,T,A,J,x,B,u,Z,p,h,a,b,w,m};
}
const FS=(S,i)=>[[0,S.h,2*S.h],[0,S.h,S.p],[0,-S.x,S.p]][i];
function menu(S,i){const {u,a,A}=S;return FS(S,i).flatMap(f=>[0,1].flatMap(j=>[0,1,2,3].map(k=>{let C=f+j*u+k*a;return {C,r0:md(C,A)};})));}
function opt(S,r,i){
 const {A,s,R,B,w}=S;let y=Infinity;
 for(const {C,r0} of menu(S,i)){
  const v=md(r-r0,A),p=Math.floor(v/s),t=v%s;
  y=Math.min(y,C+v*B,C+(R-p)*w+(t+1)*B,C+(R*(s-t)-p-1)*w);
 }return y;
}
function row(S,i){
 const {A,R,s,B,w}=S,all=menu(S,i),a=s*B,d=-w;let SUM=0n,H=0,rmax=-1,n=0;
 for(let t=0;t<s;t++){
  const qn=R-Number(t===s-1);
  const cuts=[...new Set([0,qn,...all.map(o=>Math.min(qn,Math.max(0,Math.ceil((o.r0-t)/s))))])].sort((x,y)=>x-y);
  for(let z=0;z<cuts.length-1;z++){
   const l=cuts[z],r=cuts[z+1]-1;let U=Infinity,D=Infinity;
   for(const {C,r0} of all){
    const v=md(l*s+t-r0,A),p=Math.floor(v/s),b=v%s;
    U=Math.min(U,C+v*B);D=Math.min(D,C+(R-p)*w+(b+1)*B,C+(R*(s-b)-p-1)*w);
   }
   const w0=D-U,p0=(w0-md(w0,a-d))/(a-d),stop=Math.min(r-l,Math.max(-1,p0)),go=stop+1;
   if(stop>=0){SUM+=BigInt(stop+1)*(2n*BigInt(U)+BigInt(a)*BigInt(stop))/2n;const y=U+a*stop;if(y>H){H=y;rmax=(l+stop)*s+t;}}
   if(go<=r-l){SUM+=BigInt(r-l-go+1)*(2n*BigInt(D)+BigInt(d)*BigInt(go+r-l))/2n;const y=D+d*go;if(y>H){H=y;rmax=(l+go)*s+t;}}
   n++;
  }
 }
 ok(n<=25*s&&Number.isSafeInteger(H)&&rmax>=0,"phase range",S,i,n,rmax,H);
 return {SUM,H,rmax,cells:n};
}
function score(S,truth=false){
 const X=[0,1,2].map(i=>row(S,i)),heads=X.map((q,i)=>[1,4,7][i]*S.a+8*q.H),H=Math.max(...heads),I=heads.indexOf(H),r=X[I].rmax,F=H-S.m,J=2n*BigInt(S.A),G=7n*BigInt(S.a)*BigInt(S.A)+2n*(2n*X[0].SUM+3n*X[1].SUM+3n*X[2].SUM)-BigInt(S.m-1)*BigInt(S.A);
 ok(G%J===0n&&Number.isSafeInteger(H),"original genus",S,H,G.toString());
 const g=G/J,W=4n*BigInt(F+1)-5n*g;
 if(truth){for(let i=0;i<3;i++){
   let h=-Infinity,s=0n;for(let r0=0;r0<S.A;r0++){const z=opt(S,r0,i);h=Math.max(h,z);s+=BigInt(z);}
   ok(X[i].SUM===s&&X[i].H===h,"direct original phase weight",S,i,h,s.toString(),X[i]);
 }}
 return {F,g,W,H,I,r};
}

const alphabet=[[[0,0],[1,1],[2,2]],[[0,0],[1,1],[1,2]],[[0,0],[0,1],[1,2]]];
function cellsFor(S,i){
 const {A,R,s,B,u,a,x}=S,C=[];
 const obs=alphabet[i].flatMap(([L,X])=>[0,1].flatMap(j=>[0,1,2,3].map(k=>{
  const g=L+k,b=j*u-X*x;return {g,b,r0:md(g*a+b,A)};
 })));
 function prune(a){a.sort((x,y)=>x[0]-y[0]||x[1]-y[1]);const p=[];let b=Infinity;
  for(const [k,d] of a)if(d<b){b=d;p.push(k,d);}
  return p;
 }
 for(let t=0;t<s;t++){
  const n=R-Number(t===s-1),cuts=[...new Set([0,n,...obs.map(o=>Math.min(n,Math.max(0,Math.ceil((o.r0-t)/s))))])].sort((x,y)=>x-y);
  for(let z=0;z<cuts.length-1;z++){
   const l=cuts[z],d=cuts[z+1]-1-l,U=[],D=[];
   for(const {g,b,r0} of obs){
    const v=md(l*s+t-r0,A),p=Math.floor(v/s),j=v%s;
    U.push([g,b+v*B]);
    D.push([g+4*(R-p),b+(j+1)*B],[g+4*(R*(s-j)-p-1),b]);
   }
   C.push({d,l,t,U:prune(U),D:prune(D)});
  }
 }
 ok(C.length<=25*s,"source fixed fine cells",S,i,C.length);return C;
}
function fastRows(S0){
 const C=[0,1,2].map(i=>cellsFor(S0,i)),{s,B}=S0,up=s*B,LIM=3000000000000000;
 function evalRow(S,arr){
  let small=0,large=0n,H=0,rmax=-1;const a=S.a,down=-S.w,den=up-down;
  function put(n,x,y){const sig=(n%2===0?n/2*(x+y):n*((x+y)/2));if(small+sig>LIM){large+=BigInt(small);small=0;}small+=sig;}
  for(const {d,l,t,U,D} of arr){
   let u=Infinity,v=Infinity;for(let i=0;i<U.length;i+=2)u=Math.min(u,U[i]*a+U[i+1]);
   for(let i=0;i<D.length;i+=2)v=Math.min(v,D[i]*a+D[i+1]);
   const dd=v-u,p=(dd-md(dd,den))/den,z=Math.min(d,Math.max(-1,p)),v0=z+1;
   if(z>=0){const last=u+up*z;put(z+1,u,last);if(last>H){H=last;rmax=(l+z)*s+t;}}
   if(v0<=d){const first=v+down*v0,last=v+down*d;put(d-v0+1,first,last);if(first>H){H=first;rmax=(l+v0)*s+t;}}
  }
  return {SUM:large+BigInt(small),H,rmax};
 }
 return function(S){
  const X=C.map(i=>evalRow(S,i)),heads=X.map((q,i)=>[1,4,7][i]*S.a+8*q.H),H=Math.max(...heads),I=heads.indexOf(H),F=H-S.m,J=2n*BigInt(S.A),
  G=7n*BigInt(S.a)*BigInt(S.A)+2n*(2n*X[0].SUM+3n*X[1].SUM+3n*X[2].SUM)-BigInt(S.m-1)*BigInt(S.A);
  ok(G%J===0n&&Number.isSafeInteger(H),"fast original genus",S,H,G.toString());
  const g=G/J,W=4n*BigInt(F+1)-5n*g;return {F,g,W,H,I,r:X[I].rmax};
 };
}
function band(l,h,firstS=1,maxS=23){
 let cases=0,prices=0,intervals=0,endpoints=0,small=null,loc=null,rzero=0;
 for(let R=l;R<=h;R+=6)for(let s=firstS;s<=maxS;s+=2){
  if((R-1)*s%8!==5)continue;
  const S=src(R,s,0),d=S.x,act=fastRows(S),mem=new Map();let local=0;
  function calc(t){if(!mem.has(t))mem.set(t,act(src(R,s,2*t)));return mem.get(t);}
  const todo=[[0,4*d-1]];
  while(todo.length){
   const [i,j]=todo.pop(),L=calc(i),H=calc(j),b=4n*BigInt(L.F+1)-5n*H.g;
   if(b>0n){local+=j-i+1;intervals++;if(small===null||b<small){small=b;loc=[R,s,2*i,2*j];}}
   else{ok(i<j,"actual unresolved singleton",R,s,2*i,b.toString(),L);const d=(i+j)>>1;todo.push([i,d],[d+1,j]);}
  }
  ok(local===4*d,"complete actual pricing",R,s,d,local);prices+=local;cases++;endpoints+=mem.size;
 }
 return {l,h,firstS,maxS,cases,prices,intervals,endpoints,min:small.toString(),loc};
}

function direct(S,y){
 if(y<0)return false;
 for(let j=0;j*S.b<=y;j++){
  const t=y-j*S.b;let i=0;while(md(t-i*S.a,8))i++;
  for(;i*S.a<=t;i+=8){const e=(t-i*S.a)/8;if(e>=md(e,S.A)*S.B||e>=S.u+md(e-S.u,S.A)*S.B)return true;}
 }
 return false;
}
function sourceCheck(S,r,p){
 const Y=[1,4,7][p]*S.a+8*opt(S,r,p);
 ok(direct(S,Y)&&!direct(S,Y-S.m),"true chosen head and gap",S,r,p,Y);
 const x=score(S,true),y=fastRows(src(S.R,S.s,0))(S);
 ok(x.F===y.F&&x.g===y.g&&x.W===y.W,"literal full source phases",S,x,y);
 return {R:S.R,s:S.s,T:S.T,r,Y,F:x.F,g:x.g.toString(),W:x.W.toString()};
}
function moderate(R,s,T){
 const S=src(R,s,T),{A,B,w,a,x,m}=S,al=s*B,be=w,C=R/12,mi=Math.min(al,be),hc=C*al*be/(al+be),op=be*C/(al+be),q=al<=be?Math.floor(op)-4:Math.ceil(op)+4,r=q*s;
 ok(al/mi<=3&&be/mi<=8&&R>=4852&&s<=23,"literal moderate scope",S,al,be);
 const y=opt(S,r,2);
 ok(y>=hc-9*mi-be-x-1e-4,"actual coarse-only lower",S,q,r,y,hc);
 const U=3.5*a+8*(hc/2+24*mi+al+1.5*be),Z=sourceCheck(S,r,2);
 ok(Number(Z.g)+(m-1)/2<=U+1e-4,"actual coarse-only upper",S,Z,U);
 return Z;
}
function heavy(R,s,T){
 const S=src(R,s,T),{A,B,w,a,x,m}=S,E=Math.ceil(13*s/12+3),D=A*B/12,la=a/D,H=D*(1+Math.min(2*la,la+1)),g=Math.ceil(s*(H/w+1)),
  r=Math.floor(5*A/12)-E-g;
 ok(R>=4852&&w>=8*s*B&&A/12>2*E+g+1&&la<2,"literal heavy scope",S,la,g,E);
 let min=Infinity,last=0;
 for(const {r0} of menu(S,2)){
  const v=md(r-r0,A),p=Math.floor(v/s),t=v%s,first=(R-p)*w+B*(t+1),seam=(R*(s-t)-p-1)*w;
  ok(v<=A-g&&first>=H&&seam>=H,"exact second and later actual price barriers",S,r,v,p,t,first,seam,H);
  min=Math.min(min,first,seam);last+=Number(t===s-1);
 }
 ok(opt(S,r,2)>=H-(2*E+g+1)*B-2*x-1e-4,"heavy coarse-only anchor transfer",S,r,g,E,H);
 return {...sourceCheck(S,r,2),actualLastFineStarts:last,requiredFineClearance:null};
}
const out={moderate:[[4864,3,0],[4864,3,30],[4852,7,0],[4852,7,92]].map(q=>moderate(...q)),
 heavy:[[4870,1,0],[4870,1,3000],[4864,3,32],[4852,7,96]].map(q=>heavy(...q))};
return out;

}
function main(mode,emit){
  if(!["--full","--ideal","--finite","--controls","--quick"].includes(mode))throw new Error("Unknown mode: "+mode);
  if(mode==="--full"||mode==="--ideal"||mode==="--quick")emit({ideal:idealRun(mode==="--quick")});
  if(mode==="--full"||mode==="--finite"||mode==="--quick")emit({finite:exactOriginalRun(mode==="--quick")});
  if(mode==="--full"||mode==="--controls"||mode==="--quick"){
    emit({priceAndWinding:priceAndWindingControls()});
    emit({largeAspectNoFine:largeAspectNoFineControls()});
  }
}
if (typeof module!=="undefined") module.exports={main,idealRun,exactOriginalRun,priceAndWindingControls,largeAspectNoFineControls};
if (typeof require!=="undefined"&&typeof module!=="undefined"&&require.main===module) main(process.argv[2]||"--full",x=>console.log(JSON.stringify(x)));
