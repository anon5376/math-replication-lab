"use strict";
// Offline verifier for The Positive Signed Aspect Construction.
// Run: node positive-signed-master.js [--full|--ideal|--finite|--controls|--quick]
function idealRun(quick){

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
 const {events,strips,activePieces}=compile(R,pure),kap=15,den=16*kap*R,target=(R===2?43/16:23/8)*den,extra=R===2?0:R*den/4,act=[];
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
ok(r2[0].events+r2[1].events===3,"R=2 ideal seam",r2);
const list=quick?[8,740,1634]:Array.from({length:272},(_,i)=>8+6*i),end=[];
let p=0,ev=0,checks=0;
for(const R of list)for(const pure of [false,true]){
 const u=certificate(R,pure,[8,740,1634].includes(R));p+=u.activePieces;ev+=u.events;checks+=u.checks;if(u.checks)end.push(u);
}
ok(ev===6*list.length&&checks===18&&(quick||p===165912),"positive enhanced ideal scope",list.length,ev,p,checks);
return {aspects:1+list.length,pricePieces:ev+3,extraCheckedPoints:checks+3,localPieces:p+50,r2,end};
}
function finiteRun(quick){

const md=(x,m)=>(x%m+m)%m,ok=(b,...x)=>{if(!b)throw x};
function src(R,s,T){
 const A=R*s+1,J=(A+s)/4,x=(J-4)/3,B=8*A+1,u=(17*A+1)/2,Z=4*B+T*A,p=Z+x,h=Z+2*x,a=Z+3*x,b=5*a-8*x,w=4*a,m=8*A;
 ok(R%6===2&&(R+1)*s%8===3&&Number.isInteger(x)&&x>=1&&Number.isSafeInteger(w)&&T>=0&&T%2===0&&T<8*x&&a%2===1&&J<u%A&&B<u&&u<p&&p<(4+x)*B&&h<(4+2*x)*B&&a<J*B&&a>8*A&&b>8*u&&2*u===B+9*A,"source",R,s,T);
 return {R,s,T,A,J,x,B,u,Z,p,h,a,b,w,m};
}
const FS=(S,i)=>[[0,S.h,2*S.h],[0,S.h,S.p],[0,-S.x,S.p]][i];
function menu(S,i){const {u,a,A}=S;return FS(S,i).flatMap(f=>[0,1].flatMap(j=>[0,1,2,3].map(k=>{let C=f+j*u+k*a;return {C,r0:md(C,A)};})));}

function opt(S,r,i){
 const {A,s,R,B,w}=S;let y=Infinity;
 for(const {C,r0} of menu(S,i)){
  const v=md(r-r0,A),p=Math.floor(v/s),t=v%s;
  y=Math.min(y,C+(w>=s*B?v*B:Math.min(p*w+t*B,(p+R*(s-t)+1)*w)));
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
  const n=R+Number(t===0),cuts=[...new Set([0,n,...obs.map(o=>Math.min(n,Math.max(0,Math.ceil((o.r0-t)/s))))])].sort((x,y)=>x-y);
  for(let z=0;z<cuts.length-1;z++){
   const l=cuts[z],r=cuts[z+1]-1,P=[],G=[];
   for(const {g,b,r0} of obs){
    const v=md(l*s+t-r0,A),p=Math.floor(v/s),j=v%s;
    P.push([g,b+v*B]);
    G.push([g+4*p,b+j*B],[g+4*(p+R*(s-j)+1),b]);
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
   let small=0,H=0,rmax=-1;for(const {d,r,t,P,G} of arr){
    const set=heavy?P:G;let u=Infinity;
    for(let i=0;i<set.length;i+=2)u=Math.min(u,set[i]*S.a+set[i+1]);
    const end=u+d*up;
    small+=(d%2===1?(d+1)/2*(u+end):(d+1)*((u+end)/2));
    if(end>H){H=end;rmax=r*s+t;}
   }
   ok(Number.isSafeInteger(small)&&Number.isSafeInteger(H),"positive exact source sum",S,H,small);
   return {SUM:small,H,rmax};
  });
  const hs=X.map((q,i)=>[1,4,7][i]*S.a+8*q.H),H=Math.max(...hs),I=hs.indexOf(H),F=H-S.m,den=2n*BigInt(S.A);
  const G=7n*BigInt(S.a)*BigInt(S.A)+2n*(2n*BigInt(X[0].SUM)+3n*BigInt(X[1].SUM)+3n*BigInt(X[2].SUM))-BigInt(S.m-1)*BigInt(S.A);
  ok(G%den===0n&&Number.isSafeInteger(H),"actual genus",S,H,G.toString(),den.toString());
  const g=G/den,W=4n*BigInt(F+1)-5n*g;return {F,g,W,H,I,r:X[I].rmax};
 };
}
function band(l,h,firstS=1,maxS=27,shape=false){
 let cases=0,prices=0,intervals=0,endpoints=0,small=null,loc=null,rzero=0;
 for(let R=l;R<=h;R+=6)for(let s=firstS;s<=(shape?Math.max(maxS,Math.floor((4160-30*R)/23)):maxS);s+=2){
  if((R+1)*s%8!==3)continue;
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

const r2=band(2,2,9,321,false);
ok([r2.cases,r2.prices,r2.intervals,r2.endpoints,r2.min].join()==="40,6400,115,230,4467","R=2 original seam",r2);
if(quick){
 const u=band(8,50,1,27,true);
 ok([u.cases,u.prices,u.intervals].join()==="143,91892,1009","quick finite control",u);
 return {r2,u};
}
const expect=[
 [8,302,346,290104,2342,"4046"],
 [308,602,175,371212,1030,"1926"],
 [608,902,175,616588,1052,"255535"],
 [908,1202,175,861012,1050,"52904"],
 [1208,1502,175,1106788,1075,"8290"],
 [1508,1634,77,563900,471,"7634526"]
];
const rows=expect.map(([l,h,n,prices,intervals,min])=>{
 const q=band(l,h,1,27,true);
 ok(q.cases===n&&q.prices===prices&&q.intervals===intervals&&q.endpoints===2*intervals&&q.min===min,"positive finite exact row",q);return q;
});
const tot=[r2,...rows].reduce((z,q)=>[z[0]+q.cases,z[1]+q.prices,z[2]+q.intervals,z[3]+q.endpoints],[0,0,0,0]);
ok(tot.join()==="1163,3816004,7135,14270","complete finite original aggregate",tot);
return {r2,rows,tot};
}
function physicalControls(){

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
 const H4=M[I][J]+unit,dw=BigInt(R)*BigInt(w),nR=BigInt((J+1)*s-3)*dw-BigInt(H4),r=Number(nR/(4n*dw)); ok(nR>=0n&&r<A,"adaptive true probe range",S,I,J,r);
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
 const S=source(1,R,s,T),{A,B,w,a,u,x,m}=S,h=R*w/12,q=Math.floor(R/12)-3,r=q*s,y=phase(S,2,r),z=exact(S);
 ok(R>=1634&&s<=403&&w<=s*B&&w>16*B,"positive actual moderate scope",S);
 ok(y.min>=h-7*w-x-1e-3&&Number(z.g)+(m-1)/2<=3.5*a+8*(h/2+10*w+s*B)+1e-2,"positive coarse-only transfer",S,y,z,h);
 ok(direct(S,y.Y)&&!direct(S,y.Y-m),"positive coarse-only literal head and gap",S,r,y);
 return {R,s,T,r,Y:y.Y,F:z.F,g:z.g.toString(),W:z.W.toString(),price:[w,s*B]};
}
function heavy(R,s,T0){
 const base=source(1,R,s,0),T=T0==="max"?8*base.x-2:T0,S=source(1,R,s,T),{A,B,w,a,u,x,m}=S,E=Math.ceil(13*s/12+7),D=A*B/12,la=a/D,H=D*(1+Math.min(2*la,la+1)),r=Math.floor(5*A/12)-E-1,y=phase(S,2,r),z=exact(S);
 ok(R>=1634&&w>=s*B&&la<2&&A/12>2*E+2,"positive actual heavy domain",S);
 ok(y.min>=H-(2*E+2)*B-2*x-1e-3&&Number(z.g)+(m-1)/2<=D*(4+12.5*la)+8*((2*E+1)*B+u)+1e-3,"true positive heavy transfer",S,y,z,H);
 ok(direct(S,y.Y)&&!direct(S,y.Y-m),"positive exact heavy original head and gap",S,r,y);
 return {R,s,T,r,Y:y.Y,F:z.F,g:z.g.toString(),W:z.W.toString(),price:[w,s*B]};
}
function corrections(){
 const S=source(1,134,29,0),{A,J,x}=S,o=4*x+8+(A+1)/2;
 return [[o,o,16,-16],[0,J,1,3]].map(([r,raw,c,z])=>{const v=md(r-raw,A),U=(v-r+raw)/A;ok(4*U-c===z,"positive true support endpoints",S,r,raw,c,v,U,z);return {r,raw,c,v,U,d4:z};});
}
function foil(e,R,s,T,i,j){
 const S=source(e,R,s,T),r=Math.floor((j+1)*s/4)-1,y=phase(S,i,r),H4=idealQ4(S,i,j)+s*S.B,r0=(r*8*S.B+[1,4,7][i]*S.a)%S.m;
 const G=graph(S);ok(G[r0]===y.Y&&direct(S,y.Y)&&!direct(S,y.Y-S.m)&&H4-4*y.min>80*S.B&&y.win.z>=1,"literal unbuffered foil",S,i,j,r,y,H4);
 return {e,R,s,T,i,j,r,Y:y.Y,reduced:y.min,idealHeadNumerator:H4,denominator:4,win:y.win};
}
const Q=[[134,29,0],[134,29,24],[134,29,26],[134,29,1000],[740,47,0]].map(q=>checkTransfer(1,...q)),
 M=[[1634,17,0],[1634,401,0],[1640,403,772]].map(q=>moderate(...q)),
 H=[[1634,1,0],[1634,1,"max"],[1640,403,774]].map(q=>heavy(...q));
const finite=[[8,3,0],[20,23,0],[20,23,38],[158,5,260],[158,5,518],[1634,1,0]].map(x=>ctrl(1,...x));
return {Q,M,H,finite,corrections:corrections(),foil:foil(1,8,1123,0,0,3)};
}
function joinedLargeSControls(){

const bad=(x,...p)=>{if(!x)throw p},mod=(x,m)=>(x%m+m)%m;
const fdiv=(x,d)=>Number((BigInt(x)-BigInt(mod(x,d)))/BigInt(d));
const sum=(f,l,r)=>r<l?0n:BigInt(r-l+1)*(2n*BigInt(f[0])+BigInt(f[1])*BigInt(l+r))/2n;
function source(s,R=2,T=0){
 const A=R*s+1,B=8*A+1,u=(17*A+1)/2,J=(A+s)/4,x=(J-4)/3,Z=4*B+T*A,p=Z+x,h=Z+2*x,a=Z+3*x,b=5*a-8*x,m=8*A,w=4*a;
 bad(R>=2&&R%6===2&&(R+1)*s%8===3&&x>=1&&Number.isInteger(x)&&a%2===1&&T>=0&&T%2===0&&T<8*x&&B<u&&u<p&&p<(x+4)*B&&h<(2*x+4)*B&&a<J*B&&b>8*u&&a>8*A&&u< (u%A)*B&&2*u===B+9*A&&J<u%A,"physical family",s,R);
 return {R,s,T,A,B,u,x,Z,p,h,a,b,m,w};
}
function cells(F,offsets){
 const {R,s,A,B,u,a,w}=F,rho=R*w,starts=offsets.flatMap(f=>[0,1].flatMap(i=>[0,1,2,3].map(k=>f+i*u+k*a)));
 const cuts=[...new Set([0,A,...starts.flatMap(o=>Array.from({length:R+1},(_,p)=>mod(o+p*s,A)))])].sort((a,b)=>a-b);
 let total=0n,head=-Infinity,r0=-1,n=0;
 for(let j=0;j+1<cuts.length;j++){
  const l=cuts[j],r=cuts[j+1]-1,d=r-l;
  let up=Infinity,dn=Infinity;
  for(const o of starts){
   const v=mod(l-o,A),p=Math.floor(v/s),t=v% s;
   bad(v+d<A&&Math.floor((v+d)/s)===p,"cell seam",F.s,l,r,o,p,v);
   if(w>=s*B)up=Math.min(up,o+v*B);
   else{up=Math.min(up,o+p*w+t*B);dn=Math.min(dn,o+(p+R*(s-t)+1)*w);}
  }
  const j0=Number.isFinite(dn)?Math.min(d,fdiv(dn-up,B+rho)):d;
  total+=sum([up,B],0,j0)+sum([dn,-rho],Math.max(j0+1,0),d);
  if(j0>=0){const y=up+B*j0;if(y>head){head=y;r0=l+j0;}n++;}
  if(j0<d){const j1=Math.max(0,j0+1),y=dn-rho*j1;if(y>head){head=y;r0=l+j1;}n++;}
 }
 bad(cuts.length<=24*(R+1)+2&&n<=2*(24*(R+1)+1),"cell count and exact totals",F.s,n,total);
 return {total,head,r0,cuts:cuts.length-1,n};
}
function certificate(s,R=2,T=0){
 const F=source(s,R,T),{A,B,u,p,h,a,b,m}=F,tt=[1,4,7],men=[[0,h,2*h],[0,h,p],[0,-F.x,p]],cs=men.map(offs=>cells(F,offs));
 const physical=cs.map((obj,i)=>tt[i]*a+8*obj.head),M=Math.max(...physical),g0=2n*cs[0].total+3n*cs[1].total+3n*cs[2].total;
 const FF=M-m,gn=BigInt(7*a)*BigInt(A)+2n*g0-BigInt(m-1)*BigInt(A),g=gn/BigInt(2*A),W=4n*BigInt(FF+1)-5n*g;
 bad(gn%BigInt(2*A)===0n,"integer genus",s,gn);
 
 return {s,R,A,F:FF,g:g.toString(),W:W.toString(),cs:cs.map(c=>({...c,total:c.total.toString()})),phase:tt[physical.indexOf(M)],head:M};
}

function actual(S,r,i){
 const {A,R,s,B,w,u,a,h,p,x}=S,os=[[0,h,2*h],[0,h,p],[0,-x,p]][i];let low=Infinity;
 for(const f of os)for(let j=0;j<2;j++)for(let k=0;k<4;k++){
  const C=f+j*u+k*a,v=mod(r-C,A),p0=Math.floor(v/s),t=v%s;
  low=Math.min(low,C+(w>=s*B?v*B:Math.min(p0*w+t*B,(p0+R*(s-t)+1)*w)));
 }return low;
}
function direct(S,y){
 const {a,b,A,B,u}=S;if(y<0)return false;
 for(let j=0;j*b<=y;j++){const v=y-j*b;let k=mod(v,8);while(mod(v-k*a,8))k=(k+1)%8;
  for(;k*a<=v;k+=8){const e=(v-k*a)/8;if(e>=mod(e,A)*B||e>=u+mod(e-u,A)*B)return true;}
 }return false;
}
function go(s,R,T){
 const S=source(s,R,T),{A,B,a,w,x,m,u}=S,o=Math.min(w,s*B),C=R/12,D=s/4,U=C*o,V=D*B,H=U+V+Math.min(U,V),z=certificate(s,R,T);
 for(const row of z.cs)bad(Number(row.total)/A<=H/2+9*o+14*B+5*a+u+1e-4,"product mean",s,R,T,row);
 let probe=null,Wlower=null;
 if(R>=108&&s>=72&&w<=2*s*B){
  const q=Math.floor(C)-4,b0=w<s*B?7+Math.ceil(H/(R*w)):7,t=Math.floor(2*D)-b0,r=q*s+t;
  probe=7*a+8*actual(S,r,2);const E=8*o+16*B+V/24+x;
  Wlower=10.5*a+12*H-32*E-40*(12*o+14*B)-12*A+1.5;
  bad((probe-7*a)/8>=H-E-1e-4&&Number(z.W)>=Wlower&&direct(S,probe)&&!direct(S,probe-m),"literal Q probe",s,R,T,probe,Wlower,z);
 }
 return {s,R,T,sign:Math.sign(w-s*B),probe,Wlower,F:z.F,g:z.g,W:z.W};
}
const z=[[313,2,0],[313,2,592],[313,2,594],[405,110,0],[405,110,778],[415,740,0],[415,740,796],[415,740,798],[415,740,1200],[79,1100,0]].map(q=>go(...q));
const S=source(14041,2,0),r=S.A-100,y=(1+32*200)*S.a;bad(y===S.a+8*actual(S,r,0)&&direct(S,y)&&!direct(S,y-S.m),"99 literal original",y);
return {z,positive99:y};

}
function main(mode,emit){
 if(!["--full","--ideal","--finite","--controls","--quick"].includes(mode))throw new Error("Unknown mode: "+mode);
 if(mode==="--full"||mode==="--ideal"||mode==="--quick")emit({ideal:idealRun(mode==="--quick")});
 if(mode==="--full"||mode==="--finite"||mode==="--quick")emit({finite:finiteRun(mode==="--quick")});
 if(mode==="--full"||mode==="--controls"||mode==="--quick"){
  emit({physical:physicalControls()});
  emit({joinedLargeS:joinedLargeSControls()});
 }
}
if(typeof module!=="undefined")module.exports={main,idealRun,finiteRun,physicalControls,joinedLargeSControls};
if(typeof require!=="undefined"&&typeof module!=="undefined"&&require.main===module)main(process.argv[2]||"--full",x=>console.log(JSON.stringify(x)));
