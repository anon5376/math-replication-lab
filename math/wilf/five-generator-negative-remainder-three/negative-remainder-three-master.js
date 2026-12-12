"use strict";
// Standalone original Wilf certificate for the negative remainder-three construction.
// Usage: node negative-remainder-three-master.js [--full|--quick|--ideal|--finite|--controls|--batch=N]
function windingChecks(log){
const console={log};

const mod=(x,m)=>(x%m+m)%m,ok=(x,...u)=>{if(!x)throw u};
function src(R,s,T=0,invalid=false){
 const A=R*s-3,J=(A-s)/4,x=(J-3)/3,B=8*A+1,u=(17*A+1)/2,Z=3*B+T*A,p=Z+x,h=p+x,a=h+x,b=5*a-8*x,w=4*a,m=8*A;
 ok(R%6===4&&(R-1)*s%8===7&&Number.isInteger(x)&&A%2===1&&a%2===1&&T%2===0&&2*u===B+9*A,"source residues",R,s,T);
 if(!invalid)ok(x>=1&&T>=0&&T<8*x&&B<u&&u<p&&J<u%A&&p<(x+3)*B&&h<(2*x+3)*B&&a<J*B&&a>8*A&&b>8*u&&w>12*B,"source primitive gaps",R,s,T);
 return {R,s,T,A,J,x,B,u,Z,p,h,a,b,w,m};
}
function menu(S,t){
 const f=t<2?[0,S.h,2*S.h]:t<5?[0,S.h,S.p]:[0,-S.x,S.p];
 return f.flatMap((v,j)=>[0,1].flatMap(i=>[0,1,2,3].map(k=>({j,i,k,o:v+i*S.u+k*S.a}))));
}
function lift(S,v,z){
 const {R,s,w,B}=S,p=Math.floor(v/s),t=v%s,q=Math.floor((t+3*z)/s),N=R*z-p-q,b=(t+3*z)%s;
 ok(z>=1&&N>=1&&v+N*s-z*S.A===b&&b>=0&&b<s,"real negative lift",S,v,z,N,b);
 return {N,b,z,p:N*w+b*B};
}
function three(S,v){
 const z=S.s<=3?1:Math.ceil((S.s-v%S.s)/3);
 return Math.min(v*S.B,lift(S,v,1).p,lift(S,v,z).p);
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

function actualW(S,G=null){
 const D=G??graph(S),H=D.reduce((a,b)=>Math.max(a,b),0),sum=D.reduce((a,b)=>a+BigInt(b),0n),F=H-S.m,g=(2n*sum-BigInt(S.m-1)*BigInt(S.m))/(2n*BigInt(S.m));
 return {H,F,g:g.toString(),W:(4n*BigInt(F+1)-5n*g).toString()};
}
function foil(R,s,L){
 const S=src(R,s),{A,w,B,a,m}=S,r=s-3*L+1,D=graph(S),Z=actualW(S,D),heads=[];
 ok(s>(52*R+12)*L+50&&s%3!==0&&L>=2,"foil scope",S,L);
 for(let t=0;t<8;t++){
  let right=Infinity,exactMenu=Infinity,restr=Infinity,fake=Infinity,earlier=Infinity,bfree=Infinity,win=[];
  for(const o of menu(S,t)){
   const v=mod(r-o.o,A),b=v%s,p=Math.floor(v/s),z1=lift(S,v,1),x=v*B;
   exactMenu=Math.min(exactMenu,o.o+three(S,v));restr=Math.min(restr,o.o+x,o.o+z1.p,o.o+lift(S,v,s-b).p);
   fake=Math.min(fake,o.o+x,o.o+(R-p)*w+(b+1)*B,o.o+(R*(s-b)-p-1)*w);
   bfree=Math.min(bfree,o.o+x,o.o+z1.p);
   for(let j=1;j<=3;j++)if(mod(j*s-b,3)===0){bfree=Math.min(bfree,o.o+lift(S,v,(j*s-b)/3).p);break;}
   if(x+o.o<right){right=x+o.o;win=[[o.j,o.i,o.k,0,0,v]];}earlier=Math.min(earlier,x+o.o);
   for(let z=1;z<=L+2;z++){
    const l=lift(S,v,z),p0=o.o+l.p;
    if(z<L)earlier=Math.min(earlier,p0);
    if(p0<right){right=p0;win=[];}if(p0===right)win.push([o.j,o.i,o.k,l.N,z,l.b]);
   }
  }
  const Y=(t+32*(R*L-1))*a+8*B,rr=(t*a+8*r*B)%m;
  ok(D[rr]===Y&&Y===t*a+8*right&&right===exactMenu&&direct(S,Y)&&!direct(S,Y-m)&&restr>right&&earlier>right&&bfree>right&&fake!==right&&JSON.stringify(win)===JSON.stringify([[0,0,0,R*L-1,L,1]]),"literal negative-three carry foil",S,t,L,Y,Z,win,right,restr,fake,earlier,bfree);
  heads.push({t,Y,restricted:t*a+8*restr,phantom:t*a+8*fake,earlier:t*a+8*earlier,bfree:t*a+8*bfree,win:win[0]});
 }
 return {R,s,L,A,r,...Z,heads};
}
function complete(R,s,T){
 const S=src(R,s,T),{A,m,a,w,B}=S,D=graph(S);
 for(let t=0;t<8;t++)for(let r=0;r<A;r++){
  let expected=Infinity;
  for(const x of menu(S,t))expected=Math.min(expected,x.o+three(S,mod(r-x.o,A)));
  ok(D[(t*a+8*r*B)%m]===t*a+8*expected,"all original phases",S,t,r,expected);
 }
 return {R,s,T,A,price:[w,s*B],...actualW(S,D)};
}
function invalids(){
 const a=src(4,5,0,true),b=src(4,13,16,true);
 ok(a.x===0&&a.b===5*a.a&&b.p===(3+b.x)*b.B&&b.b===b.a+4*b.p,"literal invalid cases",a,b);
 return {collapsed:{source:[a.m,8*a.B,8*a.u,a.a,a.b],x:a.x,replacement:5*a.a},late:{R:4,s:13,T:16,p:b.p,B:b.B,quotientB:b.b,quotientCoordinates:[b.a,4*b.p]}};
}
const out={foils:[[4,509,2],[4,2261,10],[4,22061,100],[10,1127,2],[16,2585,3]].map(q=>foil(...q)),small:[[40,1,0],[40,1,14],[22,3,0],[22,3,30],[4,13,0],[4,13,2]].map(q=>complete(...q)),invalids:invalids()};
console.log(JSON.stringify(out));
}

function analyticalChecks(log){
const console={log};

const mod=(x,m)=>(x%m+m)%m,ok=(x,...u)=>{if(!x)throw u};
function src(R,s,T=0,invalid=false){
 const A=R*s-3,J=(A-s)/4,x=(J-3)/3,B=8*A+1,u=(17*A+1)/2,Z=3*B+T*A,p=Z+x,h=p+x,a=h+x,b=5*a-8*x,w=4*a,m=8*A;
 ok(R%6===4&&(R-1)*s%8===7&&Number.isInteger(x)&&A%2===1&&a%2===1&&T%2===0&&2*u===B+9*A,"source residues",R,s,T);
 if(!invalid)ok(x>=1&&T>=0&&T<8*x&&B<u&&u<p&&J<u%A&&p<(x+3)*B&&h<(2*x+3)*B&&a<J*B&&a>8*A&&b>8*u&&w>12*B,"source primitive gaps",R,s,T);
 return {R,s,T,A,J,x,B,u,Z,p,h,a,b,w,m};
}
function menu(S,t){
 const f=t<2?[0,S.h,2*S.h]:t<5?[0,S.h,S.p]:[0,-S.x,S.p];
 return f.flatMap((v,j)=>[0,1].flatMap(i=>[0,1,2,3].map(k=>({j,i,k,o:v+i*S.u+k*S.a}))));
}
function lift(S,v,z){
 const {R,s,w,B}=S,p=Math.floor(v/s),t=v%s,q=Math.floor((t+3*z)/s),N=R*z-p-q,b=(t+3*z)%s;
 ok(z>=1&&N>=1&&v+N*s-z*S.A===b&&b>=0&&b<s,"real negative lift",S,v,z,N,b);
 return {N,b,z,p:N*w+b*B};
}
function three(S,v){
 const z=S.s<=3?1:Math.ceil((S.s-v%S.s)/3);
 return Math.min(v*S.B,lift(S,v,1).p,lift(S,v,z).p);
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

function actualW(S,G=null){
 const D=G??graph(S),H=D.reduce((a,b)=>Math.max(a,b),0),sum=D.reduce((a,b)=>a+BigInt(b),0n),F=H-S.m,g=(2n*sum-BigInt(S.m-1)*BigInt(S.m))/(2n*BigInt(S.m));
 return {H,F,g:g.toString(),W:(4n*BigInt(F+1)-5n*g).toString()};
}

function row(S,i){
 const {A,s,w,B}=S,t0=[1,4,7][i],os=menu(S,t0).map(q=>q.o);
 let H=-Infinity,r0=-1,acc=0n,n=0;
 for(let t=0;t<s;t++){
  const qn=Math.floor((A-1-t)/s)+1,cuts=[...new Set([0,qn,...os.map(o=>Math.min(qn,Math.max(0,Math.ceil((mod(o,A)-t)/s))))])].sort((a,b)=>a-b);
  for(let z=0;z+1<cuts.length;z++){
   const l=cuts[z],q=cuts[z+1]-1,d=q-l;let u=Infinity,v=Infinity;
   for(const o of os){
    const x=mod(l*s+t-o,A),tt=x%s;
    u=Math.min(u,o+x*B);v=Math.min(v,o+lift(S,x,1).p,o+lift(S,x,s<=3?1:Math.ceil((s-tt)/3)).p);
   }
   const up=s*B,down=-w,delta=v-u,k=Math.min(d,Math.max(-1,(delta-mod(delta,up-down))/(up-down))),alt=k+1;
   if(k>=0){acc+=BigInt(k+1)*(2n*BigInt(u)+BigInt(up)*BigInt(k))/2n;const y=u+k*up;if(y>H){H=y;r0=(l+k)*s+t;}}
   if(alt<=d){acc+=BigInt(d-alt+1)*(2n*BigInt(v)+BigInt(down)*BigInt(alt+d))/2n;const y=v+alt*down;if(y>H){H=y;r0=(l+alt)*s+t;}}
   n++;
  }
 }
 ok(n<=25*s&&Number.isSafeInteger(H),"literal phase counts",S,i,n,H);return {acc,H,r0};
}
function exact(S,indep=false){
 const V=[0,1,2].map(i=>row(S,i)),H=Math.max(...V.map((r,i)=>[1,4,7][i]*S.a+8*r.H)),F=H-S.m,den=2n*BigInt(S.A);
 const G=7n*BigInt(S.a)*BigInt(S.A)+2n*(2n*V[0].acc+3n*V[1].acc+3n*V[2].acc)-BigInt(S.m-1)*BigInt(S.A);ok(G%den===0n,"literal genus",S,G.toString());const g=G/den,W=4n*BigInt(F+1)-5n*g;
 if(indep){const z=actualW(S);ok(z.F===F&&z.g===g.toString()&&z.W===W.toString(),"independent original graph",S,z,F,g.toString(),W.toString());}
 return {F,g,W,H};
}
function opt(S,r){return Math.min(...menu(S,7).map(x=>x.o+three(S,mod(r-x.o,S.A))));}

const I=BigInt;
function Q(n,d=1){n=I(n);d=I(d);if(d<0n){n=-n;d=-d;}if(d===0n)throw Error("zero denominator");return [n,d];}
const addQ=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),
      subQ=(a,b)=>Q(a[0]*b[1]-b[0]*a[1],a[1]*b[1]),
      mulQ=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),
      divQ=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),
      cmpQ=(a,b)=>a[0]*b[1]-b[0]*a[1],
      floorQ=a=>Number(a[0]>=0n?a[0]/a[1]:(a[0]-a[1]+1n)/a[1]),
      ceilQ=a=>-floorQ(Q(-a[0],a[1]));
function moderate(R,s,T,short=false){
 const S=src(R,s,T),{A,B,a,w,x,u,m}=S,al=s*B,be=w,mi=Math.min(al,be),C=Q(R,12),D=Q(s,4),ab=Q(al+be),Om=divQ(mulQ(C,Q(I(al)*I(be))),ab),Z=exact(S,s<=7&&A<=50000);
 ok(s>=3&&(short?R>=3322&&s<=65&&w<=4*al:R>=4822&&w<=8*al),"literal moderate scope",S);
 let H,mean,q,t,loss,up;
 if(s<=99){
  H=Om;mean=divQ(Om,Q(2));const pk=divQ(mulQ(Q(be),C),ab);
  q=al<=be?floorQ(pk)-4:ceilQ(pk)+4;t=0;loss=Q(9*mi+be+x);up=addQ(mean,Q(48*mi+2*al+3*be,2));
 }else{
  const V=mulQ(D,Q(B)),E=cmpQ(V,mulQ(C,Q(mi)))<0n,theta=divQ(Q(Math.max(al,be)),ab);
  H=E?addQ(Om,mulQ(addQ(Q(1),theta),V)):addQ(mulQ(Q(2),Om),V);
  mean=E?subQ(addQ(divQ(Om,Q(2)),V),divQ(mulQ(V,V),mulQ(mulQ(Q(2),C),ab))):divQ(H,Q(2));
  const pk=E?(al>=be?divQ(addQ(mulQ(Q(be),C),V),ab):addQ(C,divQ(subQ(mulQ(Q(be),C),V),ab))):divQ(mulQ(Q(2*be),C),ab);
  q=mod(al<=be?floorQ(pk)-3:ceilQ(pk)+3,R);t=floorQ(D)-6-ceilQ(divQ(mulQ(Q(3),H),Q(I(R)*I(be))));
  loss=addQ(Q(8*mi+15*B+x),divQ(V,Q(24)));up=addQ(mean,Q(52*mi+14*B));
 }
 const r=q*s+t,y=opt(S,r),Y=7*a+8*y;
 ok(cmpQ(Q(y),subQ(H,loss))>=0n&&cmpQ(Q(2n*Z.g+I(m-1),2),addQ(Q(7*a,2),mulQ(Q(8),up)))<=0n&&direct(S,Y)&&!direct(S,Y-m),"true moderate original lower upper and predecessor",S,r,Y);
 return {R,s,T,r,Y,F:Z.F,g:Z.g.toString(),W:Z.W.toString(),rat:[w,s*B]};
}
function heavy(R,s,T0,short=false){
 const S0=src(R,s),T=T0==="max"?8*S0.x-2:T0,S=src(R,s,T),{A,B,w,a,x,u,m}=S,D=Q(I(A)*I(B),12),E=ceilQ(Q(13*s+96,12)),H=addQ(D,cmpQ(Q(2*a),addQ(Q(a),D))<=0n?Q(2*a):addQ(Q(a),D)),g=ceilQ(mulQ(Q(s),addQ(divQ(H,Q(w)),Q(3)))),r=Math.floor(5*A/12)-E-g,Z=exact(S,s<=7&&A<=50000);
 ok((short?R>=3322&&s<=65&&(s===1?w>=8*s*B:w>=4*s*B):w>=8*s*B&&R>=4822)&&A>12*(2*E+g+1)&&cmpQ(Q(a),mulQ(Q(2),D))<0n,"heavy actual scope",S);
 for(const {o} of menu(S,7)){
  const v=mod(r-o,A),p=Math.floor(v/s);
  ok(v<=A-g&&cmpQ(Q(I(w)*I(R-p-3)),H)>=0n,"every true seam lower",S,r,v,p,g);
 }
 const y=opt(S,r),Y=7*a+8*y,up=addQ(addQ(mulQ(Q(4),D),Q(25*a,2)),Q(8*((2*E+1)*B+u)));
 ok(cmpQ(Q(y),subQ(H,Q((2*E+g+1)*B+2*x)))>=0n&&cmpQ(Q(2n*Z.g+I(m-1),2),up)<=0n&&direct(S,Y)&&!direct(S,Y-m),"heavy literal original lower upper and predecessor",S,r,Y,g);
 return {R,s,T,r,Y,F:Z.F,g:Z.g.toString(),W:Z.W.toString(),rat:[w,s*B]};
}
const out={
 moderate:[[4822,3,0],[4822,3,22],[4840,17,8],[4840,17,10],[4822,107,188],[4822,107,190]].map(q=>moderate(...q)),
 heavy:[[4822,3,24],[4840,1,0],[4840,1,"max"],[4840,17,248]].map(q=>heavy(...q)),
 bridge:[[3322,7,30,true],[3322,63,478,true]].map(q=>moderate(...q)).concat([[3322,7,32,true],[3322,63,480,true],[3328,1,0,true]].map(q=>heavy(...q)))
};
ok(out.moderate[1].W==="1499701764"&&out.heavy[0].W==="1511196639"&&out.moderate[4].W==="1063770655720"&&out.moderate[5].W==="1068010660499","heavy/moderate exact controls",out);
console.log(JSON.stringify(out));
}

function transferChecks(log){
const console={log};

const mod=(x,m)=>(x%m+m)%m,ok=(x,...u)=>{if(!x)throw u};
function src(R,s,T=0,invalid=false){
 const A=R*s-3,J=(A-s)/4,x=(J-3)/3,B=8*A+1,u=(17*A+1)/2,Z=3*B+T*A,p=Z+x,h=p+x,a=h+x,b=5*a-8*x,w=4*a,m=8*A;
 ok(R%6===4&&(R-1)*s%8===7&&Number.isInteger(x)&&A%2===1&&a%2===1&&T%2===0&&2*u===B+9*A,"source residues",R,s,T);
 if(!invalid)ok(x>=1&&T>=0&&T<8*x&&B<u&&u<p&&J<u%A&&p<(x+3)*B&&h<(2*x+3)*B&&a<J*B&&a>8*A&&b>8*u&&w>12*B,"source primitive gaps",R,s,T);
 return {R,s,T,A,J,x,B,u,Z,p,h,a,b,w,m};
}
function menu(S,t){
 const f=t<2?[0,S.h,2*S.h]:t<5?[0,S.h,S.p]:[0,-S.x,S.p];
 return f.flatMap((v,j)=>[0,1].flatMap(i=>[0,1,2,3].map(k=>({j,i,k,o:v+i*S.u+k*S.a}))));
}
function lift(S,v,z){
 const {R,s,w,B}=S,p=Math.floor(v/s),t=v%s,q=Math.floor((t+3*z)/s),N=R*z-p-q,b=(t+3*z)%s;
 ok(z>=1&&N>=1&&v+N*s-z*S.A===b&&b>=0&&b<s,"real negative lift",S,v,z,N,b);
 return {N,b,z,p:N*w+b*B};
}
function three(S,v){
 const z=S.s<=3?1:Math.ceil((S.s-v%S.s)/3);
 return Math.min(v*S.B,lift(S,v,1).p,lift(S,v,z).p);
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

function actualW(S,G=null){
 const D=G??graph(S),H=D.reduce((a,b)=>Math.max(a,b),0),sum=D.reduce((a,b)=>a+BigInt(b),0n),F=H-S.m,g=(2n*sum-BigInt(S.m-1)*BigInt(S.m))/(2n*BigInt(S.m));
 return {H,F,g:g.toString(),W:(4n*BigInt(F+1)-5n*g).toString()};
}

function row(S,i){
 const {A,s,w,B}=S,t0=[1,4,7][i],os=menu(S,t0).map(q=>q.o);
 let H=-Infinity,r0=-1,acc=0n,n=0;
 for(let t=0;t<s;t++){
  const qn=Math.floor((A-1-t)/s)+1,cuts=[...new Set([0,qn,...os.map(o=>Math.min(qn,Math.max(0,Math.ceil((mod(o,A)-t)/s))))])].sort((a,b)=>a-b);
  for(let z=0;z+1<cuts.length;z++){
   const l=cuts[z],q=cuts[z+1]-1,d=q-l;let u=Infinity,v=Infinity;
   for(const o of os){
    const x=mod(l*s+t-o,A),tt=x%s;
    u=Math.min(u,o+x*B);v=Math.min(v,o+lift(S,x,1).p,o+lift(S,x,s<=3?1:Math.ceil((s-tt)/3)).p);
   }
   const up=s*B,down=-w,delta=v-u,k=Math.min(d,Math.max(-1,(delta-mod(delta,up-down))/(up-down))),alt=k+1;
   if(k>=0){acc+=BigInt(k+1)*(2n*BigInt(u)+BigInt(up)*BigInt(k))/2n;const y=u+k*up;if(y>H){H=y;r0=(l+k)*s+t;}}
   if(alt<=d){acc+=BigInt(d-alt+1)*(2n*BigInt(v)+BigInt(down)*BigInt(alt+d))/2n;const y=v+alt*down;if(y>H){H=y;r0=(l+alt)*s+t;}}
   n++;
  }
 }
 ok(n<=25*s&&Number.isSafeInteger(H),"literal phase counts",S,i,n,H);return {acc,H,r0};
}
function exact(S,indep=false){
 const V=[0,1,2].map(i=>row(S,i)),H=Math.max(...V.map((r,i)=>[1,4,7][i]*S.a+8*r.H)),F=H-S.m,den=2n*BigInt(S.A);
 const G=7n*BigInt(S.a)*BigInt(S.A)+2n*(2n*V[0].acc+3n*V[1].acc+3n*V[2].acc)-BigInt(S.m-1)*BigInt(S.A);ok(G%den===0n,"literal genus",S,G.toString());const g=G/den,W=4n*BigInt(F+1)-5n*g;
 if(indep){const z=actualW(S);ok(z.F===F&&z.g===g.toString()&&z.W===W.toString(),"independent original graph",S,z,F,g.toString(),W.toString());}
 return {F,g,W,H};
}
function opt(S,r,t=7){return Math.min(...menu(S,t).map(x=>x.o+three(S,mod(r-x.o,S.A))));}

const A0=[[[0,0],[2,1],[4,2]],[[0,0],[2,1],[1,1]],[[0,0],[-1,0],[1,1]]];
function ideal(S){
 const {R,s,w,B}=S,unit=s*B,nu=(R-1)/3,kap=4,den=16*kap*R,T=[1,4,7],ww=[2,3,3],rows=[];
 let total=0;
 for(let i=0;i<3;i++){
  const os=A0[i].flatMap(([c,l])=>[0,1].flatMap(u=>[0,1,2,3].map(k=>[mod(nu*(3*k+6*u+c)+2*u,4*R),k+l])));
  for(let j=0;j<4*R;j++){
   let v=Infinity;
   for(const [o,g] of os){const x=mod(j-o,4*R),p=Math.floor(x/4),t=x%4;v=Math.min(v,g*w+t*unit+4*Math.min(p*unit,(R-p)*w));}
   rows.push({i,j,v});total+=ww[i]*v;
  }
 }
 const meanN=14*R*w+16*R*unit+total;let N=null,best=null;
 for(const p of rows){
  const z=BigInt(den*T[p.i])*BigInt(w)+128n*BigInt(kap*R-1)*BigInt(p.v+unit)-5n*BigInt(kap)*BigInt(meanN);
  if(N===null||z>N){N=z;best=p;}
 }
 const target=BigInt((R===4?5/2:2)*den)*BigInt(unit)+BigInt(R===4?0:R*den/4)*BigInt(Math.min(w,unit));
 ok(N>=target,"intermediate exact ideal score",S,best,N.toString(),target.toString());
 return {i:best.i,j:best.j,H4:best.v+unit,meanN};
}
function transfer(R,s,T){
 const S=src(R,s,T),{A,m,a,w,B,x,u}=S,{i,j,H4,meanN}=ideal(S),D=BigInt(R)*BigInt(w),numerator=BigInt((j+1)*s-22)*D-3n*BigInt(H4),r=Number(numerator/(4n*D)),t=[1,4,7][i];
 const z=exact(S,true),y=opt(S,r,t),Y=t*a+8*y;
 ok(numerator>=0n&&r<A&&BigInt(4*y-H4+48*B+8*x)*D+3n*BigInt(H4)*BigInt(B)>=0n,"true intermediate head lower",S,r,Y,H4);
 ok(16n*BigInt(R)*z.g+8n*BigInt(R*(m-1))<=BigInt(meanN)+128n*BigInt(R*(16*B+u))&&direct(S,Y)&&!direct(S,Y-m),"true intermediate mean and predecessor gap",S,r,Y,z.W.toString());
 return {R,s,T,t,r,Y,F:z.F,g:z.g.toString(),W:z.W.toString(),w,unit:s*B};
}
function extremes(){
 const S=src(334,67),{A,J,x}=S,raw=4*x+12+(A+1)/2+J,raw2=(A+1)/2+2*J;
 return [[0,raw,-3,-21],[raw2,raw2,-10,10]].map(([r,o,c,d])=>{const v=mod(r-o,A),U=(v-r+o)/A;ok(-12*U-c===d,"actual negative offset correction bounds",S,r,o,c,U,d);return {r,o,c,U,d4:d};});
}
const out={rows:[[334,67,0],[334,67,108],[334,67,110],[10,527,1028],[10,527,1030],[4,429,0],[4,429,832],[4,429,834]].map(q=>transfer(...q)),extremes:extremes()};
console.log(JSON.stringify(out));
}

function idealCheck(log,quick){
const console={log};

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
 const action=Array(strips.length).fill(null),k=4,den=16*k*R,target=(R===4?5/2:2)*den;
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

const intervals=quick?[[4,4],[10,34],[3304,3316],[4810,4822]]:[[4,4],[10,502],[508,1102],[1108,1702],[1708,2302],[2308,2902],[2908,3502],[3508,4102],[4108,4702],[4708,4822]];
const a=intervals.map(([l,h])=>range(l,h,[l,h]));
const totals=a.reduce((z,r)=>[z[0]+r.n,z[1]+r.priceIntervals,z[2]+r.localPieces,z[3]+r.ends.reduce((v,x)=>v+x.ngraph,0)],[0,0,0,0]);
ok(quick?totals[0]===12:totals.join()==="804,650032,23611252,108","exact negative offset ideal scope",totals);console.log(JSON.stringify({a,totals}));
}

function finiteCheck(log,mode){
const console={log};

const mod=(x,m)=>(x%m+m)%m,ok=(x,...u)=>{if(!x)throw u};
function src(R,s,T=0,invalid=false){
 const A=R*s-3,J=(A-s)/4,x=(J-3)/3,B=8*A+1,u=(17*A+1)/2,Z=3*B+T*A,p=Z+x,h=p+x,a=h+x,b=5*a-8*x,w=4*a,m=8*A;
 ok(R%6===4&&(R-1)*s%8===7&&Number.isInteger(x)&&A%2===1&&a%2===1&&T%2===0&&2*u===B+9*A,"source residues",R,s,T);
 if(!invalid)ok(x>=1&&T>=0&&T<8*x&&B<u&&u<p&&J<u%A&&p<(x+3)*B&&h<(2*x+3)*B&&a<J*B&&a>8*A&&b>8*u&&w>12*B,"source primitive gaps",R,s,T);
 return {R,s,T,A,J,x,B,u,Z,p,h,a,b,w,m};
}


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

const ASet=[[[0,0],[1,1],[2,2]],[[0,0],[1,1],[1,2]],[[0,0],[0,1],[1,2]]];
function original(S0,rStride){
 const {A,R,s,a,u,x,B}=S0,C=[];
 function prune(a){a.sort((x,y)=>x[0]-y[0]||x[1]-y[1]);const z=[];let v=Infinity;for(const [k,b] of a)if(b<v){v=b;z.push(k,b);}return z;}
 function make(O,l,d,t,stride){
  const U=[],V=[];
  for(const {g,b,o} of O){
   const r=stride?l:l*s+t,v=mod(r-o,A),p=Math.floor(v/s),q=v%s,e=Math.floor((q+3)/s),n1=R-p-e,b1=(q+3)%s,z=s<=3?1:Math.ceil((s-q)/3),n2=s<=3?n1:R*z-p-1,b2=s<=3?b1:(q+3*z)%s;
   U.push([g,b+v*B]);
   if(stride){U.push([g+4*n1,b+b1*B]);V.push([g+4*n2,b+b2*B]);}
   else V.push([g+4*n1,b+b1*B],[g+4*n2,b+b2*B]);
  }
  return {U:prune(U),V:prune(V),d};
 }
 for(let i=0;i<3;i++){
  const O=ASet[i].flatMap(([L,X])=>[0,1].flatMap(j=>[0,1,2,3].map(k=>{const g=L+k,b=j*u-X*x;return {g,b,o:mod(g*a+b,A)};}))),V=[];
  if(rStride){
   const cuts=[...new Set([0,A,...O.flatMap(z=>Array.from({length:Math.floor((A-1)/s)+1},(_,j)=>[j*s,j*s+s-3]).flat().filter(x=>x<A).map(x=>mod(z.o+x,A)))])].sort((a,b)=>a-b);
   for(let z=0;z+1<cuts.length;z++)for(let f=0;f<3;f++){const l=cuts[z]+f,h=cuts[z+1]-1;if(l<=h)V.push(make(O,l,Math.floor((h-l)/3),0,true));}
  }else{
   for(let t=0;t<s;t++){
    const n=Math.max(0,Math.floor((A-1-t)/s)+1),cuts=[...new Set([0,n,...O.map(v=>Math.min(n,Math.max(0,Math.ceil((v.o-t)/s))))])].sort((a,b)=>a-b);
    for(let z=0;z+1<cuts.length;z++)V.push(make(O,cuts[z],cuts[z+1]-cuts[z]-1,t,false));
   }
  }
  C.push(V);
 }
 return function(S){
  const up=(rStride?3:s)*B,dn=-(rStride?R:1)*S.w,D=up-dn;
  const add=(n,a,b)=>n%2===0?n/2*(a+b):n*((a+b)/2);
  const W=C.map(row=>{
   let big=0n,small=0,H=-Infinity;
   function put(t){if(small+t>3000000000000000){big+=BigInt(small);small=0;}small+=t;}
   for(const {U,V,d} of row){
    let u=Infinity,v=Infinity;for(let i=0;i<U.length;i+=2)u=Math.min(u,U[i]*S.a+U[i+1]);for(let i=0;i<V.length;i+=2)v=Math.min(v,V[i]*S.a+V[i+1]);
    const s0=v-u,k=Math.min(d,Math.max(-1,(s0-mod(s0,D))/D)),p=k+1;
    if(k>=0){const x=u+k*up;put(add(k+1,u,x));H=Math.max(H,x);}
    if(p<=d){const x=v+p*dn;put(add(d-p+1,x,v+d*dn));H=Math.max(H,x);}
   }return {H,SUM:big+BigInt(small)};
  });
  const H=Math.max(...W.map((x,i)=>[1,4,7][i]*S.a+8*x.H)),F=H-S.m,G=7n*BigInt(S.a)*BigInt(A)+2n*(2n*W[0].SUM+3n*W[1].SUM+3n*W[2].SUM)-BigInt(S.m-1)*BigInt(A),dd=2n*BigInt(A);
  ok(G%dd===0n&&Number.isSafeInteger(F),"exact original genus",S,F,G.toString());
  const g=G/dd;return {F,g,W:4n*BigInt(F+1)-5n*g};
 };
}
function model(R){
 const m=compile(R),kap=4,den=16*kap*R,H=[],cur=[];let sa=0,sb=0;
 for(let i=0;i+1<m.events.length;i++){
  const L=m.events[i].t,U=m.events[i+1].t;
  for(const [j,n]of m.events[i].u){if(cur[j]){sa-=cur[j].SA;sb-=cur[j].SB;}cur[j]=n;sa+=n.SA;sb+=n.SB;}
  const ca=-70*kap*R-5*kap*sa,cb=-80*kap*R-5*kap*sb,scale=128*(kap*R-1);
  const E=cur.flatMap((x,j)=>x.heads.map(p=>[ca+phase[m.strips[j].i]*den+scale*p[0],cb+scale*(p[1]+1)]));
  H.push({L,U,E});
 }
 return {den,H};
}
const bi=BigInt,floor=(n,d)=>n>=0n?n/d:(n-d+1n)/d,ceil=(n,d)=>-floor(-n,d);
function uncovered(S,M){
 const last=4*S.x-1;if(S.R===4||S.s<67)return [[0,last]];
 const ds=bi(S.s)*bi(S.B),w=bi(S.w),h=8n*bi(S.A),limit=1072n*bi(M.den)*bi(S.B),bands=[];
 for(const {L,U,E} of M.H){
  let a=Math.max(0,Number(ceil(bi(L[0])*ds-bi(L[1])*w,bi(L[1])*h))),b=Math.min(last,Number(floor(bi(U[0])*ds-bi(U[1])*w,bi(U[1])*h)));
  for(const [x,y] of E){
   if(a>b)break;const c=limit-bi(y)*ds-bi(x)*w;
   if(x>0)b=Math.min(b,Number(floor(c,bi(x)*h)));
   else if(x<0)a=Math.max(a,Number(ceil(-c,-bi(x)*h)));
   else if(c<0n){b=a-1;break;}
  }if(a<=b)bands.push([a,b]);
 }
 const r=[];for(const p of bands.sort((x,y)=>x[0]-y[0]))if(r.length&&p[0]<=r.at(-1)[1]+1)r.at(-1)[1]=Math.max(r.at(-1)[1],p[1]);else r.push(p);
 return r;
}
function band(lo,hi){
 let cases=0,prices=0,idealSafe=0,intervals=0,endpoints=0,min=null,where=null;
 for(let R=lo;R<=hi;R+=6){
  const M=R===4?null:model(R),upto=R===4?428:Math.max(65,Math.floor((1072-3*R)/2));
  for(let s=1;s<=upto;s+=2){
   if((R-1)*s%8!==7||(R-1)*s<27)continue;
   const S=src(R,s),T0=8*S.x-2,last=src(R,s,T0),bound=(Math.max(1,Math.ceil(s/3))*R+1)*last.w+(s+1)*S.B+5*last.a+S.u;
   ok(Number.isSafeInteger(bound),"exact all original candidate costs",R,s,bound);
   const todo=uncovered(S,M),n=todo.reduce((z,[a,b])=>z+b-a+1,0);cases++;idealSafe+=4*S.x-n;
   if(!n)continue;
   const run=original(S,s>=4*R),memo=new Map();
   function get(t){if(!memo.has(t))memo.set(t,run(src(R,s,2*t)));return memo.get(t);}
   let count=0;
   while(todo.length){
    const [a,b]=todo.pop(),P=get(a),Q=get(b),w=4n*bi(P.F+1)-5n*Q.g;
    if(w>0n){count+=b-a+1;intervals++;if(min===null||w<min){min=w;where=[R,s,2*a,2*b];}}
    else{ok(a<b,"actual singleton unresolved",R,s,2*a,w.toString());const m=(a+b)>>1;todo.push([a,m],[m+1,b]);}
   }
   ok(count===n,"physical modeled complement",R,s,count,n);prices+=count;endpoints+=memo.size;
  }
 }
 return {lo,hi,cases,prices,idealSafe,intervals,endpoints,min:min.toString(),where};
}

function graph(S){
 const {A,m, B,u,a,b}=S,nodes=[8*B,8*u,a,b],at=new Float64Array(m);at.fill(Infinity);at[0]=0;const h=[];
 const add=(r,v)=>{let i=h.length;h.push([r,v]);while(i){const p=(i-1)>>1;if(h[p][1]<=v)break;h[i]=h[p];i=p;}h[i]=[r,v];};
 function pop(){const f=h[0],e=h.pop();if(h.length){let i=0;while(2*i+1<h.length){let j=2*i+1;if(j+1<h.length&&h[j+1][1]<h[j][1])j++;if(h[j][1]>=e[1])break;h[i]=h[j];i=j;}h[i]=e;}return f;}
 add(0,0);while(h.length){const [r,z]=pop();if(at[r]!==z)continue;for(const p of nodes){const rr=(r+p)%m,w=z+p;if(w<at[rr]){at[rr]=w;add(rr,w);}}}
 return at;
}

function actualW(S,G=null){
 const D=G??graph(S),H=D.reduce((a,b)=>Math.max(a,b),0),sum=D.reduce((a,b)=>a+BigInt(b),0n),F=H-S.m,g=(2n*sum-BigInt(S.m-1)*BigInt(S.m))/(2n*BigInt(S.m));
 return {H,F,g:g.toString(),W:(4n*BigInt(F+1)-5n*g).toString()};
}

const controls=[[4,13,0],[4,13,14],[4,21,0],[4,21,30],[4,421,0],[4,421,830],[4,429,834],[10,39,0],[10,47,0],[10,47,86],[10,527,1028],[10,527,1030],[154,7,702],[160,65,0],[334,67,108],[334,67,110],[3094,19,38]];
if(mode==="controls"){
for(const [R,s,T] of controls){
 const S=src(R,s,T),stride=s>=4*R,Q=original(src(R,s),stride)(S),G=graph(S),D=actualW(S,G);
 ok(Q.F===D.F&&Q.g.toString()===D.g&&Q.W.toString()===D.W,"independent phase/price check",S,Q,D);
 if(S.A<=300&&s>=5){const X=original(src(R,s),!stride)(S);ok(X.F===D.F&&X.g.toString()===D.g,"alternate strip decomposition",S);}
 console.log(JSON.stringify({R,s,T,stride,F:D.F,g:D.g,W:D.W}));
}
}
const expect=[{"lo":4,"hi":4,"cases":52,"prices":11024,"idealSafe":0,"intervals":238,"endpoints":476,"min":"6863","where":[4,13,0,14]},{"lo":10,"hi":34,"cases":313,"prices":10425,"idealSafe":530263,"intervals":338,"endpoints":670,"min":"8452","where":[10,7,0,14]},{"lo":40,"hi":64,"cases":287,"prices":23457,"idealSafe":1082007,"intervals":311,"endpoints":617,"min":"4725","where":[40,1,0,14]},{"lo":70,"hi":154,"cases":691,"prices":149825,"idealSafe":4383359,"intervals":1023,"endpoints":2045,"min":"3006","where":[154,7,352,702]},{"lo":160,"hi":304,"cases":589,"prices":525336,"idealSafe":3696720,"intervals":1929,"endpoints":3858,"min":"12653","where":[220,5,360,718]},{"lo":310,"hi":604,"cases":413,"prices":2062512,"idealSafe":6896,"intervals":4225,"endpoints":8450,"min":"1209","where":[382,3,376,750]},{"lo":610,"hi":904,"cases":413,"prices":3436888,"idealSafe":0,"intervals":4513,"endpoints":9026,"min":"2482","where":[868,5,0,178]},{"lo":910,"hi":1204,"cases":412,"prices":4778512,"idealSafe":0,"intervals":4682,"endpoints":9364,"min":"10008","where":[1168,1,384,766]},{"lo":1210,"hi":1504,"cases":413,"prices":6165888,"idealSafe":0,"intervals":4864,"endpoints":9728,"min":"2664627","where":[1318,11,0,74]},{"lo":1510,"hi":1804,"cases":412,"prices":7494512,"idealSafe":0,"intervals":4933,"endpoints":9866,"min":"4177646","where":[1528,1,0,124]},{"lo":1810,"hi":2104,"cases":413,"prices":8894888,"idealSafe":0,"intervals":5031,"endpoints":10062,"min":"5704568","where":[1840,1,0,150]},{"lo":2110,"hi":2404,"cases":412,"prices":10210512,"idealSafe":0,"intervals":5078,"endpoints":10156,"min":"7456546","where":[2152,1,0,176]},{"lo":2410,"hi":2704,"cases":413,"prices":11623888,"idealSafe":0,"intervals":5171,"endpoints":10342,"min":"9432540","where":[2464,1,0,202]},{"lo":2710,"hi":3004,"cases":412,"prices":12926512,"idealSafe":0,"intervals":5229,"endpoints":10458,"min":"1135358","where":[2848,9,0,132]},{"lo":3010,"hi":3316,"cases":429,"prices":14918072,"idealSafe":0,"intervals":5492,"endpoints":10984,"min":"3332826","where":[3094,19,0,38]}];
if(mode==="controls"){
for(const {where:[R,s,lo,hi],min} of expect){const L=actualW(src(R,s,lo)),H=actualW(src(R,s,hi)),cross=(4n*BigInt(L.F+1)-5n*BigInt(H.g)).toString(); ok(cross===min,"literal cross-end minimum",R,s,lo,hi,cross,min);}
console.log(JSON.stringify({literalControls:controls.length,exactBatchWitnesses:expect.length}));
}

const intervals = [[4,4],[10,34],[40,64],[70,154],[160,304],[310,604],[610,904],[910,1204],[1210,1504],[1510,1804],[1810,2104],[2110,2404],[2410,2704],[2710,3004],[3010,3316]];

if(mode!=="controls"){
 const ord=mode==="all"?intervals.map((_,j)=>j):mode==="quick"?[0,1]:[Number(mode)];let a=[];
 for(const j of ord){
  ok(Number.isInteger(j)&&j>=0&&j<intervals.length,"finite batch index required",j);
  const z=band(...intervals[j]);ok(JSON.stringify(z)===JSON.stringify(expect[j]),"batch discrepancy",j,z,expect[j]);
  a.push(z);console.log(JSON.stringify(z));
 }
 const keys=["cases","prices","idealSafe","intervals","endpoints"],totals=keys.map(k=>a.reduce((z,x)=>z+x[k],0));
 ok(mode!=="all"||totals.join()==="6074,83232251,9699245,53057,106102","full finite totals",totals);
 console.log(JSON.stringify({finiteTotals:totals,fields:keys,batches:a.length}));
}
}

function main(mode="--quick",emit=console.log){
 if(!["--full","--quick","--ideal","--finite","--controls"].includes(mode)&&!/^--batch=\d+$/.test(mode))throw Error("invalid mode "+mode);
 const run=(name,f,...args)=>{emit(name);f(emit,...args);};
 if(mode==="--controls"||mode==="--quick"||mode==="--full"){
  run("literal winding and primitive controls",windingChecks);
  run("moderate / heavy / short-aspect boundary controls",analyticalChecks);
  run("exact physical quarter-transfer controls",transferChecks);
  run("independent original finite controls",finiteCheck,"controls");
 }
 if(mode==="--ideal"||mode==="--full"||mode==="--quick")run("exact rational ideal model",idealCheck,mode==="--quick");
 if(mode==="--finite"||mode==="--full"||mode==="--quick")run("finite physical prices",finiteCheck,mode==="--quick"?"quick":"all");
 if(mode.startsWith("--batch="))run("finite physical batch",finiteCheck,mode.slice(8));
}
if(typeof module!=="undefined")module.exports={main};
if(typeof require!=="undefined"&&typeof module!=="undefined"&&require.main===module)main(process.argv[2]||"--quick");
