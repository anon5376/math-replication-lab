const mod=(x,m)=>(x%m+m)%m,ok=(x,...u)=>{if(!x)throw u};
function menu(S,t){
 const f=t<2?[0,S.h,2*S.h]:t<5?[0,S.h,S.p]:[0,-S.x,S.p];
 return f.flatMap((v,j)=>[0,1].flatMap(i=>[0,1,2,3].map(k=>({j,i,k,o:v+i*S.u+k*S.a}))));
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

const CF=(n,d)=>n>=0n?n/d:(n-d+1n)/d,CL=(n,d)=>-CF(-n,d),MD=(n,d)=>n-d*CF(n,d);
const mn=(x,y)=>x<y?x:y,mx=(x,y)=>x>y?x:y,clip=(x,l,h)=>mn(h,mx(x,l));
const ints=x=>[...new Set(x)].sort((a,b)=>a<b?-1:a>b?1:0);
function ascii(R,s,e,T,sign){
 [R,s,e,T,sign]=[R,s,e,T,sign].map(BigInt);
 const n=2n+MD(sign*e-2n,3n),A=R*s+sign*e,J=(A+sign*s)/4n,x=(J-n)/3n,B=8n*A+1n,u=(17n*A+1n)/2n,Z=n*B+T*A,p=Z+x,h=p+x,a=h+x,b=5n*a-8n*x,w=4n*a,m=8n*A;
 ok(x>=1n&&3n*x===J-n&&4n*J===A+sign*s&&A>s&&T>=0n&&T<8n*x&&T%2n===0n&&A%2n===1n&&a%2n===1n&&2n*u===B+9n*A&&B<u&&u<p&&J<MD(u,A)&&p<(x+n)*B&&h<(2n*x+n)*B&&a<J*B&&a>8n*A&&b>8n*u&&MD(w,A)===MD(sign*s,A),"source",R,s,e,T,sign);
 return {R,s,e,T,sign,n,A,J,x,B,u,Z,p,h,a,b,w,m};
}
const number=S=>Object.fromEntries(Object.keys(S).map(k=>[k,Number(S[k])]));
const gcd=(a,b)=>b?gcd(b,a%b):a;
function represent(v,L){const S=new Uint8Array(v+1);S[0]=1;for(let k=0;k<=v;k++)if(S[k])for(const z of L)if(k+z<=v)S[k+z]=1;return !!S[v];}

function lit(R,s,T){
 const S=ascii(R,s,19,T,-1),X=number(S),{A,B,x,u,a,b,m}=X,P=[m,8*B,8*u,a,b],Q=[4*A,4*B,4*u,a,b,(a+b)/2];
 for(const L of [P,Q])for(let i=0;i<L.length;i++)ok(!represent(L[i],L.filter((_,j)=>j!==i)),"bounded primitive",R,s,T,L,i);
 const fake=3*B+T*A+3*x,G=gcd(gcd(gcd(gcd(m,8*B),8*u),fake),5*fake-8*x);
 ok(G>1&&fake%2===0,"fake n3 is nonnumerical",R,s,T,fake,G);
 const D=graph(X),actual=actualW(X,D);return {S,X,P,Q,D,actual,G};
}
function windCheck(R,s,T){
 const L=lit(R,s,T),{S,X,D}=L;
 const E=19;let wrong17=0,wrongNoB=0,wrongOnly1=0,best17=null,bestB=null,best2=null;
 const mod2=(x,y)=>(x%y+y)%y;
 const P=s/gcd(s,E); 
 for(let t=0;t<8;t++)for(let r=0;r<X.A;r++){
   let best=null,fake17=null,bare=null,one=null;
   for(const o of menu(X,t)){
     const v=mod2(r-o.o,X.A),p=Math.floor(v/s),q=v%s;
     const put=(z,E)=>{const N=z*R-p-Math.floor((q+E*z)/s),b=(q+E*z)%s;return {z,N,b,y:o.o+N*X.w+b*X.B,physical:v+N*s-z*X.A===b,origin:o};}
     const pure={z:0,N:0,b:v,y:o.o+v*X.B,physical:true,origin:o};
     const first=put(1,E);if(!one||Math.min(first.y,pure.y)<one.y)one=first.y<pure.y?first:pure;
     if(!best||pure.y<best.y)best=pure;
     if(!fake17||pure.y<fake17.y)fake17=pure;if(!bare||pure.y<bare.y)bare=pure;
     for(let z=1;z<=P;z++){
       const h=put(z,E);ok(h.N>=1&&h.physical,"literal 19 identity",S,r,t,o,h);
       if(h.y<best.y)best=h;if(h.y-h.b*X.B<bare.y)bare={...h,y:h.y-h.b*X.B};
     }
     for(let z=1;z<=s/gcd(s,17);z++){const h=put(z,17);if(h.y<fake17.y)fake17=h;}
   }
   const base=t*X.a,Y=base+8*best.y;ok(D[mod2(base+8*r*X.B,X.m)]===Y,"independent literal Dijkstra",R,s,T,t,r,best,Y);
   for(const [name,bad]of [["17",fake17],["noB",bare],["one",one]])if(bad.y!==best.y){
     const rec={t,r,best,bad,Y,fake:base+8*bad.y,d:Math.abs(Y-(base+8*bad.y))};
     if(name==="17"){wrong17++;if(!best17||rec.d>best17.d)best17=rec;}
     else if(name==="noB"){wrongNoB++;if(!bestB||rec.d>bestB.d)bestB=rec;}
     else{wrongOnly1++;if(!best2||rec.d>best2.d)best2=rec;}
   }
 }
 for(const W of [best17,bestB,best2])if(W)ok(direct(X,W.Y)&&!direct(X,W.Y-X.m),"literal membership predecessor gap",R,s,T,W);
 return {R,s,T,P:L.P,Q:L.Q,fakeGCD:L.G,actual:L.actual,wrong17,wrongNoB,wrongOnly1,best17,bestB,best2};
}

function later(R,s,T){
 const S0=ascii(R,s,19,T,-1),S=number(S0),X=graph(S),A=S.A;let changed=0,head=null,small=null,positiveB=null;
 for(const t of [1,4,7]){
   let HC=-Infinity, rec=null;
   for(let r=0;r<A;r++){
     let exact=Infinity,first=Infinity,arg=null;
     for(const {o,j,i,k}of menu(S,t)){
       const v=mod(r-o,A),p=Math.floor(v/s),q=v%s,z0=Math.ceil((s-q)/19),l1=o+(R-p-Math.floor((q+19)/s))*S.w+((q+19)%s)*S.B,N2=R*z0-p-Math.floor((q+19*z0)/s),b2=(q+19*z0)%s,l2=o+N2*S.w+b2*S.B,lp=o+v*S.B;
       first=Math.min(first,l1,lp);const y=Math.min(l1,l2,lp);if(y<exact){exact=y;arg={o,j,i,k,z:y===lp?0:y===l1?1:z0,b:y===l2?b2:null,N:y===l2?N2:null};}
     }
     const Y=t*S.a+8*exact,a=mod(t*S.a+8*r*S.B,S.m);
     ok(X[a]===Y,"fast 19 exact true graph",R,s,T,t,r,Y,X[a],arg);
     if(first>exact){changed++;const q={Y,r,t,arg,first:t*S.a+8*first};if(!head||q.first-q.Y>head.first-head.Y)head=q;if(!small)small=q;if(arg.b>0&&!positiveB)positiveB=q;}
     if(Y>HC){HC=Y;rec={Y,r,t,arg};}
   }
 }
 if(head)ok(direct(S,head.Y)&&!direct(S,head.Y-S.m),"multiwind literal original gap",R,s,T,head);
 return {R,s,T,changed,head,small,positiveB,actual:actualW(S,X)};
}


const a=windCheck(4,13,0),short=windCheck(16,17,6),comm=windCheck(46,19,0),late=later(4,805,0);
ok(a.actual.W==="22265"&&a.fakeGCD===2&&short.actual.W==="465467","true earliest and short source",a,short);
ok(comm.wrong17===3800&&comm.wrongNoB===3880&&comm.bestB.Y===1491456&&comm.bestB.best.b===9,"prior seventeen term and actual nine-B correction",comm);
ok(late.changed===2759&&late.positiveB.arg.z===4&&late.positiveB.arg.b===1&&late.positiveB.Y===26173007,"actual later wind and indispensable B",late);
const S=number(ascii(4,805,19,0,-1)),small=[];
for(let z=0;z<=4;z++){
 let best=Infinity,xyz=null;
 for(const o of menu(S,1)){
  const v=mod(129-o.o,S.A),p=Math.floor(v/S.s),t=v%S.s,
   N=z?4*z-p-Math.floor((t+19*z)/S.s):0,b=z?(t+19*z)%S.s:v;
  const Y=S.a+8*(o.o+N*S.w+b*S.B);
  if(Y<best){best=Y;xyz={o:o.o,N,b};}
 }
 small.push({z,best,xyz});
}
ok(small[4].best===26173007&&small.slice(0,4).every(x=>x.best>small[4].best),"literal true fourth wind below all physically smaller winds",small);
console.log(JSON.stringify({a,short,comm,late,small}));
