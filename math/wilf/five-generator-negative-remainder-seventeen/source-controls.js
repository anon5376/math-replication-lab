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
 const S=ascii(R,s,17,T,-1),X=number(S),{A,B,x,u,a,b,m}=X,P=[m,8*B,8*u,a,b],Q=[4*A,4*B,4*u,a,b,(a+b)/2];
 for(const L of [P,Q])for(let i=0;i<L.length;i++)ok(!represent(L[i],L.filter((_,j)=>j!==i)),"bounded primitive",R,s,T,L,i);
 const fake=3*B+T*A+3*x,G=gcd(gcd(gcd(gcd(m,8*B),8*u),fake),5*fake-8*x);
 ok(G>1&&fake%2===0,"fake n3 is nonnumerical",R,s,T,fake,G);
 const D=graph(X),actual=actualW(X,D);return {S,X,P,Q,D,actual,G};
}
function windCheck(R,s,T){
 const L=lit(R,s,T),{S,X,D}=L;
 const E=17;let wrong15=0,wrongNoB=0,wrongOnly1=0,best15=null,bestB=null,best2=null;
 const mod2=(x,y)=>(x%y+y)%y;
 const P=s/gcd(s,E); 
 for(let t=0;t<8;t++)for(let r=0;r<X.A;r++){
   let best=null,fake15=null,bare=null,one=null;
   for(const o of menu(X,t)){
     const v=mod2(r-o.o,X.A),p=Math.floor(v/s),q=v%s;
     const put=(z,E)=>{const N=z*R-p-Math.floor((q+E*z)/s),b=(q+E*z)%s;return {z,N,b,y:o.o+N*X.w+b*X.B,physical:v+N*s-z*X.A===b,origin:o};}
     const pure={z:0,N:0,b:v,y:o.o+v*X.B,physical:true,origin:o};
     const first=put(1,E);if(!one||Math.min(first.y,pure.y)<one.y)one=first.y<pure.y?first:pure;
     if(!best||pure.y<best.y)best=pure;
     if(!fake15||pure.y<fake15.y)fake15=pure;if(!bare||pure.y<bare.y)bare=pure;
     for(let z=1;z<=P;z++){
       const h=put(z,E);ok(h.N>=1&&h.physical,"literal 17 identity",S,r,t,o,h);
       if(h.y<best.y)best=h;if(h.y-h.b*X.B<bare.y)bare={...h,y:h.y-h.b*X.B};
     }
     for(let z=1;z<=s/gcd(s,15);z++){const h=put(z,15);if(h.y<fake15.y)fake15=h;}
   }
   const base=t*X.a,Y=base+8*best.y;ok(D[mod2(base+8*r*X.B,X.m)]===Y,"independent literal Dijkstra",R,s,T,t,r,best,Y);
   for(const [name,bad]of [["15",fake15],["noB",bare],["one",one]])if(bad.y!==best.y){
     const rec={t,r,best,bad,Y,fake:base+8*bad.y,d:Math.abs(Y-(base+8*bad.y))};
     if(name==="15"){wrong15++;if(!best15||rec.d>best15.d)best15=rec;}
     else if(name==="noB"){wrongNoB++;if(!bestB||rec.d>bestB.d)bestB=rec;}
     else{wrongOnly1++;if(!best2||rec.d>best2.d)best2=rec;}
   }
 }
 for(const W of [best15,bestB,best2])if(W)ok(direct(X,W.Y)&&!direct(X,W.Y-X.m),"literal membership predecessor gap",R,s,T,W);
 return {R,s,T,P:L.P,Q:L.Q,fakeGCD:L.G,actual:L.actual,wrong15,wrongNoB,wrongOnly1,best15,bestB,best2};
}

function later(R,s,T){
 const S0=ascii(R,s,17,T,-1),S=number(S0),X=graph(S),A=S.A;let changed=0,head=null,small=null,positiveB=null;
 for(const t of [1,4,7]){
   let HC=-Infinity, rec=null;
   for(let r=0;r<A;r++){
     let exact=Infinity,first=Infinity,arg=null;
     for(const {o,j,i,k}of menu(S,t)){
       const v=mod(r-o,A),p=Math.floor(v/s),q=v%s,z0=Math.ceil((s-q)/17),l1=o+(R-p-Math.floor((q+17)/s))*S.w+((q+17)%s)*S.B,N2=R*z0-p-Math.floor((q+17*z0)/s),b2=(q+17*z0)%s,l2=o+N2*S.w+b2*S.B,lp=o+v*S.B;
       first=Math.min(first,l1,lp);const y=Math.min(l1,l2,lp);if(y<exact){exact=y;arg={o,j,i,k,z:y===lp?0:y===l1?1:z0,b:y===l2?b2:null,N:y===l2?N2:null};}
     }
     const Y=t*S.a+8*exact,a=mod(t*S.a+8*r*S.B,S.m);
     ok(X[a]===Y,"fast 17 exact true graph",R,s,T,t,r,Y,X[a],arg);
     if(first>exact){changed++;const q={Y,r,t,arg,first:t*S.a+8*first};if(!head||q.first-q.Y>head.first-head.Y)head=q;if(!small)small=q;if(arg.b>0&&!positiveB)positiveB=q;}
     if(Y>HC){HC=Y;rec={Y,r,t,arg};}
   }
 }
 if(head)ok(direct(S,head.Y)&&!direct(S,head.Y-S.m),"multiwind literal original gap",R,s,T,head);
 return {R,s,T,changed,head,small,positiveB,actual:actualW(S,X)};
}

const s0=windCheck(4,15,0),s1=windCheck(46,17,0),outside=windCheck(46,1,6),s2=later(4,807,0);
ok(s0.actual.W==="61438"&&s1.fakeGCD===2&&s1.wrong15===1768&&s1.wrongNoB===1848&&s1.bestB.Y===2167280&&s1.bestB.best.b===8,"negative-seventeen original source and true eight-B word",s0,s1);
ok(s2.changed===1249&&s2.positiveB.arg.z===3&&s2.positiveB.arg.b===1&&s2.positiveB.Y===31726585,"true higher wind with indispensable B",s2);
const X=ascii(46,1,17,6,-1);ok(3n*X.w>(X.R+2n)*X.s*X.B,"outside physical ideal price at tiny admissible width",X);
const foil=number(ascii(4,807,17,0,-1)),prices=[];
for(let z=0;z<=3;z++){
 let best=Infinity,words=[];
 for(const o of menu(foil,1)){
  const v=mod(163-o.o,foil.A),p=Math.floor(v/foil.s),t=v%foil.s;
  const N=z?4*z-p-Math.floor((t+17*z)/foil.s):0,b=z?(t+17*z)%foil.s:v;
  const Y=foil.a+8*(o.o+N*foil.w+b*foil.B);
  if(Y<best){best=Y;words=[];}if(Y===best)words.push({N,b,o:o.o});
 }
 prices.push({z,best,words});
}
ok(prices[3].best===31726585&&prices[0].best>prices[3].best&&prices[1].best>prices[3].best&&prices[2].best>prices[3].best,"true third wind strictly beats all smaller winds",prices);
console.log(JSON.stringify({s0,s1,outside,s2,thirdWindProof:prices}));
