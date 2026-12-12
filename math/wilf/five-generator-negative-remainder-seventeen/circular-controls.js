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



const q=(a,b=1n)=>[BigInt(a),BigInt(b)],add=(a,b)=>[a[0]*b[1]+a[1]*b[0],a[1]*b[1]],neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>[a[0]*b[0],a[1]*b[1]],div=(a,b)=>[a[0]*b[1],a[1]*b[0]],lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
const sum=(...a)=>a.reduce(add,q(0));let rational=0;
for(const [n,z,k1,k2] of [[2,488,81,20],[3,500,25,6],[4,494,4,1]]){
 const Z=q(z),k=q(k1,k2),u=sum(q(4,3),q(2*n,9)),geo=sum(mul(q(32),u),div(mul(q(240),mul(u,u)),Z)),coef=sum(q(20),q(60,z)),k0=lt(k,q(4*n,3))?q(4*n,3):k;
 function price(w){return sum(mul(coef,sum(w,q(2),div(q(1),w))),mul(q(50),sum(q(1),w)));}
 function other(w){return div(sum(mul(q(26),sum(q(1),w)),mul(q(2),sum(q(1),div(q(1),w)))),q(3));}
 for(const [lambda,charge]of [[q(32,z),q(14,n)],[q(1),q(14,n)],[q(1),other(q(1))],[k,other(k)]]){
  ok(lt(sum(price(lambda),geo,charge),Z),"true circular endpoint",n,z,lambda,charge);rational++;
 }
 ok(lt(q(272+48*n+16),sum(q((3*n-2)*z,3*n),q(59*n,2))),"s=1 exact smaller-side forward ray",n,z);rational++;
 ok(lt(q(440+48*n+48),sum(sub(q(3*z),div(q(8*z),k0)),mul(q(177,8),k0))),"s=3 actual first-side forward ray",n,z,k0);rational++;
 ok(lt(q(252*5+144*n+564,5),Z),"s>=5 canonical heavy guard",n,z);rational++;
}
function geom(X){
 const {A,s,n,w,B}=X,D=14*s+8*n+6;
 for(const t of [1,4,7]){
  const a=menu(X,t),all=[...new Set(a.map(x=>mod(x.o,A)))].sort((a,b)=>a-b),sub=[...new Set(a.filter(x=>x.i===0).map(x=>mod(x.o,A)))].sort((a,b)=>a-b);
  const gap=xs=>xs.map((r,j)=>(xs[j+1]??xs[0]+A)-r),g=gap(sub),mx=Math.max(...gap(all));
  ok(sub.length===12&&12*mx>=A-D&&g.reduce((x,y)=>x+y,0)===A&&g.reduce((x,y)=>x+(12*y-A)**2,0)<=12*D*D,"literal circular all/subset safe geom",X,t,g,mx,D);
 }
}
const rows=[];
for(const [R,s,e,T]of [[514,1,13,0],[514,3,15,0],[514,3,15,2],[520,3,17,0],[514,5,17,0],[514,145,13,2],[514,243,15,8]]){
 const W=ascii(R,s,e,T,-1),X=number(W),G=graph(X),V=actualW(X,G),K=[488n,500n,494n][Number(W.n)-2],guard=W.A>=K*W.s&&W.A*W.w>=32n*W.s*W.s*W.B;
 ok(guard&&W.A<[521n,535n,552n][Number(W.n)-2]*W.s,"inside new, not older zeta bound",R,s,e,T,V);
 geom(X);
 for(const L of [[8*X.A,8*X.B,8*X.u,X.a,X.b],[4*X.A,4*X.B,4*X.u,X.a,X.b,(X.a+X.b)/2]])for(let i=0;i<L.length;i++)ok(!represent(L[i],L.filter((_,j)=>j!==i)),"physical primitive control",R,s,e,T,L,i);
 ok(BigInt(V.W)>0n,"original source control",V);rows.push({R,s,e,T,actual:V});
}
console.log(JSON.stringify({rational,rows}));
