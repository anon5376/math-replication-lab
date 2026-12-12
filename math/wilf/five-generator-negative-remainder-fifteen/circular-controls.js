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


const q=(a,b=1n)=>[BigInt(a),BigInt(b)],add=(a,b)=>[a[0]*b[1]+a[1]*b[0],a[1]*b[1]],mul=(a,b)=>[a[0]*b[0],a[1]*b[1]],div=(a,b)=>[a[0]*b[1],a[1]*b[0]],lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
const sum=(...a)=>a.reduce(add,q(0)),C=q(134,3);
let rational=0;
for(const [n,z] of [[2,521],[3,535],[4,552]]){
 const N=q(n),Z=q(z),eta=sum(q(37,12),q(2*n,9)),geo=sum(q(72),q(64*n,9),div(mul(q(240),mul(eta,eta)),Z)),coef=sum(q(20),q(60,z));
 function price(w){return sum(mul(coef,sum(w,q(2),div(q(1),w))),mul(q(50),sum(q(1),w)));}
 for(const [lambda,charge]of [[q(32,z),q(14,n)],[q(1),q(14,n)],[q(1),C],[q(4),C]]){
  ok(lt(sum(price(lambda),geo,charge),Z),"exact normalized circular endpoint",n,z,lambda,charge);rational++;
 }
 ok(lt(q(272+48*n+16),sum(q((3*n-2)*z,3*n),q(59*n,2))),"true heavy s1 amount",n,z);rational++;
}
ok(lt(q(584),sum(q(37*3*535,109),q(81,2))),"literal n3 augmented s3 price");rational++;
const rows=[];
for(const [R,s,e,T]of [[538,1,13,0],[544,3,9,0],[568,1,11,0],[556,5,11,0],[532,3,13,8]]){
 const W=ascii(R,s,e,T,-1),X=number(W),G=graph(X),V=actualW(X,G),K=[521n,535n,552n][Number(W.n)-2],guard=W.A>=K*W.s&&W.A*W.w>=32n*W.s*W.s*W.B;
 for(const L of [[8*X.A,8*X.B,8*X.u,X.a,X.b],[4*X.A,4*X.B,4*X.u,X.a,X.b,(X.a+X.b)/2]])for(let i=0;i<L.length;i++)ok(!represent(L[i],L.filter((_,j)=>j!==i)),"physical primitive control",R,s,e,T,L,i);
 ok(BigInt(V.W)>0n,"original source control",V);
 rows.push({R,s,e,T,guard,actual:V});
}
ok(rows.filter(r=>r.guard).length>=4,"actual examples in certified domain",rows);
console.log(JSON.stringify({rational,rows}));
