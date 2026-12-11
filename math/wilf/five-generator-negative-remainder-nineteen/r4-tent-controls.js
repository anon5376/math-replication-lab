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
function corridor(S,force="auto"){
 const {R,s,e,T,sign,n,A,J,x,B,u,Z,p,h,a,b,w,m}=S;
 const heavy=sign===1n&&w>=s*B;
 ok(e>=1n&&e<=s&&((sign===-1n&&(R-1n)*w>(e-1n)*B)||(sign===1n&&(heavy||(R+1n)*w>(e-1n)*B))),"physical rail pricing",S);
 const byFine=force==="fine"||(force==="auto"&&s<=R*e);
 let visited=0n,total=0n; const rows=[];
 function exactGroup(t){
  const fs=t===1n?[0n,h,2n*h]:t===4n?[0n,h,p]:[0n,-x,p];
  const starts=fs.flatMap(f=>[0n,1n].flatMap(i=>[0n,1n,2n,3n].map(k=>{let o=f+i*u+k*a;return [o,MD(o,A)];})));
  let H=null,sm=0n,covered=0n,cells=0n;
  function line(r,sizes){
   const N=sizes,up=byFine?(sign===1n&&!heavy?w:s*B):e*B,down=byFine?-w:-R*w;
   let U=null,V=null;
   const higher=y=>{if(U===null||y<U)U=y;},lower=y=>{if(V===null||y<V)V=y;};
   for(const [o,rr] of starts){
    const v=MD(r-rr,A),p0=v/s,t0=v%s,z=CL(s-t0,e);
    if(sign===-1n){
     const N1=R-p0-(t0+e)/s,b1=(t0+e)%s,N2=R*z-p0-1n,b2=(t0+e*z)%s;
     ok(N1>=1n&&N2>=1n&&v+N1*s-A===b1&&v+N2*s-z*A===b2,"negative physical starts",S,r,o);
     higher(o+v*B);
     if(byFine)lower(o+N1*w+b1*B);else higher(o+N1*w+b1*B);
     lower(o+N2*w+b2*B);
    }else if(heavy)higher(o+v*B);
    else{
     const N2=R*z+p0+1n,b2=(t0+e*z)%s;
     ok(v+z*A-N2*s===b2,"positive physical seam",S,r,o);
     higher(o+p0*w+t0*B);
     if(byFine)higher(o+N2*w+b2*B);else lower(o+N2*w+b2*B);
    }
   }
   function add(n,k,q,d){
    if(n===0n)return;
    const f=q+k*d,l=f+(n-1n)*d;
    sm+=n*(f+l)/2n;const h=mx(f,l);if(H===null||h>H)H=h;
   }
   const cut=V===null?N:U===null?0n:clip(CF(V-U,up-down)+1n,0n,N);
   add(cut,0n,U,up);add(N-cut,cut,V,down);
   covered+=N;cells++;
  }
  if(byFine){
   for(let ft=0n;ft<s;ft++){
    const qLast=CF(A-1n-ft,s)+1n;
    if(qLast<=0n)continue;
    const cuts=ints([0n,qLast,...starts.map(([o,r])=>clip(CL(r-ft,s),0n,qLast))]);
    for(let i=1;i<cuts.length;i++)line(cuts[i-1]*s+ft,cuts[i]-cuts[i-1]);
   }
  }else{
   const raw=[0n,A];
   for(const [o,r] of starts)for(let i=0n;i<A;i+=s){
    raw.push(MD(r+i,A));if(sign===-1n&&i+s-e<A)raw.push(MD(r+i+s-e,A));
   }
   const cuts=ints(raw);
   for(let i=1;i<cuts.length;i++)for(let r=cuts[i-1];r<mn(cuts[i],cuts[i-1]+e);r++){
    line(r,CF(cuts[i]-1n-r,e)+1n);
   }
  }
  ok(covered===A,"exact whole original group",S,t,covered,A);visited+=cells;
  return {H,sm,cells};
 }
 for(const t of [1n,4n,7n])rows.push(exactGroup(t));
 const C=1n+rows.reduce((H,x,i)=>mx(H,[1n,4n,7n][i]*a+8n*x.H),0n)-m,sum=28n*A*a+8n*(2n*rows[0].sm+3n*rows[1].sm+3n*rows[2].sm),gn=2n*sum-m*(m-1n),g=gn/(2n*m);
 ok(gn%(2n*m)===0n,"exact genus");
 return {mode:byFine?"fine":"stride",C,g,W:4n*C-5n*g,visited,rows};
}
const how=x=>JSON.stringify(x,(_,q)=>typeof q==="bigint"?q.toString():q);


const CT=[
 {L:[0,1],U:[1,3],SA:182,SB:0,i:0,j:1,h:[3,0],margin:[7320,0],pen:5760},
 {L:[1,3],U:[1,1],SA:170,SB:4,i:0,j:7,h:[3,0],margin:[10920,-1200],pen:5760},
 {L:[1,1],U:[2,1],SA:132,SB:42,i:0,j:7,h:[2,1],margin:[-2640,12360],pen:5760}
], counts=[2,3,3],phase=[1,4,7],labels=[[[0,0],[2,1],[4,2]],[[0,0],[2,1],[1,1]],[[0,0],[-1,0],[1,1]]];
const lineAt=(k,j)=>labels[k].flatMap(([f,l])=>[0,1].flatMap(i=>[0,1,2,3].flatMap(m=>{
 const u=mod(j-(3*m+6*i+f+2*i),16),p=Math.floor(u/4),t=u%4;
 return [[l+m,t+4*p],[l+m+4*(4-p),t]];
})));
function testModel(){
 let nraw=0,n=0;
 for(const z of CT){
  const {L,U,SA,SB,i,j,h,margin}=z,M=[L[0]+U[0],L[1]+U[1]];
  let X=0,Y=0;
  for(let k=0;k<3;k++)for(let h0=0;h0<16;h0++){
   const Z=lineAt(k,h0).sort((x,y)=>(x[0]-y[0])*M[0]+(x[1]-y[1])*M[1]),[a,b]=Z[0];
   for(const [q,r]of Z)for(const [w,e] of [L,U]){ok((a-q)*w+(b-r)*e<=0,"ideal all-start enclosing affine line",z,k,h0,a,b,q,r,w,e);n++;}
   X+=counts[k]*a;Y+=counts[k]*b;nraw++;
   if(k===i&&h0===j)ok(a===h[0]&&b===h[1],"literal ideal chosen head",z,k,h0,a,b);
  }
  ok(X===SA&&Y===SB,"ideal mean",z,X,Y);
  const D=30720-z.pen,den=3840,ca=-16800-300*SA+phase[i]*den+D*h[0],cb=-19200-300*SB-3*den/2+D*(h[1]+1);
  ok(ca===margin[0]&&cb===margin[1]&&[L,U].every(([p,q])=>ca*p+cb*q>=0),"literal score",z,ca,cb);
 }
 return {columns:nraw,comparisons:n};
}
function physicalP(S,r,t){
 const sn=Object.fromEntries(Object.keys(S).map(k=>[k,Number(S[k])])),M=menu(sn,t).map(o=>{
  const v=MD(r-BigInt(o.o),S.A),p0=v/S.s,t0=v%S.s,z2=CL(S.s-t0,S.e),N1=S.R-p0-(t0+S.e)/S.s,b1=(t0+S.e)%S.s,N2=S.R*z2-p0-1n,b2=(t0+S.e*z2)%S.s;
  return [[0n,v],[1n,b1],[z2,b2]].map(([z,b],i)=>({z,b,y:BigInt(o.o)+(i===0?0n:i===1?N1:N2)*S.w+b*S.B}));
 }).flat().sort((a,b)=>a.y<b.y?-1:a.y>b.y?1:a.z<b.z?-1:a.z>b.z?1:0);
 return M[0];
}


const rat=(a,b=1n)=>[BigInt(a),BigInt(b)],plus=(a,b)=>[a[0]*b[1]+b[0]*a[1],a[1]*b[1]],times=(a,b)=>[a[0]*b[0],a[1]*b[1]],lt=(a,b)=>a[0]*b[1]<b[0]*a[1],minus=(a,b)=>plus(a,[-b[0],b[1]]),sum=(...x)=>x.reduce(plus,rat(0));
function low(T){
 const S=ascii(4,6989,19,T,-1),{A,B,a,w,m,x,u,R,s,e}=S;ok(3n*w<=4n*e*B&&100n*w>800n*B,"true low branch",S);
 const q=19n*B+4n*w,H=rat(s*B*w,q),M=4n*w>19n*B?rat(4n*w,19n):rat(B);
 const r=s+CF(2n*s*w+q,2n*q),v=physicalP(S,r,7),Y=7n*a+8n*v.y;
 const sn=Object.fromEntries(Object.keys(S).map(k=>[k,Number(S[k])])),G=graph(sn),W=actualW(sn,G),H0=minus(H,sum(times(M,rat(43,2)),rat(4n*w+2n*x)));
 ok(!lt(rat(v.y),H0)&&BigInt(G[mod(Number(7n*a+8n*r*B),sn.m)])===Y&&direct(sn,Number(Y))&&!direct(sn,Number(Y-m)),"true low-price physical tent head, B counts and gaps",S,r,v,Y,W,H0);
 const mu=sum(rat(7n*a,2),times(rat(8),sum(times(H,rat(1,2)),times(M,rat(85,4)),times(H,rat(19,A)),rat(4n*w+19n*B+5n*a+u))));
 ok(!lt(mu,rat(2n*BigInt(W.g)+m-1n,2)),"raw original mean vs allowed later-winding tent",S,mu,W,v);
 const L=sum(rat(338n*w),times(rat(1538),M),rat((130n*19n+144n)*B,3));
 ok(lt(L,times(H,rat(12)))&&BigInt(W.W)>0n,"strict analytic tail at true low beta",S,L,H,W);
 return {T,r,Y,W:W.W,g:W.g,winning:v};
}
function high(T){
 const S=ascii(4,6989,19,T,-1),{A,B,a,w,m,x,u,R,s,e}=S,unit=s*B;ok(3n*w>4n*e*B,"true high beta branch",S);
 const t=CT.find(x=>w*BigInt(x.U[1])<=unit*BigInt(x.U[0])),H0=BigInt(t.h[0])*w+BigInt(t.h[1]+1)*unit,D=R*w;
 const r=CF(D*(BigInt(t.j+1)*s-160n)-19n*H0,4n*D),v=physicalP(S,r,phase[t.i]),Y=BigInt(phase[t.i])*a+8n*v.y;
 const sn=Object.fromEntries(Object.keys(S).map(k=>[k,Number(S[k])])),G=graph(sn),W=actualW(sn,G),den=16n*R,ideal=14n*R*w+BigInt(t.SA)*w+BigInt(t.SB)*unit+den*unit;
 ok(BigInt(G[mod(Number(BigInt(phase[t.i])*a+8n*r*B),sn.m)])===Y&&direct(sn,Number(Y))&&!direct(sn,Number(Y-m)),"true high-price physical head and period gap",S,r,Y,v,W);
 ok((v.y+2n*x)*4n*D+239n*B*D>=H0*(D-19n*B)&&(2n*BigInt(W.g)+m-1n)*8n*R<=ideal+8n*den*(80n*B+u),"guarded physical high branch",S,W,v,r,Y);
 const lo=(den*BigInt(phase[t.i])*w+128n*R*H0-5n*ideal-5160n*B*den)*w-2432n*B*H0;
 ok(lo>0n&&BigInt(W.W)*den*w>=lo,"true high branch inequality",S,W,lo);
 return {T,r,Y,W:W.W,g:W.g,winning:v};
}
const extremes=[rat(8),rat(76,3)].map(beta=>{
 const kap=times(rat(4,19),beta),P=lt(kap,rat(1))?rat(1):kap;
 const z=times(sum(times(rat(338),beta),times(rat(1538),P),rat(2614,3)),times(plus(rat(19),times(rat(4),beta)),rat(beta[1],12n*beta[0])));
 ok(lt(z,rat(6982)),"exact convex endpoint cutoff",beta,z);
 return z;});
console.log(how({model:testModel(),extremes,low:[low(0),low(34)],high:[high(36)]}));
