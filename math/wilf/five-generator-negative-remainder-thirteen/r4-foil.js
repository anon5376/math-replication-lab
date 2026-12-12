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
 {L:[0,1],U:[1,3],SA:182,SB:0,i:0,j:1,h:[3,0],margin:[-360,128],pen:8320},
 {L:[1,3],U:[1,1],SA:170,SB:4,i:0,j:7,h:[3,0],margin:[3240,-1072],pen:8320},
 {L:[1,1],U:[2,1],SA:132,SB:42,i:0,j:7,h:[2,1],margin:[4080,21768],pen:2400}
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
  const D=30720-z.pen,den=3840,ca=-16800-300*SA+phase[i]*den+D*h[0],cb=-19200-300*SB-4*den/5+D*(h[1]+1);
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
function high(s,T){
 const S=ascii(4,s,13,T,-1),{A,B,a,w,x,u,m,R}=S,unit=S.s*B,t=CT.find(x=>w*BigInt(x.U[1])<=unit*BigInt(x.U[0]));
 ok(t&&S.s>=4515n&&S.T>=8n,"true high-s",S);
 const H0=BigInt(t.h[0])*w+BigInt(t.h[1]+1)*unit,P=R*w,r=CF(P*(BigInt(t.j+1)*S.s-108n)-13n*H0,4n*P),v=physicalP(S,r,phase[t.i]),Y=BigInt(phase[t.i])*a+8n*v.y;
 const sn=Object.fromEntries(Object.keys(S).map(k=>[k,Number(S[k])])),D=graph(sn),X=actualW(sn,D),G=corridor(S),H=16n*R,upper=14n*R*w+BigInt(t.SA)*w+BigInt(t.SB)*unit+H*unit+8n*H*(56n*B+u);
 ok(D[mod(Number(Y),sn.m)]===Number(Y)&&direct(sn,Number(Y))&&!direct(sn,Number(Y-m))&&G.W.toString()===X.W,"actual original high-s gap and mean",S,X,Y);
 ok((v.y+2n*x)*4n*P+165n*B*P>=H0*(P-13n*B)&&(2n*G.g+m-1n)*8n*R<=upper,"literal actual transfer",S,X,r,Y,v);
 return {s,T,r,Y,H: X.H,F:X.F,g:X.g,W:X.W,lambda:[w,unit],chosen:t.j};
}

function low(s,T){
 const S=ascii(4,s,13,T,-1),X=Object.fromEntries(Object.keys(S).map(k=>[k,Number(S[k])])),D=graph(X),N=actualW(X,D),p=4n*S.w,q=13n*S.B;
 ok(S.s>=4515n&&T<8&&S.w>8n*S.B&&S.w<12n*S.B,"low collar scope",s,T);
 const den=q*(p+q),rhs=S.B*(3n*S.s*p*q-(2185n*p+1088n*q)*(p+q));
 ok(rhs>0n&&BigInt(N.W)*den>rhs,"positive explicit fine tent lower",s,T,N,rhs,den);
 return {s,T,W:N.W,rhs,den};
}

function oldScore(s,T){
 const S=ascii(4,s,13,T,-1), ds=S.s*S.B;
 let ms=0n,mh=null,at=null;const counts=[2n,3n,3n],phase=[1n,4n,7n],den=64n*ds;
 for(let i=0;i<3;i++)for(let r=0;r<16;r++){
  const W=lineAt(i,r).map(([a,b])=>BigInt(a)*S.w+BigInt(b)*ds).reduce(mn);
  ms+=counts[i]*W;
  const head=(phase[i]*S.w)*64n+304n*(W+ds);
  if(mh===null||head>mh){mh=head;at=[i,r];}
 }
 const numer=mh-280n*S.w-5n*ms-320n*ds;
 const D=graph(Object.fromEntries(Object.keys(S).map(k=>[k,Number(S[k])]))),Z=actualW(Object.fromEntries(Object.keys(S).map(k=>[k,Number(S[k])])),D);
 const L=high(s,T);
 ok(numer<0n&&L.W===Z.W&&BigInt(L.W)>0n,"fresh exact e13 old score failure",s,T,numer,den,at,L);
 return {s,T,numer,den,at,actual:Z,newWitness:[L.r,L.Y]};
}
console.log(how(oldScore(4515,8)));
