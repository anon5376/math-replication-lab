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
 ok(R%6n===4n&&e===17n&&sign===-1n&&((R-1n)*s-17n)%8n===4n,"literal negative-seventeen source congruences",R,s,e,T,sign);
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


const PP=[1n,4n,7n],CC=[2n,3n,3n];
const AS=[[[0,0],[1,1],[2,2]],[[0,0],[1,1],[1,2]],[[0,0],[0,1],[1,2]]];
const N=S=>Object.fromEntries(Object.keys(S).map(k=>[k,Number(S[k])]));
const pgcd=(a,b)=>b?pgcd(b,a%b):a;
function prepare(S){
 const {R,s,A,a,B,u,x,w}=S,e=S.e;
 const all=AS.map(g=>g.flatMap(([l,x0])=>[0,1].flatMap(i=>[0,1,2,3].map(k=>{
  const L=BigInt(l+k),d=BigInt(i)*u-BigInt(x0)*x,p=MD(L*a+d,A);
  return {L,d,p,i};
 }))));
 return function(S){
  const {a,w,m}=S,den=s*B+w,cell=[];
  let mean=0n,head=null,where=null;
  for(let z=0;z<3;z++){
   const G=all[z],T=PP[z],K=CC[z]; let sum=null;
   for(const wide of [false,true]){
    const byPos=new Map();
    for(const o of G)if(wide||o.i===0){
     const price=o.L*a+o.d; if(!byPos.has(o.p)||byPos.get(o.p)>price)byPos.set(o.p,price);
    }
    const E=[...byPos.entries()].sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);let acc=0n,best=null;
    for(let i=0;i<E.length;i++){
     const [p,l]=E[i],[q,h]=E[(i+1)%E.length],g=q-p+(i+1===E.length?A:0n);
     ok(g>0n,"ordered actual circular gap",S,z,p,q,g);
     if(best===null||g>best.g)best={p,l,h,g};
     const y0=clip(CF(g*w+s*(h-l),den)+1n,0n,g),M=g-y0,Q=M/s,r=M%s;
     const zN=s*Q*(Q+1n)/2n+(Q+1n)*r,zB=s*zN-M*(M+1n)/2n;
     ok(zB>=0n,"actual B-filler arithmetic",S,z,g,M,Q,r,zB);
     acc+=y0*l+B*y0*(y0-1n)/2n+M*h+zN*w+zB*B;
    }
    sum=sum===null?acc:mn(sum,acc);
    const {p,l,h,g}=best;
    const b=clip(CF(g*w+s*(h-l),den),0n,g-1n),c=clip(CF(g*w,den),0n,g-1n);
    for(const d of ints([b,mn(b+1n,g-1n),c,mn(c+1n,g-1n)])){
     const r=MD(p+d,A);let y=null;
     for(const o of G){
      const v=MD(r-o.p,A),q=v/s,t=v%s;
      let cost=v*B;
      if(s>=e){
       ok((R-1n)*w>(e-1n)*B,"physical price domination of later fine crossings",S);
       for(const z of [1n,CL(s-t,e)]){
        const N=R*z-q-(t+e*z)/s,b=(t+e*z)%s;
        cost=mn(cost,N*w+b*B);
       }
      }else for(let z=1n;z<=1n;z++){
       const N=R*z-q-(t+e*z)/s,b=(t+e*z)%s;
       cost=mn(cost,N*w+b*B);
      }
      const Z=o.L*a+o.d+cost;y=y===null?Z:mn(y,Z);
     }
     const Y=T*a+8n*y;if(head===null||Y>head){head=Y;where={T,r,Y};}
    }
   }
   ok(sum!==null,"actual mean section",S,z);mean+=K*sum;
  }
  const M=28n*A*a+8n*mean,gn=2n*M-m*(m-1n);
  ok(gn%(2n*m)===0n,"literal upper representatives span the original residues",S,gn);
  return {c:head-m+1n,g:gn/(2n*m),where};
 };
}
const ASet=[[[0,0],[1,1],[2,2]],[[0,0],[1,1],[1,2]],[[0,0],[0,1],[1,2]]];
function originalFast(S0,rStride){
 const {A,R,s,a,u,x,B}=S0,C=[];
 function prune(a){a.sort((x,y)=>x[0]-y[0]||x[1]-y[1]);const z=[];let v=Infinity;for(const [k,b] of a)if(b<v){v=b;z.push(k,b);}return z;}
 function make(O,l,d,t,stride){
  const U=[],V=[];
  for(const {g,b,o} of O){
   const r=stride?l:l*s+t,v=mod(r-o,A),p=Math.floor(v/s),q=v%s,e=Math.floor((q+17)/s),n1=R-p-e,b1=(q+17)%s,z=s<17?1:Math.ceil((s-q)/17),n2=R*z-p-Math.floor((q+17*z)/s),b2=(q+17*z)%s;
   U.push([g,b+v*B]);
   if(stride){U.push([g+4*n1,b+b1*B]);V.push([g+4*n2,b+b2*B]);}
   else if(s<17){V.push([g+4*n1,b+b1*B]);}else V.push([g+4*n1,b+b1*B],[g+4*n2,b+b2*B]);
  }
  return {U:prune(U),V:prune(V),d};
 }
 for(let i=0;i<3;i++){
  const O=ASet[i].flatMap(([L,X])=>[0,1].flatMap(j=>[0,1,2,3].map(k=>{const g=L+k,b=j*u-X*x;return {g,b,o:mod(g*a+b,A)};}))),V=[];
  if(rStride){
   const cuts=[...new Set([0,A,...O.flatMap(z=>Array.from({length:Math.floor((A-1)/s)+1},(_,j)=>[j*s,j*s+s-17]).flat().filter(x=>x<A).map(x=>mod(z.o+x,A)))])].sort((a,b)=>a-b);
   for(let z=0;z+1<cuts.length;z++)for(let f=0;f<17;f++){const l=cuts[z]+f,h=cuts[z+1]-1;if(l<=h)V.push(make(O,l,Math.floor((h-l)/17),0,true));}
  }else{
   for(let t=0;t<s;t++){
    const n=Math.max(0,Math.floor((A-1-t)/s)+1),cuts=[...new Set([0,n,...O.map(v=>Math.min(n,Math.max(0,Math.ceil((v.o-t)/s))))])].sort((a,b)=>a-b);
    for(let z=0;z+1<cuts.length;z++)V.push(make(O,cuts[z],cuts[z+1]-cuts[z]-1,t,false));
   }
  }
  C.push(V);
 }
 const fun=function(S){
  const up=(rStride?17:s)*B,dn=-(rStride?R:1)*S.w,D=up-dn;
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
 }; fun.maxSpan=C.reduce((a,z)=>z.reduce((b,q)=>Math.max(b,q.d+1),a),0);return fun;
}


const sn=S=>Object.fromEntries(Object.keys(S).map(k=>[k,Number(S[k])]));
function pure(S){
 const {A,m,B,w,a,u,x}=S;let H=0n,sum=0n,unweighted=0n,yes=true;
 for(let t=0;t<3;t++){
  const O=AS[t].flatMap(([l,d])=>[0n,1n].flatMap(i=>[0n,1n,2n,3n].map(k=>{
   const o=(BigInt(l)+k)*a+i*u-BigInt(d)*x;return {o,p:MD(o,A)};
  })));
  const P=ints(O.map(x=>x.p));
  let sm=0n,M=null;
  for(let j=0;j<P.length;j++){
   const r=P[j],g=(j===P.length-1?P[0]+A:P[j+1])-r;
   const z=O.map(x=>x.o+MD(r-x.p,A)*B).reduce(mn),hi=z+(g-1n)*B;
   sm+=g*(z+hi)/2n;M=M===null?hi:mx(M,hi);unweighted=mx(unweighted,g*B);
  }
  yes&&=M<=w-x;H=mx(H,PP[t]*a+8n*M);sum+=CC[t]*sm;
 }
 const orig=28n*A*a+8n*sum,gn=2n*orig-m*(m-1n);
 ok(gn%(2n*m)===0n,"literal all pure residue reps",S,orig);
 return {dom:yes,unweighted:unweighted<=w,C:H-m+1n,g:gn/(2n*m)};
}
module.exports={mx,CL,prepare,how,ascii,ok,corridor,actualW,toN:N,originalFast,sn,pure,graph,direct};