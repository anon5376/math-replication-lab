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
      }else for(let z=1n,P=s/pgcd(s,e);z<=P;z++){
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
function checks(){
 const rows=[];
 for(const [R,s,T,raw]of [[10,9,0,true],[22,13,0,true],[10,265,0,true],[238,93,82,true],[238,93,92,true],[106,353,704,true],[658,353,14,false],[1498,377,0,false]]){
  const S=ascii(R,s,13,T,-1),D=prepare(S)(S),X=N(S);
  const Y=s<13?actualW(X):corridor(S),C=BigInt(s<13?Y.F+1:Y.C),g=BigInt(Y.g);
  ok(D.c<=C&&D.g>=g,"actual physical bound, no ideal replacement",S,D,C,g);
  const {r,T:p,Y:head}=D.where;
  if(raw){const G=graph(X),W=actualW(X,G),rr=Number(MD(p*S.a+8n*r*S.B,S.m));
   ok(BigInt(W.g)===g&&BigInt(W.F+1)===C&&BigInt(G[rr])===head&&direct(X,Number(head))&&!direct(X,Number(head-S.m)),"literal original graph and previous period",S,D,W,rr);
  }
  rows.push({R,s,T,W:4n*C-5n*g,C,g,bound:4n*D.c-5n*D.g,cert:D});
 }
 return rows;
}
if(typeof module!=="undefined")module.exports={prepare,checks,how,ascii,ok,corridor,actualW,toN:N};

if(typeof require==='function'&&require.main===module)console.log(how(checks()));
