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

const ASet=[[[0,0],[1,1],[2,2]],[[0,0],[1,1],[1,2]],[[0,0],[0,1],[1,2]]];
function originalFast(S0,rStride){
 const {A,R,s,a,u,x,B}=S0,C=[];
 function prune(a){a.sort((x,y)=>x[0]-y[0]||x[1]-y[1]);const z=[];let v=Infinity;for(const [k,b] of a)if(b<v){v=b;z.push(k,b);}return z;}
 function make(O,l,d,t,stride){
  const U=[],V=[];
  for(const {g,b,o} of O){
   const r=stride?l:l*s+t,v=mod(r-o,A),p=Math.floor(v/s),q=v%s,e=Math.floor((q+13)/s),n1=R-p-e,b1=(q+13)%s,z=s<13?1:Math.ceil((s-q)/13),n2=R*z-p-Math.floor((q+13*z)/s),b2=(q+13*z)%s;
   U.push([g,b+v*B]);
   if(stride){U.push([g+4*n1,b+b1*B]);V.push([g+4*n2,b+b2*B]);}
   else if(s<13){for(let j=1;j<=s;j++)V.push([g+4*(R*j-p-Math.floor((q+13*j)/s)),b+((q+13*j)%s)*B]);}else V.push([g+4*n1,b+b1*B],[g+4*n2,b+b2*B]);
  }
  return {U:prune(U),V:prune(V),d};
 }
 for(let i=0;i<3;i++){
  const O=ASet[i].flatMap(([L,X])=>[0,1].flatMap(j=>[0,1,2,3].map(k=>{const g=L+k,b=j*u-X*x;return {g,b,o:mod(g*a+b,A)};}))),V=[];
  if(rStride){
   const cuts=[...new Set([0,A,...O.flatMap(z=>Array.from({length:Math.floor((A-1)/s)+1},(_,j)=>[j*s,j*s+s-13]).flat().filter(x=>x<A).map(x=>mod(z.o+x,A)))])].sort((a,b)=>a-b);
   for(let z=0;z+1<cuts.length;z++)for(let f=0;f<13;f++){const l=cuts[z]+f,h=cuts[z+1]-1;if(l<=h)V.push(make(O,l,Math.floor((h-l)/13),0,true));}
  }else{
   for(let t=0;t<s;t++){
    const n=Math.max(0,Math.floor((A-1-t)/s)+1),cuts=[...new Set([0,n,...O.map(v=>Math.min(n,Math.max(0,Math.ceil((v.o-t)/s))))])].sort((a,b)=>a-b);
    for(let z=0;z+1<cuts.length;z++)V.push(make(O,cuts[z],cuts[z+1]-cuts[z]-1,t,false));
   }
  }
  C.push(V);
 }
 return function(S){
  const up=(rStride?13:s)*B,dn=-(rStride?R:1)*S.w,D=up-dn;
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


const sn=S=>Object.fromEntries(Object.keys(S).map(k=>[k,Number(S[k])]));

const o=(v,...x)=>{if(!v)throw Error(JSON.stringify(x,(_,v)=>typeof v==="bigint"?v.toString():v))};
const J=(R,s)=>((R-1)*s-21)/3; // total j count 4*x
function circuit(R,s,j){
 const r=BigInt(R),q=BigInt(s),A=r*q-13n,B=8n*A+1n,w=(65n+8n*BigInt(j))*A-q;
 return A>=660n*q&&(183n*w>=8n*q*B||A*w>=32n*q*q*B);
}
function transfer(R,s,j){
 if(s<360)return false;
 const r=BigInt(R),q=BigInt(s),A=r*q-13n,B=8n*A+1n,w=(65n+8n*BigInt(j))*A-q;
 if(7n*w>=104n*B)return 8n*q*B+r*(w<q*B?w:q*B)>=19936n*B;
 return (8n*q*B+r*w-19936n*B)*r*w>=(416n*B-28n*w)*(q*B+(4n*r+3n)*w);
}
function cut(fn,R,s,M){
 let a=0,b=M;while(a<b){const j=(a+b)>>1;if(fn(R,s,j))b=j;else a=j+1;}
 o(!a||!fn(R,s,a-1),"last before cut",R,s,a); o(a===M||fn(R,s,a),"first cut",R,s,a);
 return a;
}
function row(R,s){
 const M=J(R,s);o(Number.isInteger(M)&&M>=4,"physical exact j",R,s,M);
 const c=cut(circuit,R,s,M),t=cut(transfer,R,s,M),n=Math.min(c,t);
 return {R,s,M,n,circ:M-c,ideal:c-n};
}
function bounds(lo,hi){
 let widths=0,leftwidths=0,total=0n,residual=0n,circ=0n,ideal=0n,smax=0,largest=null;
 const rows=[];
 for(let R=lo;R<=hi;R+=6){
  let w=0,r=0,rr=0,ll=0,cc=0,tt=0;
  for(let s=(R-1)%8;s<=3817;s+=8)if((R-1)*s>=33){
   const a=row(R,s); widths++;w++;total+=BigInt(a.M);rr+=a.M;circ+=BigInt(a.circ);cc+=a.circ;ideal+=BigInt(a.ideal);tt+=a.ideal;
   if(a.n){leftwidths++;r++;residual+=BigInt(a.n);ll+=a.n;smax=Math.max(smax,s);if(largest===null||a.n>largest.n)largest=a;}
  }
  rows.push({R,widths:w,leftwidths:r,total:rr,residual:ll,circ:cc,ideal:tt});
 }
 o(total===residual+circ+ideal,"disjoint price totals",total,residual,circ,ideal);
 return {widths,leftwidths,total,residual,circ,ideal,smax,largest,rows};
}

function directAspect(R,which=typeof frontier==="function"?frontier:row){
 let tested=0,checks=0,leftWidths=0,widths=0,count=0,closed=0,minimum=null,location=null,maxCap=0n,maxSum=0n;
 let rawGraph=[];
 for(let s=(R-1)%8;s<=3817;s+=8)if((R-1)*s>=33){
  widths++; const z=which(R,s),S=ascii(R,s,13,0,-1),I=z.ranges??(z.n?[[0,z.n]]:[]);if(!I.length)continue;
  leftWidths++;const D=ascii(R,s,13,2*(I.at(-1)[1]-1),-1),tiny=s<13;
  const rays=BigInt(R)*(tiny?S.s:CL(S.s,13n))+1n,cap=rays*D.w+(S.s+1n)*S.B+5n*D.a+S.u,sum=BigInt(Math.max(R,Math.ceil(s/13))+1)*S.A*S.B;
  ok(4n*cap<2n**53n&&sum<5n*10n**15n,"safe exact Number arithmetic and small accumulation",R,s,cap,sum);
  maxCap=mx(maxCap,cap);maxSum=mx(maxSum,sum);
  const Q=I.map(([l,h])=>[l,h-1]),run=originalFast(sn(S),s>=13*R),memo=new Map();
  const m=(j)=>{
   if(!memo.has(j)){
    const D=ascii(R,s,13,2*j,-1),v=run(sn(D));memo.set(j,v);tested++;
    if((leftWidths===1||s%131===1||s%13===0&&checks<4)&&j===I[0][0]){
     const B=tiny?actualW(sn(D)):corridor(D);
     ok(v.F+1===Number(tiny?B.F+1:B.C)&&v.g===BigInt(B.g)&&v.W===BigInt(B.W),"independent full-precision physical differential",R,s,j,v,B);checks++;
    }
   }
   return memo.get(j);
  };
  let expect=0,lcount=0,lmin=null,loc=null;
  for(const [l,h]of Q)expect+=h-l+1;
  while(Q.length){
   const [l,h]=Q.pop(),A=m(l),B=m(h),cross=4n*BigInt(A.F+1)-5n*B.g;
   if(cross>0n){lcount+=h-l+1;closed++;if(lmin===null||cross<lmin){lmin=cross;loc=[R,s,2*l,2*h];}}
   else{ok(l<h,"literal singleton would not be strictly positive",R,s,l,A);const q=(l+h)>>1;Q.push([l,q],[q+1,h]);}
  }
  ok(expect===lcount,"exact disjoint raw prefix certificate",R,s,expect,lcount);count+=lcount;
  rawGraph.push([lmin,loc]);if(minimum===null||lmin<minimum){minimum=lmin;location=loc;}
 }
 rawGraph.sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);
 const audit=[];for(const [m,[R,s,l,h]]of rawGraph.slice(0,8)){
  const L=actualW(sn(ascii(R,s,13,l,-1))),H=actualW(sn(ascii(R,s,13,h,-1)));
  ok(4n*BigInt(L.F+1)-5n*BigInt(H.g)===m,"literal original graph minima",R,s,l,h,L,H,m);
  audit.push({R,s,l,h,m,lower:L,upper:H});
 }
 return {R,widths,leftWidths,count,closed,tested,checks,minimum,location,maxCap,maxSum,audit};
}
if(typeof module!=="undefined")module.exports={directAspect,how};
