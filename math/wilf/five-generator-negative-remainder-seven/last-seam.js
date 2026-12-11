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
   const r=stride?l:l*s+t,v=mod(r-o,A),p=Math.floor(v/s),q=v%s,e=Math.floor((q+7)/s),n1=R-p-e,b1=(q+7)%s,z=s<7?1:Math.ceil((s-q)/7),n2=R*z-p-Math.floor((q+7*z)/s),b2=(q+7*z)%s;
   U.push([g,b+v*B]);
   if(stride){U.push([g+4*n1,b+b1*B]);V.push([g+4*n2,b+b2*B]);}
   else if(s<7){for(let j=1;j<=s;j++)V.push([g+4*(R*j-p-Math.floor((q+7*j)/s)),b+((q+7*j)%s)*B]);}else V.push([g+4*n1,b+b1*B],[g+4*n2,b+b2*B]);
  }
  return {U:prune(U),V:prune(V),d};
 }
 for(let i=0;i<3;i++){
  const O=ASet[i].flatMap(([L,X])=>[0,1].flatMap(j=>[0,1,2,3].map(k=>{const g=L+k,b=j*u-X*x;return {g,b,o:mod(g*a+b,A)};}))),V=[];
  if(rStride){
   const cuts=[...new Set([0,A,...O.flatMap(z=>Array.from({length:Math.floor((A-1)/s)+1},(_,j)=>[j*s,j*s+s-7]).flat().filter(x=>x<A).map(x=>mod(z.o+x,A)))])].sort((a,b)=>a-b);
   for(let z=0;z+1<cuts.length;z++)for(let f=0;f<7;f++){const l=cuts[z]+f,h=cuts[z+1]-1;if(l<=h)V.push(make(O,l,Math.floor((h-l)/7),0,true));}
  }else{
   for(let t=0;t<s;t++){
    const n=Math.max(0,Math.floor((A-1-t)/s)+1),cuts=[...new Set([0,n,...O.map(v=>Math.min(n,Math.max(0,Math.ceil((v.o-t)/s))))])].sort((a,b)=>a-b);
    for(let z=0;z+1<cuts.length;z++)V.push(make(O,cuts[z],cuts[z+1]-cuts[z]-1,t,false));
   }
  }
  C.push(V);
 }
 return function(S){
  const up=(rStride?7:s)*B,dn=-(rStride?R:1)*S.w,D=up-dn;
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

const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
function frac(a,b){if(b<0){a=-a;b=-b;}const d=gcd(a,b);return [a/d,b/d];}
const cmp=(a,b)=>a[0]*b[1]-b[0]*a[1],key=a=>a.join("/"),ZERO=[0,1];
const groups=[[[0,0],[2,1],[4,2]],[[0,0],[2,1],[1,1]],[[0,0],[-1,0],[1,1]]];
const count=[2,3,3],phase=[1,4,7];
function starts(R,i){
 const nu=(R-1)/3;
 return groups[i].flatMap(([f,l])=>[0,1].flatMap(u=>[0,1,2,3].map(k=>[mod(nu*(3*k+6*u+f)+2*u,4*R),l+k])));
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


function model(R){
 const m=compile(R),kap=4,den=16*kap*R,H=[],cur=[];let sa=0,sb=0;
 for(let i=0;i+1<m.events.length;i++){
  const L=m.events[i].t,U=m.events[i+1].t;
  for(const [j,n]of m.events[i].u){if(cur[j]){sa-=cur[j].SA;sb-=cur[j].SB;}cur[j]=n;sa+=n.SA;sb+=n.SB;}
  const ca=-70*kap*R-5*kap*sa,cb=-80*kap*R-5*kap*sb,scale=128*kap*R-448;
  const E=cur.flatMap((x,j)=>x.heads.map(p=>[ca+phase[m.strips[j].i]*den+scale*p[0],cb+scale*(p[1]+1)]));
  H.push({L,U,E});
 }
 return {den,H};
}
const bi=BigInt,floor=(n,d)=>n>=0n?n/d:(n-d+1n)/d,ceil=(n,d)=>-floor(-n,d);
function uncovered7(S,M,last){
 if(S.s<185n)return [[0,last]];
 const ds=S.s*S.B,w=S.w,h=8n*S.A,limit=2016n*bi(M.den)*bi(S.B),bands=[];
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



const toN=S=>Object.fromEntries(Object.keys(S).map(k=>[k,Number(S[k])]));
function heavyCut(S,last){
 const {R,A,B,x,u,s,a,w}=S,E=CL(13n*s+8n,12n),k=CL(7n,s),D=2n*A*B-2n*((144n*E+32n*k*s+104n)*B+64n*x+40n*u+12n*A)+3n;
 let t=last+1n;
 if(R>=250n&&D>0n)t=mn(t,mx(0n,CL(mx(s*B,CF(4n*A*s*B*B,3n*D)+1n)-a,2n*A)));
 if(R>=1018n)t=mn(t,mx(0n,CL(4n*s*B-w,8n*A)));
 return t;
}
function band(lo,hi){
 let widthRows=0,prices=0,heavy=0,ideal=0,intervals=0,endpoints=0,min=null,where=null,maxCap=0,maxSum=0;
 for(let R=lo;R<=hi;R+=6){
  const upto=Math.max(183,1008-R),M=upto>=185?model(R):null;
  for(let s=1;s<=upto;s+=2){
   if(mod((R-1)*s-7,8)!==4||((R-1)*s-7)<20)continue;
   const S=ascii(R,s,7,0,-1),oldLast=4n*S.x-1n,cut=heavyCut(S,oldLast),last=Number(cut-1n);widthRows++;heavy+=Number(oldLast-cut+1n);
   if(last<0)continue;
   const todo=uncovered7(S,M,last),n=todo.reduce((a,[l,h])=>a+h-l+1,0);ideal+=last+1-n;
   if(!n)continue;
   const lastFinite=Math.max(...todo.map(x=>x[1])),L=toN(ascii(R,s,7,2*lastFinite,-1)),bnd=(R*(s<7?s:Math.ceil(s/7))+1)*L.w+(s+1)*L.B+5*L.a+L.u,sum=(Math.max(R,Math.ceil(s/7))+1)*L.A*L.B;
   ok(Number.isSafeInteger(bnd)&&sum<5990000000000000,"arithmetic exact original strip caps",R,s,bnd,sum,L);maxCap=Math.max(maxCap,bnd);maxSum=Math.max(maxSum,sum);
   const memo=new Map(),run=originalFast(toN(S),s>=7*R);
   const at=j=>{if(!memo.has(j))memo.set(j,run(toN(ascii(R,s,7,2*j,-1))));return memo.get(j);};
   let hit=0;
   while(todo.length){
    const [l,h]=todo.pop(),X=at(l),Y=at(h),W=4n*BigInt(X.F+1)-5n*Y.g;
    if(W>0n){hit+=h-l+1;intervals++;if(min===null||W<min){min=W;where=[R,s,2*l,2*h];}}
    else{ok(l<h,"original singleton failure",R,s,l,X,W);const m=(l+h)>>1;todo.push([l,m],[m+1,h]);}
   }
   ok(hit===n,"exact disjoint source cover",R,s,hit,n);prices+=hit;endpoints+=memo.size;
  }
 }
 if(where){
  const [R,s,l,h]=where,L=actualW(toN(ascii(R,s,7,l,-1))),H=actualW(toN(ascii(R,s,7,h,-1)));
  ok(4n*BigInt(L.F+1)-5n*BigInt(H.g)===min,"literal batch smallest cross margin",where,L,H,min);
 }
 return {lo,hi,widthRows,prices,heavy,ideal,intervals,endpoints,min:min?.toString()??null,where,maxCap,maxSum};
}

function checkFast(){
 let n=0;
 for(const R of [10,16,22,34,46])for(let s=1;s<=226;s+=2)if(mod((R-1)*s-7,8)===4&&(R-1)*s-7>=20&&n<80){
  const S=ascii(R,s,7,0,-1),j=Number(4n*S.x-1n),v=originalFast(toN(S),s>=7*R);
  for(const q of [...new Set([0,j>>1,j])]){
   const L=ascii(R,s,7,2*q,-1),x=v(toN(L));
   if(s<7){const y=actualW(toN(L));ok(x.F===y.F&&x.g===BigInt(y.g)&&x.W===BigInt(y.W),"small repeated literal",R,s,q,x,y);}
   else{const y=corridor(L);ok(BigInt(x.F+1)===y.C&&x.g===y.g&&x.W===y.W,"fast/slow true strip check",R,s,q,x,y);}
   n++;
  }
 }
 return n;
}
function auditCaps(lo,hi){
 let rows=0,heavy=0n,prices=0n,cap=0n,sum=0n,where=null;
 for(let R=lo;R<=hi;R+=6)for(let s=1;s<=Math.max(183,1008-R);s+=2){
  if(mod((R-1)*s-7,8)!==4||(R-1)*s-7<20)continue;
  const S=ascii(R,s,7,0,-1),J=4n*S.x-1n,z=heavyCut(S,J);rows++;prices+=J+1n;heavy+=J+1n-z;
  if(z<=0n)continue;
  const L=ascii(R,s,7,2n*(z-1n),-1),g=BigInt(R*(s<7?s:Math.ceil(s/7))+1)*L.w+BigInt(s+1)*L.B+5n*L.a+L.u,ss=BigInt(Math.max(R,Math.ceil(s/7))+1)*L.A*L.B;
  if(g>cap){cap=g;where=[R,s,2n*(z-1n)];}sum=mx(sum,ss);
 }
 ok(cap<2n**53n&&sum<5990000000000000n,"exact post-analytic global arithmetic audit",rows,cap,where,sum);
 return {rows,prices,heavy,cap,where,sum};
}


function seamSource(R){
 const allowed=s=>mod((R-1)*s-7,8)===4;
 let sl=183,sh=185;while(!allowed(sl))sl-=2;while(!allowed(sh))sh+=2;
 ok(allowed(sl)&&allowed(sh)&&sh-sl===8,"literal adjacent physical widths",R,sl,sh);
 const rows=[];
 for(const s of [sl,sh]){
  const S=ascii(R,s,7,0,-1),J=4n*S.x-1n,k=heavyCut(S,J),actualEdge=mx(0n,CL(4n*S.s*S.B-S.w,8n*S.A));
  ok(k===actualEdge&&k>0n&&k<=J,"literal first heavy at join",S,k,actualEdge,J);
  const run=originalFast(toN(S),false),cases=[];
  for(const j of [0n,k-1n,k,J]){
   const L=ascii(R,s,7,2n*j,-1),{A,B,w,a,u,x}=L;
   const rawCheck=R===2764&&s===sl&&(j===k-1n||j===k);
   let Q,H=null;
   if(j<k){
    const cap=(BigInt(R)*CL(L.s,7n)+1n)*w+(L.s+1n)*B+5n*a+u,sum=BigInt(R+1)*A*B;
    ok(cap<2n**53n&&sum<5990000000000000n,"safe direct at seam",R,s,j,cap,sum);
    Q=corridor(L);const f=run(toN(L));ok(BigInt(f.F+1)===Q.C&&f.g===Q.g&&f.W===Q.W&&Q.W>0n,"literal fast/BigInt direct at seam",R,s,j,f,Q);
    ok(w<4n*L.s*B,"last direct is literally below heavy threshold",R,s,j,w);
   }else{
    const E=CL(13n*L.s+8n,12n),kap=CL(7n,L.s),h12=mn(A*B+24n*a,2n*A*B+12n*a),g=CL(L.s*(h12+12n*w*kap),12n*w);
    const loss2=2n*((144n*E+32n*kap*L.s+104n)*B+64n*x+40n*u+12n*A)-3n;
    const sixwMargin=6n*w*A*B-16n*A*B*L.s*B-3n*w*loss2;
    ok(w>=4n*L.s*B&&12n*a<2n*A*B&&2n*E+g+1n<CL(A,12n)&&sixwMargin>0n,"strict literal heavy at seam",R,s,j,L,E,g,sixwMargin);
    H={E,g,sixwMargin};
    if(rawCheck)Q=corridor(L);
   }
   if(rawCheck){
    const cap=7n*a+8n*(A-1n)*B+mx(L.b,8n*u);
    ok(cap<2n**53n,"literal original graph cap",R,s,j,cap);
    const y=actualW(toN(L));ok(BigInt(y.F+1)===Q.C&&BigInt(y.g)===Q.g&&BigInt(y.W)===Q.W,"literal original Dijkstra boundary",R,s,j,Q,y);
   }
   cases.push({T:2n*j,F:Q?Q.C-1n:null,g:Q?.g,W:Q?.W,rawGraph:rawCheck,heavy:H});
  }
  rows.push({s,cutT:2n*k,allPrices:J+1n,directPossible:k,tail:J+1n-k,cases});
 }
 return {R,rows};
}
console.log(how([seamSource(2764),seamSource(2770)]));
