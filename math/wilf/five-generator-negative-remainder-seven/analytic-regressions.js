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


const FD=(a,m)=>a>=0n?a/m:-((-a+m-1n)/m);
function gcdM(a,b){while(b) [a,b]=[b,a%b];return a;}
function floormin(a,b,c,d,m,l,h){
 if(m<=0n||l>h)throw Error("illegal floor minimum");
 const qc=FD(c,m),qd=FD(d,m);c-=qc*m;d-=qd*m;a+=b*qc;
 const core=k=>a*k+b*FD(c*k+d,m), value=k=>core(k)+b*qd;
 let k=l;
 if(c===0n)k=a>=0n?l:h;
 else if(a===0n){if(b<0n){const j=FD(m*FD(c*h+d,m)+c-1n-d,c);if(j>l)k=j;}}
 else if(a<0n&&b<=0n)k=h;
 else if(a*b<0n){
  const L=FD(c*l+d,m),H=FD(c*h+d,m);
  if(a>0n){
   if(L<H){const j=floormin(b,a,m,c-1n-d,c,L+1n,H).k,t=FD(m*j+c-1n-d,c);if(core(t)<core(k))k=t;}
  }else{
   k=h;
   if(L<H){const j=floormin(b,a,m,m-d-1n,c,L,H-1n).k,t=FD(m*j+m-d-1n,c);if(core(t)<=core(k))k=t;}
  }
 }
 if(k<l||k>h)throw Error("invalid minimizing index");
 return {k,v:value(k)};
}
function physical(S,v,sign,directPeriod=false){
 const {R,s,e,w,B,A}=Object.fromEntries(["R","s","e","w","B","A"].map(k=>[k,BigInt(S[k])]));
 v=BigInt(v);sign=BigInt(sign);
 if(!(A===R*s+sign*e&&s>0n&&e>0n&&A>s&&v>=0n&&v<A&&((sign===1n)||(sign===-1n))))throw Error("physical domain");
 const pure={z:0n,N:0n,b:v,price:v*B};if(sign===1n&&w>=s*B)return pure;
 const p=v/s,t=v%s,lo=sign===1n?0n:1n,hi=lo+s/gcdM(e,s)-1n;
 const aa=R*w+e*B,bb=sign*w-s*B;
 let z=jmin();function jmin(){
  if(!directPeriod)return floormin(aa,bb,e,t,s,lo,hi).k;
  let k=lo,p=null;for(let i=lo;i<=hi;i++){const x=aa*i+bb*FD(e*i+t,s);if(p===null||x<p){k=i;p=x;}}return k;
 }
 const N=R*z+sign*(p+(t+e*z)/s),b=(t+e*z)%s,price=N*w+b*B;
 if(N<0n||v-sign*N*s+sign*z*A!==b)throw Error("invalid real wind");
 return price<pure.price||sign===1n&&price===pure.price?{z,N,b,price}:pure;
}

const I=BigInt;
function Q(n,d=1){n=I(n);d=I(d);if(d<0n){n=-n;d=-d;}if(d===0n)throw Error("zero denominator");return [n,d];}
const addQ=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),
      subQ=(a,b)=>Q(a[0]*b[1]-b[0]*a[1],a[1]*b[1]),
      mulQ=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),
      divQ=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),
      cmpQ=(a,b)=>a[0]*b[1]-b[0]*a[1],
      floorQ=a=>Number(a[0]>=0n?a[0]/a[1]:(a[0]-a[1]+1n)/a[1]),
      ceilQ=a=>-floorQ(Q(-a[0],a[1]));

function optU(S,r,t=7){
 const O=menu(Object.fromEntries(Object.keys(S).map(k=>[k,Number(S[k])])),t);
 return O.reduce((Y,{o})=>{o=BigInt(o);const v=MD(r-o,S.A),V=o+physical(S,v,-1).price;return Y===null?V:mn(V,Y);},null);
}
function stats7(S){
 const S0=Object.fromEntries(Object.keys(S).map(k=>[k,Number(S[k])]));
 if(S.s<7n){const X=actualW(S0);return {C:BigInt(X.F+1),g:BigInt(X.g),W:BigInt(X.W),S0};}
 const X=corridor(S),Y=S.s<=7n?actualW(S0):corridor(S,"fine"),eq=S.s<=7n?X.C===BigInt(Y.F+1)&&X.g===BigInt(Y.g):X.C===Y.C&&X.g===Y.g;
 ok(eq,"independent large original check",S,X,Y);return {...X,S0};
}
function moderate7(R,s,T,short=false){
 const S=ascii(R,s,7,T,-1),{A,B,a,w,x,u,m}=S,al=S.s*B,be=w,mi=mn(al,be),C=Q(R,12),D=Q(s,4),ab=Q(al+be),Om=divQ(mulQ(C,Q(al*be)),ab),Z=stats7(S);
 ok(s>=3&&R>=(short?2770:5128)&&w<=(short?4n:8n)*al&&(!short||s<=183),"literal moderate scope",S);
 let H,mean,q,t,loss,up;
 if(s<=183){
  const tight=s>=5,cut=tight?4:5;
  H=Om;mean=divQ(Om,Q(2));const pk=divQ(mulQ(Q(be),C),ab);
  q=al<=be?floorQ(pk)-cut:ceilQ(pk)+cut;t=0;loss=Q(BigInt(tight?9:11)*mi+BigInt(Math.ceil(7/s))*be+x);up=addQ(mean,Q(BigInt(tight?48:58)*mi+2n*al+3n*be,2));
 }else{
  const V=mulQ(D,Q(B)),E=cmpQ(V,mulQ(C,Q(mi)))<0n,theta=divQ(Q(mx(al,be)),ab);
  H=E?addQ(Om,mulQ(addQ(Q(1),theta),V)):addQ(mulQ(Q(2),Om),V);
  mean=E?subQ(addQ(divQ(Om,Q(2)),V),divQ(mulQ(V,V),mulQ(mulQ(Q(2),C),ab))):divQ(H,Q(2));
  const pk=E?(al>=be?divQ(addQ(mulQ(Q(be),C),V),ab):addQ(C,divQ(subQ(mulQ(Q(be),C),V),ab))):divQ(mulQ(Q(2n*be),C),ab);
  q=mod(al<=be?floorQ(pk)-3:ceilQ(pk)+3,R);t=floorQ(D)-14-ceilQ(divQ(mulQ(Q(7),H),Q(BigInt(R)*be)));
  loss=addQ(Q(8n*mi+27n*B+x),divQ(V,Q(24)));up=addQ(mean,Q(52n*mi+25n*B));
 }
 const r=BigInt(q*s+t),y=optU(S,r),Y=7n*a+8n*y,n=Number(Y),F=Z.C-1n;
 ok(cmpQ(Q(y),subQ(H,loss))>=0n&&cmpQ(Q(2n*Z.g+m-1n,2),addQ(Q(7n*a,2),mulQ(Q(8),up)))<=0n&&direct(Z.S0,n)&&!direct(Z.S0,Number(Y-m)),"strict true moderate check",S,r,Y);
 return {R,s,T,r,Y,F,g:Z.g,W:Z.W,rat:[w,al]};
}
function heavy7(R,s,T0,short=false){
 const S0=ascii(R,s,7,0,-1),T=T0==="max"?8n*S0.x-2n:T0,S=ascii(R,s,7,T,-1),{A,B,w,a,x,u,m}=S,D=Q(A*B,12),E=BigInt(ceilQ(Q(13*s+8,12))),H=addQ(D,cmpQ(Q(2n*a),addQ(Q(a),D))<=0n?Q(2n*a):addQ(Q(a),D)),g=BigInt(ceilQ(mulQ(Q(s),addQ(divQ(H,Q(w)),Q(Math.ceil(7/s)))))),r=(5n*A)/12n-E-g,Z=stats7(S);
 ok(w>=(short?4n:8n)*S.s*B&&R>=(short?1018:5128)&&A>12n*(2n*E+g+1n)&&cmpQ(Q(a),mulQ(Q(2),D))<0n,"heavy actual scope",S);
 for(const {o} of menu(Z.S0,7)){
  const v=MD(r-BigInt(o),A),p=v/S.s;
  ok(v<=A-g&&cmpQ(Q(w*(S.R-p-BigInt(Math.ceil(7/s)))),H)>=0n,"physical heavy all-start check",S,r,v,p,g);
 }
 const y=optU(S,r),Y=7n*a+8n*y,up=addQ(addQ(mulQ(Q(4),D),Q(25n*a,2)),Q(8n*((2n*E+1n)*B+u)));
 ok(cmpQ(Q(y),subQ(H,Q((2n*E+g+1n)*B+2n*x)))>=0n&&cmpQ(Q(2n*Z.g+m-1n,2),up)<=0n&&direct(Z.S0,Number(Y))&&!direct(Z.S0,Number(Y-m)),"literal heavy actual lower, upper, and gap",S,r,Y,g);
 return {R,s,T,r,Y,F:Z.C-1n,g:Z.g,W:Z.W,rat:[w,S.s*B]};
}

const rows={
 moderate:[[5146,3,0],[5146,3,30],[5128,5,62],[5140,185,352],[5140,185,354],[2770,3,6,true],[2776,5,22,true],[2782,183,1446,true]].map(q=>moderate7(...q)),
 heavy:[[5146,3,32],[5140,1,0],[5140,1,"max"],[5128,5,64],[1018,3,8,true],[1036,1,0,true],[1024,5,24,true],[1030,7,40,true],[2782,183,1448,true]].map(q=>heavy7(...q))
};
console.log(how(rows));
