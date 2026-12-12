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


const toN=S=>Object.fromEntries(Object.keys(S).map(k=>[k,Number(S[k])]));
const labels=[[[0,0],[2,1],[4,2]],[[0,0],[2,1],[1,1]],[[0,0],[-1,0],[1,1]]],ct=[2n,3n,3n],ph=[1n,4n,7n];
function test(R,s,T,raw,pick=null){
 const S=ascii(R,s,13,T,-1),{A,B,a,w,m,x,u}=S,R0=S.R,s0=S.s,U=s0*B,W=R0*w;
 const rawls=labels.map(G=>G.flatMap(([f,l])=>[0,1].flatMap(i=>[0,1,2,3].map(k=>[mod(((R-1)/3)*(3*k+6*i+f)+2*i,4*R),l+k]))));
 let total=0n,best=null,individual=null;
 for(let g=0;g<3;g++)for(let q=0;q<4*R;q++){
  let y=null;
  for(const [v,k]of rawls[g]){
    const z=mod(q-v,4*R),p=BigInt(z>>2),t=BigInt(z&3),cost=BigInt(k)*w+t*U+mn(4n*p*U,4n*(R0-p)*w);
    y=y===null?cost:mn(y,cost);
  }
  total+=ct[g]*y;
  const H4=y+U,num=16n*R0*ph[g]*w+(128n*R0-112n)*H4;
  if(pick&&Number(ph[g])===pick.t&&q===pick.q)individual={g,q,H4,num};
  if(best===null||num>best.num)best={g,q,H4,num};
 }
 const mean16=total+16n*R0*U+56n*R0*a;
 ok(best.num-5n*mean16>=32n*R0*U+4n*R0*R0*mn(U,w),"independent ideal shape and good score",R,s,T,best,mean16);
 if(pick){
  ok(individual&&individual.H4===BigInt(pick.g)*w+BigInt(pick.c)*U,"literal fixed ideal cell head",S,pick,individual);
  best=individual;
 }
 const {g,q,H4}=best,r=CF((BigInt(q+1)*s0-103n)*W-13n*H4,4n*W);
 ok(r>=0n&&r<A,"physical witness inside source circle",S,best,r);
 const X=toN(S);
 const Z=menu(X,Number(ph[g])).map(({o,j,i,k})=>{
  const v=MD(r-BigInt(o),A),p=v/s0,t=v%s0,z2=CL(s0-t,13n);
  ok(4n*(s0-t-13n)*W>=13n*H4,"literal fine head clearance",S,r,o,t,best);
  const cost=[v*B,...[1n,z2].map(z=>{
    const N=R0*z-p-(t+13n*z)/s0,b=(t+13n*z)%s0;
    ok(v+N*s0-z*A===b&&N>=1n,"literal nonnegative physical witness",S,r,o,t,z,N,b);
    if(z>=z2)ok(4n*N*w>=H4,"pre-start cost protects all later winds",S,t,best,z,N,b);
    return N*w+b*B;
  })].reduce(mn);
  return BigInt(o)+cost;
 }).reduce(mn);
 ok(4n*W*(Z+2n*x)>=(W-13n*B)*H4-162n*W*B,"physical selected head lower",S,best,r,Z);
 const Y=ph[g]*a+8n*Z,C=corridor(S);
 ok((2n*C.g+m-1n)*8n*R0<=mean16+128n*R0*(55n*B+u),"exact actual mean upper",S,C.g,mean16);
 const den=16n*R0*w,lower=(16n*R0*ph[g]*w+128n*R0*H4-5n*mean16)*w-1664n*B*H4-3544n*B*den+3n*den/2n;
 ok(C.W*den>=lower,"actual Wilf versus rational physical certificate",S,C.W,lower,den);
 if(pick)ok(lower>=3n*den/2n&&lower-3n*den/2n===pick.poly,"exact chosen price-cell lower bound",S,pick,lower,den);
 if(raw){const G=graph(X),Z=actualW(X,G);ok(BigInt(Z.W)===C.W&&BigInt(G[mod(Number(Y),X.m)])===Y&&direct(X,Number(Y))&&!direct(X,Number(Y-m)),"literal original graph and membership",S,Z,Y);}
 return {R,s,T,raw,g,q,r,Y,W:C.W,lower,den,assured:lower>0n};
}

const Q={exports:{}};new Function('module',"const ok=(v,...z)=>{if(!v)throw z},mod=(x,m)=>(x%m+m)%m;\nconst gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);\nfunction frac(a,b){if(b<0){a=-a;b=-b;}const d=gcd(a,b);return [a/d,b/d];}\nconst cmp=(a,b)=>a[0]*b[1]-b[0]*a[1],key=a=>a.join(\"/\"),ZERO=[0,1];\nconst menu=[[[0,0],[2,1],[4,2]],[[0,0],[2,1],[1,1]],[[0,0],[-1,0],[1,1]]];\nconst count=[2,3,3],phase=[1,4,7];\nfunction starts(R,i){\n const nu=(R-1)/3;\n return menu[i].flatMap(([f,l])=>[0,1].flatMap(u=>[0,1,2,3].map(k=>[mod(nu*(3*k+6*u+f)+2*u,4*R),l+k])));\n}\nfunction lowerHull(lines){\n lines.sort((x,y)=>y[0]-x[0]||x[1]-y[1]); const h=[];\n for(let j=0;j<lines.length;j++){\n  const [a,b]=lines[j];if(j&&a===lines[j-1][0])continue;\n  let t=null;\n  while(h.length){\n   const q=h.at(-1);t=frac(b-q.b,q.a-a);if(q.t===null||cmp(t,q.t)>0)break;h.pop();\n  }\n  h.push({a,b,t:h.length?t:null});\n }\n return h;\n}\nconst median=(a,b)=>[a[0]+b[0],a[1]+b[1]];\nconst sum=(l,r)=>(l+r)*(r-l+1)/2;\nfunction compile(R){\n const top=[(R-1)/3+1,1],strips=[],events=new Map([[key(top),{t:top,u:[]}]]);\n function flag(t,id,rec){\n  const K=key(t);if(!events.has(K))events.set(K,{t,u:[]});events.get(K).u.push([id,rec]);\n }\n events.set(\"1/1\",{t:[1,1],u:[]});let localPieces=0,maxNum=0,maxDen=0;\n for(let i=0;i<3;i++)for(let t=0;t<4;t++){\n  const base=starts(R,i).map(([v,g])=>{\n   const p=(v-v%4)/4+(t<v%4?1:0);return {p:mod(p,R),f:mod(t-v,4),g};\n  });\n  const qs=[...new Set([0,R,...base.map(o=>o.p)])].sort((a,b)=>a-b);\n  for(let j=0;j+1<qs.length;j++){\n   const l=qs[j],r=qs[j+1]-1,id=strips.length;strips.push({i,t,l,r});\n   const F=[],D=[];\n   for(const {p,f,g} of base){const c=mod(l-p,R)-l;F.push([g,f+4*c]);D.push([g+4*(R-c),f]);}\n   const fu=lowerHull(F),du=lowerHull(D),aff=new Map([[key(ZERO),ZERO],[key(top),top]]);\n   for(const p of [...fu,...du])if(p.t&&cmp(p.t,ZERO)>0&&cmp(p.t,top)<0)aff.set(key(p.t),p.t);\n   const ac=[...aff.values()].sort(cmp);let uf=0,df=0; \n   for(let j0=0;j0+1<ac.length;j0++){\n    const L=ac[j0],H=ac[j0+1];\n    while(uf+1<fu.length&&cmp(fu[uf+1].t,L)<=0)uf++;\n    while(df+1<du.length&&cmp(du[df+1].t,L)<=0)df++;\n    const A=fu[uf],B=du[df],slope=B.a-A.a,ice=B.b-A.b;\n    const z=[L,H];\n    for(let q=l;q<=r;q++){\n     const aa=slope-4*q,bb=ice-4*q;if(!aa)continue;\n     const t=frac(-bb,aa);if(cmp(t,L)>0&&cmp(t,H)<0)z.push(t);\n    }\n    z.sort(cmp);\n    for(let k=0;k+1<z.length;k++){\n     if(cmp(z[k],z[k+1])===0)continue;\n     const [num,den]=median(z[k],z[k+1]),h=Math.max(l-1,Math.min(r,((slope*num+ice*den)-mod(slope*num+ice*den,4*(num+den)))/(4*(num+den)))),heads=[];\n     const nU=h-l+1,nD=r-h;\n     const SA=nU*A.a+nD*B.a-4*sum(h+1,r),SB=nU*A.b+nD*B.b+4*sum(l,h);\n     if(nU)heads.push([A.a,A.b+4*h,4*h+t]);\n     if(nD)heads.push([B.a-4*(h+1),B.b,4*(h+1)+t]);\n     maxNum=Math.max(maxNum,Math.abs(z[k][0]));maxDen=Math.max(maxDen,z[k][1]);\n     flag(z[k],id,{SA:count[i]*SA,SB:count[i]*SB,heads});localPieces++;\n    }\n   }\n  }\n }\n return {R,top,events:[...events.values()].sort((a,b)=>cmp(a.t,b.t)),strips,localPieces,maxNum,maxDen};\n}\nfunction nonnegBig(a,b,t){return BigInt(a)*BigInt(t[0])+BigInt(b)*BigInt(t[1])>=0n;}\nfunction nonneg(a,b,t){\n const c=a*t[0],d=b*t[1];\n return Math.abs(c)+Math.abs(d)<=Number.MAX_SAFE_INTEGER?c+d>=0:nonnegBig(a,b,t);\n}\nfunction certificate(R,trace=false){\n const {top,events,strips,localPieces,maxNum,maxDen}=compile(R);\n const action=Array(strips.length).fill(null),k=4,den=16*k*R,target=(R===4?2:2)*den;\n let SA=0,SB=0,last=-1,lastSub=-1,ngraph=0;\n for(let e=0;e+1<events.length;e++){\n  const L=events[e].t,H=events[e+1].t;\n  for(const [id,w] of events[e].u){if(action[id]){SA-=action[id].SA;SB-=action[id].SB;}action[id]=w;SA+=w.SA;SB+=w.SB;}\n  const extra=(R===4?0:0.25)*R*den,cA=-70*k*R-5*k*SA-(cmp(L,[1,1])<0?extra:0),cB=-80*k*R-5*k*SB-target-(cmp(L,[1,1])>=0?extra:0),D=128*k*R-448;\n  function pass(id,h){\n   if(!action[id])return false;\n   const x=action[id].heads[h];if(!x)return false;\n   const a=cA+phase[strips[id].i]*den+D*x[0],b=cB+D*(x[1]+1);\n   return nonneg(a,b,L)&&nonneg(a,b,H);\n  }\n  let good=last>=0&&pass(last,lastSub);\n  if(!good)for(let id=0;!good&&id<strips.length;id++){\n   for(let h=0;h<action[id].heads.length;h++)if(pass(id,h)){last=id;lastSub=h;good=true;break;}\n  }\n  ok(good,\"uncovered exact lambda interval\",R,L,H,SA,SB);\n  if(trace&&(e===0||e===1||e===events.length-2||e%Math.max(17,Math.floor(events.length/4))===1)){\n   // Independent literal ideal 24-start sum at an interior rational, all actual quarter cells.\n   const [n,d]=median(L,H);let literal=0;\n   for(let i=0;i<3;i++){\n    const Os=starts(R,i);\n    for(let j=0;j<4*R;j++){\n     let q0=Infinity;\n     for(const [v,l] of Os){\n      const u=mod(j-v,4*R),p=(u-u%4)/4,t=u%4;\n      q0=Math.min(q0,l*n+(t+4*p)*d,(l+4*(R-p))*n+t*d);\n     }\n     literal+=count[i]*q0;\n    }\n   }\n   ok(literal===SA*n+SB*d,\"literal ideal mean\",R,L,H,literal,SA*n+SB*d);\n   const t=action[last].heads[lastSub],O=starts(R,strips[last].i);let y=Infinity;\n   for(const [v,l] of O){const z=mod(t[2]-v,4*R),p=(z-z%4)/4,f=z%4;\n    y=Math.min(y,l*n+(f+4*p)*d,(l+4*(R-p))*n+f*d);}\n   ok(y===t[0]*n+t[1]*d,\"literal ideal head\",R,t,y,t[0]*n+t[1]*d);ngraph++;\n  }\n }\n return {R,strips:strips.length,cuts:events.length-1,localPieces,ngraph,maxNum,maxDen};\n}\nfunction range(l,h,audit=[]){\n let n=0,c=0,p=0,ss=0,mn=0,md=0;const ends=[];\n for(let R=l;R<=h;R+=6){const z=certificate(R,audit.includes(R));if(R===l||R===h||z.ngraph)ends.push(z);\n n++;c+=z.cuts;p+=z.localPieces;ss=Math.max(ss,z.strips);mn=Math.max(mn,z.maxNum);md=Math.max(md,z.maxDen);}\n return {l,h,n,priceIntervals:c,localPieces:p,maxStrips:ss,maxNum:mn,maxDen:md,ends};\n}\n\n\n\nfunction actualModels(R){\n const m=compile(R),cur=[],out=[],r=16*R;\n let SA=0,SB=0;\n for(let k=0;k+1<m.events.length;k++){\n  const L=m.events[k].t,H=m.events[k+1].t,M=median(L,H);\n  for(const [i,t]of m.events[k].u){if(cur[i]){SA-=cur[i].SA;SB-=cur[i].SB;}cur[i]=t;SA+=t.SA;SB+=t.SB;}\n  const cand=[];\n  for(let i=0;i<cur.length;i++)for(const q of cur[i].heads){\n   const g=q[0],c=q[1]+1,t=phase[m.strips[i].i],a=r*t+8*r*g-70*R-5*SA,b=8*r*c-80*R-5*SB;\n   const u=a-112*g,v=b-112*c;\n   cand.push({g,c,a,b,u,v,t,q:q[2]});\n  }\n  const keep=[];for(const x of [L,M,H]){\n   let best=null,hi=null;for(const q of cand){const p=q.u*x[0]+q.v*x[1];if(hi===null||p>hi){hi=p;best=q;}}\n   const t=keep.find(o=>o.g===best.g&&o.c===best.c&&o.a===best.a&&o.b===best.b);\n   if(!t)keep.push(best);\n  }\n  out.push({L,H,C:keep});\n }\n return out;\n}\nconst Fl=(n,d)=>n>=0n?n/d:(n-d+1n)/d,Ce=(n,d)=>-Fl(-n,d),I=BigInt;\nfunction intervalQuad(f,left,right,cvx){\n if(left>=right)return null;\n let l=left,h=right;\n if(cvx){\n  while(l<h){const q=(l+h)>>1;if(f(q)>=0n)h=q;else l=q+1;}\n  return l===right?null:[l,right];\n }\n h--;\n while(l<h){const j=(l+h)>>1;if(f(j)<=f(j+1))l=j+1;else h=j;}\n const q=l;if(f(q)<0n)return null;l=left;\n while(l<h){const j=(l+h)>>1;if(f(j)>=0n)h=j;else l=j+1;}const x=l;\n l=q;h=right;\n while(l<h){const j=(l+h)>>1;if(f(j)>=0n)l=j+1;else h=j;}\n return [x,l];\n}\nfunction eligible(R,s,I0,model){\n if(s<163||!I0.length)return [];\n const r=I(R),s0=I(s),A=r*s0-13n,B=8n*A+1n,U=s0*B,w0=65n*A-s0,d=8n*A;\n let l=0,h=model.length;const wStart=w0+d*I(I0[0][0]),wEnd=w0+d*I(I0.at(-1)[1]-1);\n while(l<h){const j=(l+h)>>1,H=model[j].H;if(I(H[0])*U<wStart*I(H[1]))l=j+1;else h=j;}\n const out=[];\n for(let k=l;k<model.length;k++){\n  const {L,H,C}=model[k];if(I(L[0])*U>wEnd*I(L[1]))break;\n  const a=Number(Ce(I(L[0])*U-I(L[1])*w0,I(L[1])*d)),b=Number(Fl(I(H[0])*U-I(H[1])*w0,I(H[1])*d))+1;\n  for(const [x,y] of I0){\n   const v=Math.max(a,x),z=Math.min(b,y);if(v>=z)continue;\n   for(const q of C){\n    const AA=I(q.a),BB=I(q.b)*U-56704n*r*B-1664n*B*I(q.g),CC=-1664n*B*U*I(q.c);\n    const f=j=>{const w=w0+I(j)*d;return (AA*w+BB)*w+CC;};\n    const steep=(s0-162n)*r-13n*I(q.g);\n    if(steep<=0n)continue;\n    const blend=Number(Fl(13n*I(q.c)*U-steep*w0,steep*d))+1;\n    const from=Math.max(v,blend);if(from>=z)continue;\n    const P=intervalQuad(f,from,z,q.a>=0);\n    if(P){ok(f(P[0])>=0n&&f(P[1]-1)>=0n,\"integer quadratic endpoints\",R,s,P,q);\n     out.push(P);}\n   }\n  }\n }\n const G=[];for(const [l,h]of out.sort((a,b)=>a[0]-b[0])){\n  if(G.length&&l<=G.at(-1)[1])G.at(-1)[1]=Math.max(h,G.at(-1)[1]);else G.push([l,h]);\n }\n return G;\n}\nif(typeof module!==\"undefined\")module.exports={actualModels,eligible};\n")(Q);
function polytest(R,s,j,raw){
 const {A,B,w}=ascii(R,s,13,2*j,-1),U=BigInt(s)*B,model=Q.exports.actualModels(R);
 let k=null;
 for(const {L,H,C}of model)if(BigInt(L[0])*U<=BigInt(L[1])*w&&BigInt(H[0])*U>=BigInt(H[1])*w){
  for(const q of C){
   const poly=(BigInt(q.a)*w+BigInt(q.b)*U-56704n*BigInt(R)*B)*w-1664n*B*(BigInt(q.g)*w+BigInt(q.c)*U);
   if(((BigInt(s)-162n)*BigInt(R)-13n*BigInt(q.g))*w>13n*BigInt(q.c)*U&&poly>=0n&&(k===null||poly>k.poly))k={...q,poly};
  }
 }
 if(k===null){
  ok(R===34&&s===201&&(j===73||j===100),"unexpected noncertificate",R,s,j);
  const X=toN(ascii(R,s,13,2*j,-1)),V=actualW(X);ok(BigInt(V.W)>0n,"actual support in failure gap remains positive",R,s,j,V);
  return {R,s,T:2*j,assured:false,W:V.W};
 }
 return test(R,s,2*j,raw,k);
}
console.log(how([[34,201,66,true],[34,201,72,true],[34,201,73,true],[34,201,100,true],[34,201,101,true],[106,257,12,true],[238,181,3,true],[658,241,0,false]].map(x=>polytest(...x))));
