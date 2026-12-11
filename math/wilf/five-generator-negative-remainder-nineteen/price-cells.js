const ok=(v,...z)=>{if(!v)throw z},mod=(x,m)=>(x%m+m)%m;
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
function frac(a,b){if(b<0){a=-a;b=-b;}const d=gcd(a,b);return [a/d,b/d];}
const cmp=(a,b)=>a[0]*b[1]-b[0]*a[1],key=a=>a.join("/"),ZERO=[0,1];
const menu=[[[0,0],[2,1],[4,2]],[[0,0],[2,1],[1,1]],[[0,0],[-1,0],[1,1]]];
const count=[2,3,3],phase=[1,4,7];
function starts(R,i){
 const nu=(R-1)/3;
 return menu[i].flatMap(([f,l])=>[0,1].flatMap(u=>[0,1,2,3].map(k=>[mod(nu*(3*k+6*u+f)+2*u,4*R),l+k])));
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
     const tail=t===3&&r===R-1?(h===R-1?[A.a,A.b+4*r,0]:[B.a-4*r,B.b,1]).map(x=>x*count[i]):null;
     flag(z[k],id,{SA:count[i]*SA,SB:count[i]*SB,SD:count[i]*nD,heads,tail});localPieces++;
    }
   }
  }
 }
 return {R,top,events:[...events.values()].sort((a,b)=>cmp(a.t,b.t)),strips,localPieces,maxNum,maxDen};
}
function nonnegBig(a,b,t){return BigInt(a)*BigInt(t[0])+BigInt(b)*BigInt(t[1])>=0n;}
function nonneg(a,b,t){
 const c=a*t[0],d=b*t[1];
 return Math.abs(c)+Math.abs(d)<=Number.MAX_SAFE_INTEGER?c+d>=0:nonnegBig(a,b,t);
}
function certificate(R,trace=false){
 const {top,events,strips,localPieces,maxNum,maxDen}=compile(R);
 const action=Array(strips.length).fill(null),k=4,den=16*k*R,target=(R===4?2:2)*den;
 let SA=0,SB=0,last=-1,lastSub=-1,ngraph=0;
 for(let e=0;e+1<events.length;e++){
  const L=events[e].t,H=events[e+1].t;
  for(const [id,w] of events[e].u){if(action[id]){SA-=action[id].SA;SB-=action[id].SB;}action[id]=w;SA+=w.SA;SB+=w.SB;}
  const extra=(R===4?0:0.25)*R*den,cA=-70*k*R-5*k*SA-(cmp(L,[1,1])<0?extra:0),cB=-80*k*R-5*k*SB-target-(cmp(L,[1,1])>=0?extra:0),D=128*k*R-448;
  function pass(id,h){
   if(!action[id])return false;
   const x=action[id].heads[h];if(!x)return false;
   const a=cA+phase[strips[id].i]*den+D*x[0],b=cB+D*(x[1]+1);
   return nonneg(a,b,L)&&nonneg(a,b,H);
  }
  let good=last>=0&&pass(last,lastSub);
  if(!good)for(let id=0;!good&&id<strips.length;id++){
   for(let h=0;h<action[id].heads.length;h++)if(pass(id,h)){last=id;lastSub=h;good=true;break;}
  }
  ok(good,"uncovered exact lambda interval",R,L,H,SA,SB);
  if(trace&&(e===0||e===1||e===events.length-2||e%Math.max(17,Math.floor(events.length/4))===1)){
   // Independent literal ideal 24-start sum at an interior rational, all actual quarter cells.
   const [n,d]=median(L,H);let literal=0;
   for(let i=0;i<3;i++){
    const Os=starts(R,i);
    for(let j=0;j<4*R;j++){
     let q0=Infinity;
     for(const [v,l] of Os){
      const u=mod(j-v,4*R),p=(u-u%4)/4,t=u%4;
      q0=Math.min(q0,l*n+(t+4*p)*d,(l+4*(R-p))*n+t*d);
     }
     literal+=count[i]*q0;
    }
   }
   ok(literal===SA*n+SB*d,"literal ideal mean",R,L,H,literal,SA*n+SB*d);
   const t=action[last].heads[lastSub],O=starts(R,strips[last].i);let y=Infinity;
   for(const [v,l] of O){const z=mod(t[2]-v,4*R),p=(z-z%4)/4,f=z%4;
    y=Math.min(y,l*n+(f+4*p)*d,(l+4*(R-p))*n+f*d);}
   ok(y===t[0]*n+t[1]*d,"literal ideal head",R,t,y,t[0]*n+t[1]*d);ngraph++;
  }
 }
 return {R,strips:strips.length,cuts:events.length-1,localPieces,ngraph,maxNum,maxDen};
}
function range(l,h,audit=[]){
 let n=0,c=0,p=0,ss=0,mn=0,md=0;const ends=[];
 for(let R=l;R<=h;R+=6){const z=certificate(R,audit.includes(R));if(R===l||R===h||z.ngraph)ends.push(z);
 n++;c+=z.cuts;p+=z.localPieces;ss=Math.max(ss,z.strips);mn=Math.max(mn,z.maxNum);md=Math.max(md,z.maxDen);}
 return {l,h,n,priceIntervals:c,localPieces:p,maxStrips:ss,maxNum:mn,maxDen:md,ends};
}



function actualModels(R){
 const m=compile(R),cur=[],out=[],r=16*R;
 let SA=0,SB=0,SD=0;
 const bins=Array.from({length:4},()=>[0,0,0]),last=[0,0,0];
 for(let k=0;k+1<m.events.length;k++){
  const L=m.events[k].t,H=m.events[k+1].t,M=median(L,H);
  for(const [i,t]of m.events[k].u){
   const prev=cur[i],bin=bins[m.strips[i].t];
   if(prev){
    SA-=prev.SA;SB-=prev.SB;SD-=prev.SD;bin[0]-=prev.SA;bin[1]-=prev.SB;bin[2]-=prev.SD;
    if(prev.tail)for(let k=0;k<3;k++)last[k]-=prev.tail[k];
   }
   cur[i]=t;SA+=t.SA;SB+=t.SB;SD+=t.SD;bin[0]+=t.SA;bin[1]+=t.SB;bin[2]+=t.SD;
   if(t.tail)for(let k=0;k<3;k++)last[k]+=t.tail[k];
  }
  const cand=[];
  for(let i=0;i<cur.length;i++)for(const q of cur[i].heads){
   const g=q[0],c=q[1]+1,t=phase[m.strips[i].i],a=r*t+8*r*g-70*R-5*SA,b=8*r*c-80*R-5*SB;
   cand.push({g,c,a,b,t,q:q[2]});
  }
  const keep=[];for(const p of [0,112,160,304])for(const x of [L,M,H]){
   let best=null,hi=null;for(const q of cand){const s=(q.a-p*q.g)*x[0]+(q.b-p*q.c)*x[1];ok(Number.isSafeInteger(s),"exact safe selection of affine candidate head",R,q,x,s);if(hi===null||s>hi){hi=s;best=q;}}
   const t=keep.find(o=>o.g===best.g&&o.c===best.c&&o.a===best.a&&o.b===best.b);
   if(!t)keep.push(best);
  }
  ok(SD>=0&&SD<=32*R,"weighted exact ideal backward cells",R,L,H,SD);out.push({L,H,C:keep,SD,bins:bins.map(a=>a.slice()),last:last.slice()});
 }
 return out;
}
const Fl=(n,d)=>n>=0n?n/d:(n-d+1n)/d,Ce=(n,d)=>-Fl(-n,d),I=BigInt;
function intervalQuad(f,left,right,cvx){
 if(left>=right)return null;
 let l=left,h=right;
 if(cvx){
  while(l<h){const q=(l+h)>>1;if(f(q)>=0n)h=q;else l=q+1;}
  return l===right?null:[l,right];
 }
 h--;
 while(l<h){const j=(l+h)>>1;if(f(j)<=f(j+1))l=j+1;else h=j;}
 const q=l;if(f(q)<0n)return null;l=left;
 while(l<h){const j=(l+h)>>1;if(f(j)>=0n)h=j;else l=j+1;}const x=l;
 l=q;h=right;
 while(l<h){const j=(l+h)>>1;if(f(j)>=0n)l=j+1;else h=j;}
 return [x,l];
}
function sampled(R,s,bins,last){
 const A=I(R)*I(s)-19n,o=I(s),q=[];
 for(let t=0;t<4;t++){
  const a=Ce(I(t)*o+77n,4n),b=Ce(I(t+1)*o+77n,4n),n=b-a,h0=4n*a-77n-I(t)*o;
  ok(h0>=0n&&h0<=3n&&n>0n,"true integer projection sampling",R,s,t,a,b,h0); 
  q.push({n,f:n*h0+2n*n*(n-1n)});
 }
 ok(o>=153n,"all nineteen omitted samples in real last ideal quarter",R,s);
 const [Fw,Fa,count]=[0,1,2].map(k=>q.reduce((z,x,i)=>z+x.n*I(bins[i][k]),0n)-19n*I(last[k]));
 const Fb=8n*(q.reduce((z,x)=>z+x.f,0n)*I(R)-19n*(o-117n));
 ok(count>=0n&&count<=8n*A&&Fw>=0n&&Fa>=0n&&Fb>=0n,"true projected and pruned sampling metrics",R,s,Fw,Fa,Fb,count);
 return {Fw,Fa,Fb,count};
}
function eligible(R,s,I0,model){
 if(s<(R===10?235:232)||!I0.length)return [];
 const r=I(R),s0=I(s),A=r*s0-19n,B=8n*A+1n,U=s0*B,w0=65n*A-s0,d=8n*A;
 let l=0,h=model.length;const wStart=w0+d*I(I0[0][0]),wEnd=w0+d*I(I0.at(-1)[1]-1);
 while(l<h){const j=(l+h)>>1,H=model[j].H;if(I(H[0])*U<wStart*I(H[1]))l=j+1;else h=j;}
 const out=[];
 for(let k=l;k<model.length;k++){
  const {L,H,C,bins,last}=model[k];if(I(L[0])*U>wEnd*I(L[1]))break;
  const a=Number(Ce(I(L[0])*U-I(L[1])*w0,I(L[1])*d)),b=Number(Fl(I(H[0])*U-I(H[1])*w0,I(H[1])*d))+1;
  for(const [x,y] of I0){
   const v=Math.max(a,x),z=Math.min(b,y);if(v>=z)continue;
   const {Fw,Fa,Fb,count}=sampled(R,s,bins,last);
   for(const q of C){
    const AA=A*r*(8n*I(q.t)+64n*I(q.g)-35n)-10n*r*Fw,
          BB=A*r*(64n*I(q.c)*U-8n*(R===10?3460n:3406n)*B)-10n*r*(Fa*U+Fb*B)-760n*r*count*B-1216n*A*B*I(q.g),
          CC=-1216n*A*B*U*I(q.c);
    const f=j=>{const w=w0+I(j)*d;return (AA*w+BB)*w+CC;};
    const steep=(s0-(R===10?234n:231n))*r-19n*I(q.g);
    if(steep<=0n)continue;
    const blend=Number(Fl(19n*I(q.c)*U-steep*w0,steep*d))+1;
    const from=Math.max(v,blend);if(from>=z)continue;
    const P=intervalQuad(f,from,z,AA>=0n);
    if(P){ok(f(P[0])>=0n&&f(P[1]-1)>=0n,"integer quadratic endpoints",R,s,P,q);
     out.push(P);}
   }
  }
 }
 const G=[];for(const [l,h]of out.sort((a,b)=>a[0]-b[0])){
  if(G.length&&l<=G.at(-1)[1])G.at(-1)[1]=Math.max(h,G.at(-1)[1]);else G.push([l,h]);
 }
 return G;
}
if(typeof module!=="undefined")module.exports={actualModels,eligible,sampled};
