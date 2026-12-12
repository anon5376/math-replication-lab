// Exact all-conductor Wilf certificate for multiplicity 47 and embedding dimension 5.
// Run with Node.js, no dependencies.

function primeProjectiveCover(m,mode,num,den,bits=8,budget=16000000,first=2,last=m-1){
 if(mode!=='near'&&mode!=='wide')throw Error('cone');
 const L=1<<bits,H=3*L/2,alpha=m*(4*den-num),beta=5*den;
 if(alpha<=0||L<2)throw Error('threshold');
 const ord=Array.from({length:m},(_,r)=>Uint8Array.from({length:2*m},(_,i)=>i*r%m));
 const start=new Int32Array(m);for(let i=0;i<m;i++)start[i]=i*L;
 const mk=()=>({supports:0,boxes:0,points:0,mass:0,primitive:0,empty:0,shrinks:0});
 const rows=[];let counter=null,maxDepth=0,best=null,seenBoxes=0;
 function add(w,X,idx){
    const z=new Int32Array(m);let p=0,v=Infinity;
    for(let i=0;i<2*m;i++,p+=X){const r=idx[i],y=w[r]-p;if(y<v)v=y;if(i>=m)z[r]=v+p;}
    return z;
 }
 function lower(C,w,S){
    if(alpha*C-beta*S>=0)return alpha*C-beta*S;
    let n=0,mass=0;for(const x of w){n+=x>C;mass+=Math.min(x,C);}
    if(alpha>=beta*n)return alpha*C-beta*mass;
    const u=w.slice().sort(),i=Math.floor((m*beta-alpha+beta-1)/beta)-1,t=u[i];
    if(!(t>C))throw Error('exact quantile');
    let w0=0;for(const x of u)w0+=Math.min(t,x);
    return alpha*t-beta*w0;
 }
 function countRow(s,a,stats){
   if(!counter){
     const t=mode==='near'?(m-3)*(m-4)/2:(m-1-a)*(m-2-a)/2;
     if(s.supports!==t||s.boxes!==2*(s.mass+s.primitive+s.empty)-t)throw Error('per support coverage partition');
   }
   stats.push({a,...s});
 }
 for(let a=first;a<=last;a++){
  if(mode==='wide'&&a>m-3)break;
  const stat=mk(),cheapMax=mode==='near'?add(start,H,ord[a]):null,M=m*L+1;
  for(let b=mode==='near'?2:a+1;b<m-1;b++)if(b!==a)for(let c=b+1;c<m;c++)if(c!==a){
   const R=[a,b,c],baseCap=mode==='near'?[H,cheapMax[b],cheapMax[c]]:R.map(x=>x*L);
   if(mode==='near'&&(baseCap[1]<H||baseCap[2]<H))throw Error('virtual exchanged price below s');
   stat.supports++;
   const memo=Array.from({length:8},()=>new Map()),summary=new Map();
   function ap(mask,p){
      if(!mask)return start;
      let key=0;for(let i=0;i<3;i++)if(mask>>i&1)key=key*M+p[i];
      let q=memo[mask].get(key);if(q)return q;
      const i=31-Math.clz32(mask);
      q=add(ap(mask^(1<<i),p),p[i],ord[R[i]]);memo[mask].set(key,q);return q;
   }
   function at(p){
     const key=(p[0]*M+p[1])*M+p[2];let q=summary.get(key);if(q)return q;
     const w=ap(7,p);let C=0,S=0;for(const x of w){C=Math.max(C,x);S+=x;}
     q={w,C,S};summary.set(key,q);stat.points++;
     const n=4*m*C-5*S,d=m*C;
     if(!best||n*best.den<best.num*d)best={R,p,L,C,S,num:n,den:d};
     return q;
   }
   function om(p,i){return ap(7^(1<<i),p)[R[i]];}
   function obstruction(p,z){
     if(alpha*z.C-beta*z.S>=0)return false;
     const omit=p.map((_,i)=>om(p,i));
     if(omit.some((x,i)=>x<=p[i]))return false;
     counter={reason:'exact virtual primitive point below target',R,p,L,C:z.C,S:z.S,num:4*m*z.C-5*z.S,den:m*z.C,omit,w:Array.from(z.w)};
     return true;
   }
   function adjust(l,u){
      if(mode==='near'){
          l=[l[0],Math.max(l[1],l[0]),Math.max(l[2],l[0])];
          u=[Math.min(u[0],u[1],u[2]),u[1],u[2]];
      }
      return l.some((p,i)=>p>u[i])?null:[l,u];
   }
   function rec(l,u,depth){
     if(counter)return;
     stat.boxes++;maxDepth=Math.max(maxDepth,depth);
     if(++seenBoxes>budget){counter={reason:'node budget',R,l,u,L};return;}
     const z=adjust(l,u);if(!z){stat.empty++;return;}[l,u]=z;
     const B=at(l);let E=at(u);
     if(obstruction(l,B)||obstruction(u,E))return;
     if(lower(B.C,E.w,E.S)>=0){stat.mass++;return;}
     // Strict primitive caps are valid for actual integer costs and conservative on the real boundary.
     const U=u.slice();let shr=false;
     for(let i=0;i<3;i++){
        const w=om(U,i);if(l[i]>=w){stat.primitive++;return;}
        if(U[i]>w){U[i]=w;stat.shrinks++;shr=true;}
     }
     if(shr){
        const v=adjust(l,U);if(!v){stat.empty++;return;}[l,u]=v;
        E=at(u);
        if(obstruction(u,E))return;
        if(lower(B.C,E.w,E.S)>=0){stat.mass++;return;}
     }
     let j=-1;
     for(let i=0;i<3;i++)if(u[i]-l[i]>1&&(j<0||(u[i]-l[i])*l[j]>(u[j]-l[j])*l[i]))j=i;
     if(j<0){counter={reason:'unresolved final mesh box',R,l,u,L};return;}
     const t=(l[j]+u[j])>>1,ll=l.slice(),uu=u.slice();ll[j]=t;uu[j]=t;rec(l,uu,depth+1);rec(ll,u,depth+1);
   }
   rec(mode==='near'?[L,L,L]:[H,H,H],baseCap,0);
   if(counter)break;
  }
  countRow(stat,a,rows);
  if(counter)break;
 }
 const totals=rows.reduce((z,r)=>{for(const k of Object.keys(z))z[k]+=r[k];return z;},mk());
 return {m,mode,num,den,bits,budget,first,last,maxDepth,totals,best,counter,rows};
}
const near=primeProjectiveCover(47,'near',23,64,8,12000000),wide=primeProjectiveCover(47,'wide',23,64,8,14000000);
for(const [x,s,b,l,p] of [[near,42570,2635326,1323542,15406],[wide,14190,3720272,1773588,93643]]){
 if(x.counter||x.totals.supports!==s||x.totals.boxes!==b||x.totals.mass!==l||x.totals.primitive!==p||x.totals.empty!==0||b!==2*(l+p)-s)throw Error('incomplete m47 cone cover');
}
console.log(JSON.stringify({verified:true,near,wide},null,2));
