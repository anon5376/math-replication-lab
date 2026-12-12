// Exact projective Wilf certificate, multiplicity 43 and embedding dimension 5.
// Requires no packages. Run with Node.js.

function bound2(C,w,S,alpha,beta){
 let above=0,cap=0;
 for(const x of w){above+=x>C;cap+=Math.min(x,C);}
 if(alpha>=beta*above)return alpha*C-beta*cap;
 const xs=w.slice().sort(),i=Math.floor((43*beta-alpha+beta-1)/beta)-1;
 const z=xs[i];if(!(z>C))throw Error('exact clipped index');
 let y=0;for(const x of xs)y+=Math.min(x,z);
 const q=alpha*z-beta*y;
 if(q<alpha*C-beta*S)throw Error('clipped below simple bound');
 return q;
}


function cheapImbalanceProjective(num=2,den=5,bits=8,budget=12000000,first=2,last=42){
 const m=43,L=1<<bits,H=3*L/2,alpha=43*(4*den-num),beta=5*den;
 const ORD=Array.from({length:m},(_,r)=>Uint8Array.from({length:2*m},(_,i)=>i*r%m));
 const base=new Int32Array(m);for(let i=0;i<m;i++)base[i]=L*i;
 let points=0,boxes=0,supports=0,cut=0,depth=0,best=null,counter=null;
 const stats=[];
 function add(w,X,idx){
  const out=new Int32Array(m);let z=Infinity,c=0;
  for(let i=0;i<86;i++,c+=X){const r=idx[i],x=w[r]-c;if(x<z)z=x;if(i>=43)out[r]=z+c;}
  return out;
 }
 for(let a=first;a<=last;a++){
  const cheap=new Map();
  function low(s){let w=cheap.get(s);if(!w){w=add(base,s,ORD[a]);cheap.set(s,w);}return w;}
  const U=low(H),M=Math.max(...U)+1;
  const st={a,supports:0,boxes:0,evaluated:0,covered:0};
  for(let b=2;b<m;b++)if(b!==a)for(let c=b+1;c<m;c++)if(c!==a){
    supports++;st.supports++;const xb=U[b],yb=U[c];
    if(xb<H||yb<H)throw Error('base ineligible residue');
    const cache=new Map(),prefix=new Map();
    function at(s,x,y){
      const f=s*M+x,key=f*M+y;let q=cache.get(key);if(q)return q;
      let w=prefix.get(f);if(!w){w=add(low(s),x,ORD[b]);prefix.set(f,w);}
      w=add(w,y,ORD[c]);let C=0,S=0;for(const z of w){C=Math.max(C,z);S+=z;}
      const nu=172*C-5*S,de=43*C;
      q={C,S,w,nu,de};cache.set(key,q);points++;st.evaluated++;
      if(!best||nu*best.den<best.num*de){best={a,b,c,s,x,y,L,C,S,num:nu,den:de};}
      if(alpha*C-beta*S<0&&!counter)counter={reason:'virtual point below proposed bound',a,b,c,s,x,y,L,C,S,num:nu,den:de,w:Array.from(w)};
      return q;
    }
    function branch(l,u,k){
      if(counter)return;
      const s=l[0],x=Math.max(l[1],s),y=Math.max(l[2],s),Z=Math.min(u[0],u[1],u[2]);
      if(s>Z||x>u[1]||y>u[2])return;
      if(++boxes>budget){counter={reason:'budget',a,b,c,l,u,L};return;}
      st.boxes++;depth=Math.max(depth,k);
      l=[s,x,y];u=[Z,u[1],u[2]];
      const x0=at(...l),y0=at(...u);if(counter)return;
      if(alpha*x0.C-beta*y0.S>=0||bound2(x0.C,y0.w,y0.S,alpha,beta)>=0){cut++;st.covered++;return;}
      let i=-1;
      for(let j=0;j<3;j++)if(u[j]-l[j]>1&&(i===-1||(u[j]-l[j])/l[j]>(u[i]-l[i])/l[i]))i=j;
      if(i<0){counter={reason:'unresolved mesh rectangle',a,b,c,l,u,L};return;}
      const h=(l[i]+u[i])>>1,lo=l.slice(),hi=u.slice();hi[i]=h;lo[i]=h;branch(l,hi,k+1);branch(lo,u,k+1);
    }
    branch([L,L,L],[H,xb,yb],0);
    if(counter)return {num,den,bits,budget,points,boxes,supports,cut,depth,best,counter,stats:[...stats,st]};
  }
  stats.push(st);
 }
 return {num,den,bits,budget,points,boxes,supports,cut,depth,best,counter,stats};
}

function threeHeavyCone(num=2,den=5,bits=8,budget=9000000,first=2,last=40,ratioMinNumerator=3,ratioMinDenominator=2){
 const m=43,L=1<<bits,t0=ratioMinNumerator*L/ratioMinDenominator,alpha=43*(4*den-num),beta=5*den;
 if(!Number.isInteger(t0)||t0< L)throw Error('rational lower cone not on dyadic scale');
 const base=new Int32Array(m),ORD=Array.from({length:m},(_,r)=>Uint8Array.from({length:2*m},(_,i)=>i*r%m));
 for(let r=0;r<m;r++)base[r]=r*L;
 let points=0,boxes=0,supports=0,cut=0,impossible=0,shrinks=0,depth=0,counter=null,best=null;
 const stats=[];
 function add(w,X,idx){
   const out=new Int32Array(m);let z=Infinity,c=0;
   for(let i=0;i<86;i++,c+=X){const r=idx[i],x=w[r]-c;if(x<z)z=x;if(i>=43)out[r]=z+c;}
   return out;
 }
 for(let a=first;a<=last;a++){
   const st={a,supports:0,boxes:0,points:0,cut:0,impossible:0,shrinks:0};
   for(let b=a+1;b<=41;b++)for(let c=b+1;c<=42;c++){
     const R=[a,b,c],U=R.map(x=>x*L),M=c*L+1,cache=new Map(),pref0=new Map(),pref1=new Map(),omit0=new Map(),omit1=new Map(),omit2=new Map();
     supports++;st.supports++;
     function base0(x){let w=pref0.get(x);if(!w){w=add(base,x,ORD[a]);pref0.set(x,w);}return w;}
     function base01(x,y){const k=x*M+y;let w=pref1.get(k);if(!w){w=add(base0(x),y,ORD[b]);pref1.set(k,w);}return w;}
     function at(p){
       const [x,y,z]=p,f=x*M+y,key=f*M+z;
       let v=cache.get(key);if(v)return v;
       const w=add(base01(x,y),z,ORD[c]);let C=0,S=0;
       for(const w0 of w){C=Math.max(C,w0);S+=w0;}
       const nu=172*C-5*S,de=43*C;
       v={C,S,w,nu,de};cache.set(key,v);
       points++;st.points++;
       if(!best||nu*best.den<best.num*de)best={R,p:p.slice(),L,C,S,num:nu,den:de};
       return v;
     }
     function omitted(p,i){
       const [x,y,z]=p;
       if(i===0){
         const k=y*M+z;let w=omit0.get(k);if(w===undefined){w=add(add(base,y,ORD[b]),z,ORD[c])[a];omit0.set(k,w);}return w;
       }
       if(i===1){
         const k=x*M+z;let w=omit1.get(k);if(w===undefined){w=add(base0(x),z,ORD[c])[b];omit1.set(k,w);}return w;
       }
       const k=x*M+y;let w=omit2.get(k);if(w===undefined){w=base01(x,y)[c];omit2.set(k,w);}return w;
     }
     function consider(p,v){
       if(alpha*v.C-beta*v.S>=0)return false;
       const om=p.map((_,i)=>omitted(p,i));
       if(om.some((z,i)=>z<=p[i]))return false;
       counter={reason:'strictly primitive virtual point below proposed bound',R,p:p.slice(),L,C:v.C,S:v.S,num:v.nu,den:v.de,om,w:Array.from(v.w)};
       return true;
     }
     function branch(l,u,k){
       if(counter)return;
       if(++boxes>budget){counter={reason:'budget',R,l,u,L};return;}
       st.boxes++;depth=Math.max(depth,k);
       let B=at(l),E=at(u);
       if(consider(l,B)||consider(u,E))return;
       if(alpha*B.C-beta*E.S>=0||bound2(B.C,E.w,E.S,alpha,beta)>=0){cut++;st.cut++;return;}
       const up=u.slice();let changed=false;
       for(let i=0;i<3;i++){
         const w=omitted(up,i);
         if(l[i]>=w){impossible++;st.impossible++;return;}
         if(up[i]>w){up[i]=w;changed=true;shrinks++;st.shrinks++;}
       }
       if(changed){
         u=up;E=at(u);if(consider(u,E))return;
         if(alpha*B.C-beta*E.S>=0||bound2(B.C,E.w,E.S,alpha,beta)>=0){cut++;st.cut++;return;}
       }
       let i=-1;for(let j=0;j<3;j++)if(u[j]-l[j]>1&&(i<0||(u[j]-l[j])/l[j]>(u[i]-l[i])/l[i]))i=j;
       if(i<0){counter={reason:'unresolved mesh box',R,l,u,L,lower:B.nu/B.de,upper:E.nu/E.de};return;}
       const x=(l[i]+u[i])>>1,lo=l.slice(),hi=u.slice();hi[i]=x;lo[i]=x;branch(l,hi,k+1);branch(lo,u,k+1);
     }
     branch([t0,t0,t0],U,0);
     if(counter)return {num,den,bits,budget,points,boxes,supports,cut,impossible,shrinks,depth,best,counter,stats:[...stats,st]};
   }
   stats.push(st);
 }
 return {num,den,bits,budget,points,boxes,supports,cut,impossible,shrinks,depth,best,counter,stats};
}

function verifyNear(r){
 if(r.counter||r.num!==2||r.den!==5||r.bits!==8||r.stats.length!==41||r.supports!==31980||r.boxes!==2434522||r.points!==2386200||r.cut!==1233251)throw Error('incomplete near cone');
 for(let i=0;i<41;i++){
   const z=r.stats[i];
   if(z.a!==i+2||z.supports!==780||z.boxes!==2*z.covered-z.supports)throw Error('near per-residue binary coverage');
 }
 return r;
}

function verifyWide(r){
 if(r.counter||r.num!==2||r.den!==5||r.bits!==8||r.stats.length!==39||r.supports!==10660||r.boxes!==3005804||r.points!==2708708||r.cut!==1439410||r.impossible!==68822||r.shrinks!==216837)throw Error('incomplete wide cone');
 for(let i=0;i<39;i++){
   const z=r.stats[i],a=i+2,N=(42-a)*(41-a)/2;
   if(z.a!==a||z.supports!==N||z.boxes!==2*(z.cut+z.impossible)-z.supports)throw Error('wide per-residue binary coverage');
 }
 return r;
}
const near=verifyNear(cheapImbalanceProjective(2,5,8,8000000));
const wide=verifyWide(threeHeavyCone(2,5,8,10000000));
console.log(JSON.stringify({verified:true,near,wide},null,2));
