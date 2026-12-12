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

function verifyNear(r){
 if(r.counter||r.num!==2||r.den!==5||r.bits!==8||r.stats.length!==41||r.supports!==31980||r.boxes!==2434522||r.points!==2386200||r.cut!==1233251)throw Error('incomplete near cone');
 for(let i=0;i<41;i++){
   const z=r.stats[i];
   if(z.a!==i+2||z.supports!==780||z.boxes!==2*z.covered-z.supports)throw Error('near per-residue binary coverage');
 }
 return r;
}
const near=verifyNear(cheapImbalanceProjective(2,5,8,8000000));
console.log(JSON.stringify({near},null,2));
