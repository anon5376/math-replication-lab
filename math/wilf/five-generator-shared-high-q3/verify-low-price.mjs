
function theta(r,d,L,S) {
 const u=[0,Infinity,Infinity,Infinity];
 for(let k=0;k<4;k++)for(let h=0;h<4;h++)for(let j=0;j<4;j++){
  const v=(h+r+j*d)%4;u[v]=Math.min(u[v],u[h]+3*S+j*L);
 }
 const a=[];
 for(let t=0;t<3;t++)for(let h=0;h<4;h++){
  const v=[];for(let i=0;i<4;i++){let w=Infinity;for(let j=0;j<=t;j++)w=Math.min(w,t*S+j*L+u[(h-i-j*d+12)%4]);v.push(w);}
  a.push(v);
 }
 return a;
}
function dir(r,d,L,S){
 const w=Array(12).fill(Infinity),vis=new Uint8Array(12);w[0]=0;
 for(let j=0;j<12;j++){
  let i=-1;for(let x=0;x<12;x++)if(!vis[x]&&(i<0||w[x]<w[i]))i=x;
  const t=Math.floor(i/4),h=i%4,next=(t+1)%3,carry=next?0:r,p=4*next+(h+carry)%4,k=4*next+(h+carry+d)%4;
  vis[i]=1;w[p]=Math.min(w[p],w[i]+S);w[k]=Math.min(w[k],w[i]+S+L);
 }return w;
}
function largest(lo,hi,Q){
 let best=-Infinity,seen=new Set(),nodes=0,leaf=0;
 function go(a){
  const key=a.slice(1).join(",");if(seen.has(key))return;seen.add(key);nodes++;
  let sum=0,bad=null;
  for(let i=0;i<12;i++){
   const u=lo[i],v=hi[i];let floor=Infinity,ceil=Infinity;
   for(let k=0;k<4;k++){floor=Math.min(floor,u[k]+a[k]);ceil=Math.min(ceil,v[k]+a[k]);}
   sum+=ceil;
   if(floor>Q){
    const xs=[];for(let j=1;j<4;j++)if(u[j]<=Q)xs.push([j,Q-u[j]]);
    if(!xs.length)return;
    if(bad===null||xs.length<bad.length)bad=xs;
   }
  }
  if(sum<=best)return;
  if(bad===null){best=sum;leaf++;return;}
  for(const [j,x] of bad){const b=a.slice();b[j]=x;go(b);}
 }
 go([0,Infinity,Infinity,Infinity]);return {best,nodes,leaf};
}
function cart(lo,hi,Q){
 const v=[null,[Infinity],[Infinity],[Infinity]],R=lo.filter(a=>a[0]>Q);
 for(let k=1;k<4;k++){const s=new Set([Infinity]);for(const a of R)if(a[k]<=Q)s.add(Q-a[k]);v[k]=[...s];}
 let best=-Infinity;
 for(const a of v[1])for(const b of v[2])for(const c of v[3]){
  let ok=true;for(const x of R)if(x[1]+a>Q&&x[2]+b>Q&&x[3]+c>Q){ok=false;break;}
  if(!ok)continue;
  let s=0;for(const x of hi)s+=Math.min(x[0],x[1]+a,x[2]+b,x[3]+c);best=Math.max(best,s);
 }return best;
}
function proof(r,d,Lmax,S=40960){
 const K=157/40; // 81/20 - 1/8
 const fi=[[0,Lmax,2*S,12*S,0]],bad=[],c={nodes:0,leaves:0,witnessNodes:0,checks:0,depth:0};let min=Infinity;
 for(const l of [0,Lmax/2,Lmax])for(const q of [2*S,3*S,4*S,6*S,12*S]){
  const lo=theta(r,d,l,S),hi=theta(r,d,Lmax,S);const w=dir(r,d,l,S);
  if(w.some((v,i)=>v!==lo[i][0])||cart(lo,hi,q)!==largest(lo,hi,q).best)throw Error('independent price');
  c.checks++;
 }
 while(fi.length){
  const [a,b,x,y,k]=fi.pop(),v=largest(theta(r,d,a,S),theta(r,d,b,S),y),gap=264*x+157*S-40*v.best;
  c.nodes++;c.witnessNodes+=v.nodes;c.depth=Math.max(c.depth,k);
  if(gap>=0){c.leaves++;min=Math.min(min,gap);continue;}
  if(k>=32||b-a<=1&&y-x<=1){bad.push({a,b,x,y,k,gap});if(bad.length>=8)break;continue;}
  if(b-a>y-x){const s=(a+b)>>1;fi.push([a,s,x,y,k+1],[s,b,x,y,k+1]);}
  else{const s=(x+y)>>1;fi.push([a,b,x,s,k+1],[a,b,s,y,k+1]);}
 }
 if(!bad.length&&c.nodes!==2*c.leaves-1)throw Error('binary tree');
 return {r,d,Lmax,S,c,min,bad};
}
const S=40960;const rows=[proof(1,2,7*S/8,S),...[0,1,2,3].map(r=>proof(r,1,3*S/8,S))];
console.log(JSON.stringify(rows,null,2));
