
const ok=(x,...z)=>{if(!x)throw z;};
function labels(n,q,kind){
 const e=2*n+3*q,out=[];
 for(let f=0;f<5;f++)for(let i=0;i<2;i++)for(let k=0;k<4;k++){
  const j=3*k+6*i+[0,2,4,1,-1][f],c=[0,-2*q,-4*q,2*n-q,2*n+q][f]-2*(e-1)*i-e*k;
  let U;
  if(j===-1)U=[-1,0];
  else if(j===0)U=[0];
  else{
   const h=kind===4?j+2*i-16:kind===10?3*j+2*i-40:j-12.5;
   const direction=h||c+4*e;
   U=direction<0?[0,1]:direction>0?[1,2]:[1];
  }
  for(const u of U)out.push({key:[f,i,k,u].join(),v:-4*e*u-c});
 }
 return out;
}
function expect(n,q,kind){
 const e=2*n+3*q;
 return [kind===4?-4*e-2*n+q:-5*e-2+4*q,kind===4?4*e-2+(q>1?2*q:0):kind===10?Math.max(4*e-2,3*e+4*q):4*e-2];
}
let finite=0,tails=0,checked=0,actual=0;
for(const n of [2,3,4])for(const kind of [4,10,16]){
 const start=n===4?-1:1,last=2*n-1;
 const at=q=>Object.fromEntries(labels(n,q,kind).map(x=>[x.key,x.v]));
 for(let q=start;q<=last;q+=2){
  const a=at(q),[l,h]=expect(n,q,kind),t=Object.values(a);
  ok(Math.min(...t)===l&&Math.max(...t)===h,"finite exact labels",n,q,kind,l,h,t);finite++;checked+=t.length;
 }
 const b=at(last),d=at(last+2),E=expect(n,last,kind),H=expect(n,last+2,kind);
 for(const k of Object.keys(b)){
  ok(d[k]-b[k]>=H[0]-E[0]&&d[k]-b[k]<=H[1]-E[1],"all-tail affine slopes",n,kind,k,b,d,E,H);
 }
 for(let i=0;i<2;i++)ok(Object.keys(b).some(k=>b[k]===E[i]&&d[k]===H[i]),"same label actually attains the bound along the whole ray",n,kind,b,d,E,H);
 tails++;checked+=Object.keys(b).length;
}
for(let e=5;e<=255;e+=2)for(const R of [4,10,16,22,100,1000]){
 const n=2+((-e-2)%3+3)%3,q=(e-2*n)/3,kind=R<=10?R:16;
 let s=6*e;while(((R-1)*s-e)%8!==4)s++;
 const A=R*s-e,L=[];for(let f=0;f<5;f++)for(let i=0;i<2;i++)for(let k=0;k<4;k++){
  const j=3*k+6*i+[0,2,4,1,-1][f],c=[0,-2*q,-4*q,2*n-q,2*n+q][f]-2*(e-1)*i-e*k,
    W=((R-1)*j/3+2*i)*s+c;
  ok(W%4===0,"literal raw integral",e,R,s,f,i,k,W);
  for(const U of new Set([Math.floor(W/(4*A)),Math.ceil(W/(4*A))]))L.push(-4*e*U-c);
 }
 const [a,b]=expect(n,q,kind);ok(Math.min(...L)===a&&Math.max(...L)===b,"independent physical floors",e,R,s,a,b,L);actual++;
}
console.log(JSON.stringify({finite,tails,checked,actual}));
