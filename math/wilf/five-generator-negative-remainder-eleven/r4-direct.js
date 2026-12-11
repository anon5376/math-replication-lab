const {ascii,sn,toN,originalFast,mx,CL,ok,actualW,corridor,how}=require('./physical-core.js');
let rows=0,prices=0,intervals=0,endpoints=0,min=null,where=null;
let controls=0,maxCap=0n,maxSum=0n,all=[];
for(let s=13;s<=2061;s+=8){
 const S=ascii(4,s,11,0,-1),J=4n*S.x-1n,memo=new Map(),run=originalFast(sn(S),s>=44),tiny=s<11;
 const H=ascii(4,s,11,2n*J,-1),rays=4n*(tiny?S.s:CL(S.s,11n))+1n,cap=rays*H.w+(S.s+1n)*S.B+5n*H.a+S.u,sum=BigInt(Math.max(4,Math.ceil(s/11))+1)*S.A*S.B;
 ok(cap<2n**53n&&sum<5n*10n**15n,"exact arithmetic cap",s,cap,sum);
 maxCap=mx(maxCap,cap);maxSum=mx(maxSum,sum);
 const at=j=>{
  if(!memo.has(j)){
   const L=ascii(4,s,11,2*j,-1),Y=run(sn(L));memo.set(j,Y);
   if(s%127===3||s===13||s===21||s===2061){
    const X=tiny?actualW(sn(L)):corridor(L);
    ok(Y.F+1===Number(tiny?X.F+1:X.C)&&Y.g===BigInt(X.g)&&Y.W===BigInt(X.W),"literal fast/slow differential",s,j,Y,X);controls++;
   }
  }
  return memo.get(j);
 };
 const q=[[0,Number(J)]];rows++;prices+=Number(J+1n);let local=null,locus=null,hit=0;
 while(q.length){const [l,h]=q.pop(),a=at(l),b=at(h),W=4n*BigInt(a.F+1)-5n*b.g;if(W>0n){intervals++;hit+=h-l+1;if(local===null||W<local){local=W;locus=[s,2*l,2*h];}}else{ok(l<h,"true singleton outdoors",s,l,a);const m=(l+h)>>1;q.push([l,m],[m+1,h]);}}
 ok(hit===Number(J+1n),"exact all physical row",s,hit,J);endpoints+=memo.size;all.push([local,locus]);
 if(min===null||local<min){min=local;where=locus;}
}
all.sort((a,b)=>a[0]<b[0]?-1:1);
const audit=[];
for(const [m,[s,l,h]]of all.slice(0,16)){const X=actualW(sn(ascii(4,s,11,l,-1))),Y=actualW(sn(ascii(4,s,11,h,-1)));ok(4n*BigInt(X.F+1)-5n*BigInt(Y.g)===m,"literal independently audited minimum",s,l,h,X,Y,m);audit.push([s,l,h,m]);}
const answer={rows,prices,intervals,endpoints,min,where,maxCap,maxSum,controls,audit};console.log(how(answer)); module.exports=JSON.parse(how(answer));
