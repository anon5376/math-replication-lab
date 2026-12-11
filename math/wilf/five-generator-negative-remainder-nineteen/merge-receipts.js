
'use strict';
const stats=['widthRows','leftwidths','prices','routePrices','exactPrices','routeIntervals','exactIntervals','routeEvaluations','exactEvaluations','pureExacts'];
const ok=(x,...v)=>{if(!x)throw Error(JSON.stringify(v));};
function merge(chunks,capOf){
 const rows=new Map(),id=new Set();
 for(const row of chunks){
  const {R,l,h,ledger}=row,k=R+':'+l+':'+h;
  ok(!id.has(k)&&Number.isSafeInteger(R)&&Number.isSafeInteger(l)&&Number.isSafeInteger(h)&&l<=h&&ledger.R===R,"duplicate or altered physical receipt",row);
  id.add(k);if(!rows.has(R))rows.set(R,[]);rows.get(R).push(row);
 }
 const out=[];
 for(const [R,x]of [...rows.entries()].sort((a,b)=>a[0]-b[0])){
  x.sort((a,b)=>a.l-b.l);
  ok(x[0].l===1&&x.at(-1).h===capOf(R),"width interval limits changed",R,x[0],x.at(-1),capOf(R));
  const y={R};for(const k of stats)y[k]=0;
  let minimum=null,where=null,arith=null,audit=null;
  for(let j=0;j<x.length;j++){
   const {l,h,ledger:k}=x[j];
   if(j)ok(l===x[j-1].h+1,"width interval gap or overlap",R,x[j-1],x[j]);
   let w=0;for(let s=(7*(R-1))%8;s<=h;s+=8)if(s>=l&&(R-1)*s>=39)w++;
   ok(k.widthRows===w&&k.prices===k.routePrices+k.exactPrices,"changed real source width or price count",R,l,h,w,k);
   for(const q of stats)y[q]+=k[q];
   if(k.minimum!==null&&(minimum===null||BigInt(k.minimum)<BigInt(minimum))){minimum=k.minimum;where=k.where;audit=k.audit;}
   if(k.arith!==null){
    const a=k.arith;
    if(arith===null)arith={...a};
    else{
     if(BigInt(a.cap)>BigInt(arith.cap))arith.cap=a.cap;
     if(BigInt(a.sum)>BigInt(arith.sum))arith.sum=a.sum;
     arith.numericFallback+=a.numericFallback;arith.bigIntFallback+=a.bigIntFallback;
    }
   }
  }
  out.push({...y,minimum,where,arith,audit});
 }
 return out;
}
module.exports={merge};
