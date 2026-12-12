function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}

function m48OrbitStats(target){
 const m=48,U=[];for(let u=1;u<m;u++)if(gcd(u,m)===1)U.push(u);
 function key(R){return ((R[0]*m+R[1])*m+R[2])*m+R[3];}
 function image(R,u,j){
  const S=R.map(r=>r*u%m);if(j===2&&S[2]>S[3])[S[2],S[3]]=[S[3],S[2]];return S;
 }
 const out=[];
 for(const p of target){
  const g=p.chain[0],j=p.chain.indexOf(1)+1,H=U.filter(u=>u*g%m===g),fix=H.map(()=>0),hist={};
  const row={chain:p.chain,g,rank:j,roles:0,reps:0,rolesRepresented:0,kernel:H,fix,hist,sharedRoles:0,sharedReps:0,allU:U.length};
  for(let b=1;b<m;b++)if(b!==g)for(let c=1;c<m;c++)if(c!==b&&c!==g)for(let d=j===2?c+1:1;d<m;d++)if(d!==g&&d!==b&&d!==c){
   const R=[g,b,c,d];let x=m,ok=true;
   for(let i=0;i<4;i++)if((x=gcd(x,R[i]))!==p.chain[i]){ok=false;break;}
   if(!ok)continue;
   row.roles++;
   const q=p.chain[j-2],high=R.slice(j-1).map(r=>r%q);
   const shared=new Set(high).size<high.length;row.sharedRoles+=shared;
   const k=key(R),A=H.map(u=>key(image(R,u,j)));
   for(let i=0;i<H.length;i++)if(A[i]===k)fix[i]++;
   if(Math.min(...A)!==k)continue;
   const n=new Set(A).size;
   row.reps++;row.rolesRepresented+=n;hist[n]=(hist[n]??0)+1;row.sharedReps+=shared;
  }
  if(row.roles!==p.role||row.rolesRepresented!==row.roles||fix.reduce((a,b)=>a+b,0)!==H.length*row.reps||fix[0]!==row.roles)throw Error('Burnside and strict role orbit inventory disagree');
  out.push(row);
 }
 return out;
}
const p=[{"chain":[2,1,1,1],"role":23760,"Cmin":275,"Hmin":51},{"chain":[2,2,1,1],"role":23232,"Cmin":262,"Hmin":53},{"chain":[3,1,1,1],"role":31680,"Cmin":251,"Hmin":52},{"chain":[3,3,1,1],"role":19712,"Cmin":272,"Hmin":55},{"chain":[4,1,1,1],"role":23760,"Cmin":275,"Hmin":53},{"chain":[4,2,1,1],"role":12672,"Cmin":281,"Hmin":55},{"chain":[4,4,1,1],"role":10560,"Cmin":287,"Hmin":57},{"chain":[6,1,1,1],"role":15840,"Cmin":284,"Hmin":55},{"chain":[6,2,1,1],"role":16896,"Cmin":287,"Hmin":57},{"chain":[6,3,1,1],"role":11264,"Cmin":295,"Hmin":58},{"chain":[6,6,1,1],"role":4224,"Cmin":321,"Hmin":61},{"chain":[8,1,1,1],"role":23760,"Cmin":289,"Hmin":57},{"chain":[8,2,1,1],"role":12672,"Cmin":295,"Hmin":59},{"chain":[8,4,1,1],"role":6336,"Cmin":305,"Hmin":61},{"chain":[8,8,1,1],"role":4224,"Cmin":335,"Hmin":65},{"chain":[12,1,1,1],"role":15840,"Cmin":307,"Hmin":61},{"chain":[12,2,1,1],"role":8448,"Cmin":302,"Hmin":63},{"chain":[12,3,1,1],"role":11264,"Cmin":296,"Hmin":64},{"chain":[12,4,1,1],"role":8448,"Cmin":326,"Hmin":65},{"chain":[12,6,1,1],"role":2816,"Cmin":339,"Hmin":67},{"chain":[12,12,1,1],"role":1408,"Cmin":449,"Hmin":73}];const r=m48OrbitStats(p);if(r.length!==21||r.reduce((n,y)=>n+y.roles,0)!==288816||r.reduce((n,y)=>n+y.reps,0)!==84898)throw Error('residual partition');console.log(JSON.stringify(r));
