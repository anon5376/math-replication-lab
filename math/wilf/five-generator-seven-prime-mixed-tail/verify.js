"use strict";
const assert=require("node:assert/strict");
const expected={37:[6545,9,125,185],41:[9139,12,120,205],43:[10660,14,120,215],47:[14190,13,135,235],53:[20825,19,130,265],59:[29260,12,211,354],61:[32509,14,204,366]};
let orbits=0, physical=0;
for(const m of [37,41,43,47,53,59,61]){
  let n=0, gate=0, minW=0, minC=1;
  const d=new Int32Array(m),used=new Uint8Array(m);
  for(let a=2;a<m;a++)for(let b=a+1;b<m;b++)for(let c=b+1;c<m;c++){
    n++; d.fill(1000); used.fill(0); d[0]=0;
    const edges=[[a,1],[b,1],[c,1],[1,2]];
    let H=0,S=0;
    for(let i=0;i<m;i++){
      let u=-1,z=1000;
      for(let j=0;j<m;j++)if(!used[j]&&d[j]<z){z=d[j];u=j;}
      assert(u>=0); used[u]=1; H=z; S+=z;
      for(const [r,w] of edges){const v=(u+r)%m;if(z+w<d[v])d[v]=z+w;}
    }
    const C=m*H,W=4*C-5*S;
    if(n===1||W*minC<minW*C){minW=W;minC=C;}
    const A=(m-1)*((3*2122-2*609)*m+10*2122*S);
    const B=2*m*(2122*W-609*C);
    assert(B>0&&Number.isSafeInteger(A+B));
    gate=Math.max(gate,Math.floor((A+B-1)/B));
  }
  assert.deepEqual([n,gate,minW,minC],expected[m]);
  orbits+=n;physical+=n*(m-1);
  console.log({m,orbits:n,physical:n*(m-1),gate,limitingRatio:minW+"/"+minC});
}
assert.equal(orbits,123128);assert.equal(physical,6432160);

