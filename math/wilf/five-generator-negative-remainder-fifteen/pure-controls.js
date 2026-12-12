
const F=require('./physical-core.js'),examples=[];
for(const [R,s]of [[34,147],[16,5],[28,33],[46,135],[106,147],[4,801]]){
 const S=F.ascii(R,s,15,0,-1),last=4n*S.x-1n;let safe=null,naive=null;
 for(let j=0n;j<=last;j++){
  const X=F.ascii(R,s,15,2n*j,-1),Q=F.pure(X);
  if(Q.dom&&safe===null){const Y=F.actualW(F.toN(X));F.ok(BigInt(Y.F+1)===Q.C&&BigInt(Y.g)===Q.g,"weighted pure-only proof checked by literal graph",R,s,j,Q,Y);safe={R,s,T:2n*j,Q,Y};}
  if(Q.unweighted&&!Q.dom&&naive===null){const Y=F.actualW(F.toN(X));if(BigInt(Y.g)<Q.g)naive={R,s,T:2n*j,Q,Y};}
  if(safe&&naive)break;
 }
 examples.push({R,s,safe,naive});
}
F.ok(examples.filter(x=>x.safe).length>=4&&examples.filter(x=>x.naive).length>=4,"weighted cutoff vs unweighted false positive",examples);
console.log(F.how(examples));
