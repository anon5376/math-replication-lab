#!/usr/bin/env node
'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const root=__dirname,read=n=>fs.readFileSync(path.join(root,n),'utf8'),hit=(x,...u)=>{if(!x)throw Error(JSON.stringify(u,(_,v)=>typeof v==='bigint'?v.toString():v));};
function hashes(){
 for(const line of read('SHA256SUMS').trimEnd().split(/\r?\n/)){
  const m=line.match(/^([0-9a-f]{64})  ([a-zA-Z0-9_.-]+)$/);hit(m,'bad checksum row',line);
  hit(crypto.createHash('sha256').update(fs.readFileSync(path.join(root,m[2]))).digest('hex')===m[1],'staged file hash mismatch',m[2]);
 }
}
const out=x=>console.log(JSON.stringify(x,(_,v)=>typeof v==='bigint'?v.toString():v));
const expected=()=>JSON.parse(read('expected.json'));
function ideal(){
 const K=require('./ideal.js'),early=[[10,64],[70,664],[670,1264],[1270,1864],[1870,2464],[2470,3064],[3070,3664],[3670,4264],[4270,4864],[4870,5122]],later=[];
 for(let a=5128;a<=7564;a+=72)later.push([a,Math.min(a+66,7564)]);
 for(const [x,parts,tot]of [['initial',early,[853,733154,26616772,140]],['extension',later,[407,862636,31161548,408]]]){
  const sums=[0,0,0,0];for(const [lo,hi]of parts){
   const z=K.range(lo,hi,lo===10?Array.from({length:10},(_,i)=>10+6*i):[lo,hi]);
   [z.n,z.priceIntervals,z.localPieces,z.ends.reduce((v,e)=>v+e.ngraph,0)].forEach((v,i)=>{sums[i]+=v;});
   out({stage:'ideal-'+x,lo,hi,actual:z.n,priceIntervals:z.priceIntervals,localPieces:z.localPieces});
  }hit(sums.join()===tot.join(),'ideal exact interval total',x,sums,tot);
 }
}
function frontier(){
 const A=require('./frontier-lib.js'),C=require('./price-cells.js'),E=expected(),a=Array(8).fill(0n);let above=0,Rmax=0,smax=0;
 for(let R=10;R<=1492;R+=6){
  let model=null,r0=0n;
  for(let s=(R-1)%8;s<=2787;s+=8)if((R-1)*s>=33){
   const v=A.frontier(R,s);a[0]++;a[1]+=BigInt(v.M);a[2]+=BigInt(v.circ);a[3]+=BigInt(v.ideal);a[4]+=BigInt(v.heavy);a[5]+=BigInt(v.avg);
   if(!v.left)continue;
   if(s>=163&&model===null)model=C.actualModels(R);
   const P=s>=163?C.eligible(R,s,v.ranges,model):[],cut=P.reduce((c,[l,h])=>c+h-l,0);
   hit(cut<=v.left,'escaped residual intervals',R,s,v,P);
   a[6]+=BigInt(cut);a[7]+=BigInt(v.left-cut);if(v.left>cut){above++;Rmax=R;smax=Math.max(smax,s);r0+=BigInt(v.left-cut);}
  }
  if(r0>0n){hit(R<=568,'unexpected unresolved analytic aspect',R,r0);hit(E.frontierPerAspect[R]===Number(r0),'changed sharp frontier count',R,r0);}
 }
 hit(a.map(String).join()===E.frontierTotals.join()&&above===E.widthsLeft&&Rmax===568&&smax===2001,'physical finite cuts or seam counts',a,above,Rmax,smax);
 out({stage:'disjoint complete physical frontier',totals:a,widthsLeft:above,Rmax,smax});
}
function aspect(R){
 const E=expected(),r=E.rows.find(x=>x.R===R);hit(r,'not a recorded exact-aspect row',R);
 const M=require('./'+r.engine+'.js'),z=r.engine==='direct-old'?M.directAspect(R):M.checkAspect(R);
 const flat=JSON.parse(JSON.stringify(z,(_,v)=>typeof v==='bigint'?v.toString():v));
 for(const k of Object.keys(r.record)){
  if(k==='audit')continue;
  hit(JSON.stringify(flat[k])===JSON.stringify(r.record[k]),'exact recorded axis mismatch',R,k,flat[k],r.record[k]);
 }
 out({stage:'exact source axis',engine:r.engine,R,verified:z});
}
function all(){
 hashes();ideal();frontier();
 for(const s of ['r4-transfer','r4-foil','r4-direct','transfer-controls','price-controls','clearance-controls','pure-controls','large-controls','actual-modulo-foil'])require('./'+s+'.js');
 const R=require('./gap-route-checks.js');out({stage:'literal gap-route controls',rows:R.checks()});
 const e=expected(),cover=new Set(e.rows.map(r=>r.R));
 for(const R of Object.keys(e.frontierPerAspect).map(Number))hit(cover.has(R),'missing exact physical coverage',R);
 for(const {R}of e.rows)aspect(R);
}
const [arg,...args]=process.argv.slice(2);
if(!arg||arg==='--help')console.log('node run.js --hashes | --controls | --ideal | --frontier | --aspect R | --full');
else if(arg==='--full')all();
else{hashes();if(arg==='--hashes')out({hashes:'passed'});else if(arg==='--ideal')ideal();else if(arg==='--frontier')frontier();else if(arg==='--aspect'&&args.length===1)aspect(Number(args[0]));else if(arg==='--controls'){
 for(const s of ['r4-transfer','r4-foil','transfer-controls','price-controls','clearance-controls','pure-controls','large-controls','actual-modulo-foil'])require('./'+s+'.js');
}else hit(false,'invalid replay command',arg,args);}
