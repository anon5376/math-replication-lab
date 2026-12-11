#!/usr/bin/env node
'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const root=__dirname,read=n=>fs.readFileSync(path.join(root,n),'utf8'),o=(v,...z)=>{if(!v)throw Error(JSON.stringify(z,(_,x)=>typeof x==='bigint'?x.toString():x));};
const out=x=>console.log(JSON.stringify(x,(_,v)=>typeof v==='bigint'?v.toString():v));
const expected=()=>JSON.parse(read('expected.json'));
function hashes(){
 for(const line of read('SHA256SUMS').trimEnd().split(/\r?\n/)){
  const m=line.match(/^([0-9a-f]{64})  ([a-zA-Z0-9_.-]+)$/);o(m,'bad checksum row',line);
  o(crypto.createHash('sha256').update(fs.readFileSync(path.join(root,m[2]))).digest('hex')===m[1],'frozen file hash mismatch',m[2]);
 }
}
function ideal(){
 const base=require('./ideal.js'),strong=require('./ideal76.js');
 const early=[[10,64],[70,664],[670,1264],[1270,1864],[1870,2464],[2470,3064],[3070,3664],[3670,4264],[4270,4864],[4870,5122]],later=[];
 for(let a=5128;a<=7564;a+=72)later.push([a,Math.min(a+66,7564)]);
 const fifteen=[[7570,7672],[7678,7780],[7786,7888]],seventeen=[[7894,7996],[8002,8104],[8110,8218]],nineteen=[[8224,8326],[8332,8434],[8440,8542]],strongParts=[];
 for(const [l,h]of [[10,640],[646,1294],[1300,2032]])for(let L=l;L<=h;L+=180){const H=Math.min(h,L+174);strongParts.push([L,H,[L,H,L+6*Math.floor((H-L)/12)]]);}
 const E=expected();
 for(const [tag,M,parts,tot]of [
  ['common initial',base,early,E.ideal.initial],['common extended',base,later,E.ideal.extension],
  ['common through 7888',base,fifteen,E.ideal.fifteen],['common through 8218',base,seventeen,E.ideal.seventeen],
  ['new common through 8542',base,nineteen,E.ideal.nineteen],['new stronger penalty 76',strong,strongParts,E.ideal.pen76]
 ]){
  const sums=[0,0,0,0];
  for(const [l,h,Q]of parts){
   const auditors=Q??(l===10?Array.from({length:10},(_,i)=>10+6*i):l>=7570?Array.from({length:(h-l)/6+1},(_,i)=>l+6*i):[l,h]);
   const z=M.range(l,h,auditors),d=[z.n,z.priceIntervals,z.localPieces,z.ends.reduce((a,b)=>a+b.ngraph,0)];
   d.forEach((v,i)=>{sums[i]+=v;});out({stage:tag,l,h,counts:d});
  }
  o(sums.join()===tot.join(),'ideal exact integer replay',tag,sums,tot);
 }
}
function frontier(){
 const E=expected(),A=require('./frontier-lib.js'),C=require('./price-cells.js'),a=Array(8).fill(0n);let widths=0,Rlast=0,smax=0;
 for(let R=10;R<=2032;R+=6){
  let model=null,u=0n;
  for(let s=(7*(R-1))%8;s<=A.widthCap(R);s+=8)if((R-1)*s>=39){
   const v=A.frontier(R,s);a[0]++;a[1]+=BigInt(v.M);a[2]+=BigInt(v.circ);a[3]+=BigInt(v.ideal);a[4]+=BigInt(v.heavy);a[5]+=BigInt(v.avg);
   if(!v.left)continue;
   if(s>=(R===10?235:232)&&model===null)model=C.actualModels(R);
   const G=s>=(R===10?235:232)?C.eligible(R,s,v.ranges,model):[],cut=G.reduce((c,[l,h])=>c+h-l,0);
   o(cut<=v.left,'escaped exact physical frontier',R,s,v,G);a[6]+=BigInt(cut);a[7]+=BigInt(v.left-cut);
   if(v.left>cut){widths++;Rlast=R;smax=Math.max(smax,s);u+=BigInt(v.left-cut);}
  }o(Number(u)===(E.frontierPerAspect[R]??0),'changed exact physical frontier',R,u);
 }
 o(a.map(String).join()===E.totals.join()&&widths===E.frontierWidths&&Rlast===E.Rlast&&smax===E.smax,'physical finite case counts',a,widths,Rlast,smax);
 out({stage:'disjoint actual finite frontier',totals:a,widths,Rlast,smax});
}
function allChunks(){
 const E=expected(),A=require('./frontier-lib.js'),M=require('./merge-receipts.js'),plan=Object.values(JSON.parse(read('interval-plan.json'))).flat();
 const key=(R,l,h)=>[R,l,h].join(':'),ids=new Set(plan.map(([R,l,h])=>key(R,l,h)));
 const raw=E.receiptFiles.flatMap(n=>JSON.parse(read(n)));o(ids.size===raw.length,'changed disjoint planned receipt count',ids.size,raw.length);
 for(const {R,l,h}of raw)o(ids.delete(key(R,l,h)),'unplanned receipt',R,l,h);
 const rows=M.merge(raw,A.widthCap);o(rows.length===E.stats.aspects,'expected residual aspect count',rows.length,E.stats);
 for(const a of rows)o(a.prices===E.frontierPerAspect[a.R],'closed wrong actual aspect price count',a.R,a.prices,E.frontierPerAspect[a.R]);
 o(Object.keys(E.frontierPerAspect).length===rows.length,'missing actual residual aspect');
 return {raw,rows};
}
function checkAxis(R,l,h,expectedRow){
 const M=require('./exact-solver.js'),z=M.checkAspect(R,l,h),json=JSON.parse(M.how(z));
 for(const k of Object.keys(expectedRow))o(JSON.stringify(json[k])===JSON.stringify(expectedRow[k]),'actual source axis or chunk changed',R,l,h,k,json[k],expectedRow[k]);
 out({stage:l===undefined?'exact original whole axis':'exact original width chunk',R,l,h,ledger:json});
}
function aspect(R){
 const x=allChunks().rows.find(a=>a.R===R);o(x,'not a nonempty exact residual aspect',R);
 checkAxis(R,undefined,undefined,x);
}
function chunk(R,l,h){
 const x=allChunks().raw.find(a=>a.R===R&&a.l===l&&a.h===h);o(x,'not a scheduled exact width chunk',R,l,h);
 checkAxis(R,l,h,x.ledger);
}
function controls(){for(const s of ['r4-tent-controls','source-controls','transfer-controls','far-2068-controls','old-guard-controls','heavy-controls','pure-controls','large-controls','labels','matching-controls','circular-controls','actual-interval-controls','affine-strip-controls'])require('./'+s+'.js');}
function r4(){const E=expected(),J=require('./r4-direct.js');for(const {lo,hi,...regular}of E.r4){const p=J(lo,hi);o(JSON.stringify(regular)===JSON.stringify(p),'aspect four block changed',lo,hi,regular,p);out({stage:'exact aspect-four block',lo,hi,summary:p});}}
function all(){hashes();ideal();frontier();controls();r4();for(const x of allChunks().raw)checkAxis(x.R,x.l,x.h,x.ledger);}
const [arg,...args]=process.argv.slice(2);
if(!arg||arg==='--help')console.log('node run.js --hashes | --controls | --ideal | --frontier | --aspect R | --chunk R lo hi | --r4 | --full');
else if(arg==='--full')all();
else{
 hashes();if(arg==='--hashes')out({hashes:'passed'});
 else if(arg==='--ideal')ideal();
 else if(arg==='--frontier')frontier();
 else if(arg==='--r4')r4();
 else if(arg==='--controls')controls();
 else if(arg==='--aspect'&&args.length===1)aspect(Number(args[0]));
 else if(arg==='--chunk'&&args.length===3)chunk(...args.map(Number));
 else o(false,'invalid replay command',arg,args);
}
