#!/usr/bin/env node
'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const root=__dirname,read=n=>fs.readFileSync(path.join(root,n),'utf8'),hit=(x,...u)=>{if(!x)throw Error(JSON.stringify(u,(_,v)=>typeof v==='bigint'?v.toString():v));};
const out=x=>console.log(JSON.stringify(x,(_,v)=>typeof v==='bigint'?v.toString():v));
const expected=()=>JSON.parse(read('expected.json'));
function hashes(){
 for(const line of read('SHA256SUMS').trimEnd().split(/\r?\n/)){
  const m=line.match(/^([0-9a-f]{64})  ([a-zA-Z0-9_.-]+)$/);hit(m,'bad checksum row',line);
  hit(crypto.createHash('sha256').update(fs.readFileSync(path.join(root,m[2]))).digest('hex')===m[1],'frozen file hash mismatch',m[2]);
 }
}

function ideal(){
 const base=require('./ideal.js'),strong=require('./ideal40.js');
 const early=[[10,64],[70,664],[670,1264],[1270,1864],[1870,2464],[2470,3064],[3070,3664],[3670,4264],[4270,4864],[4870,5122]],later=[];
 for(let a=5128;a<=7564;a+=72)later.push([a,Math.min(a+66,7564)]);
 const ending=[[7570,7672],[7678,7780],[7786,7888]],higher=[[10,124,[10,16,22,124]],[130,376,[130,256,376]],[382,622,[382,502,622]],[628,868,[628,748,868]],[874,946,[874,910,946]]];
 for(const [tag,M,parts,expected]of [
  ['replayed common initial',base,early,[853,733154,26616772,140]],
  ['replayed common extended',base,later,[407,862636,31161548,408]],
  ['new common continuation',base,ending,[54,139347,5030640,324]],
  ['new seventeen common continuation',base,[[7894,7996],[8002,8104],[8110,8218]],[55,147923,5339620,330]],
  ['new stronger physical-penalty model',strong,higher,[157,25670,964996,85]]
 ]){
  const sums=[0,0,0,0];
  for(const [l,h,Q]of parts){
   const auditors=Q??(l===10?Array.from({length:10},(_,i)=>10+6*i):l>=7570?Array.from({length:(h-l)/6+1},(_,i)=>l+6*i):[l,h]);
   const z=M.range(l,h,auditors),d=[z.n,z.priceIntervals,z.localPieces,z.ends.reduce((a,b)=>a+b.ngraph,0)];
   d.forEach((v,i)=>{sums[i]+=v;});out({stage:tag,l,h,counts:d});
  }
  hit(sums.join()===expected.join(),'ideal exact integer replay',tag,sums,expected);
 }
}
function frontier(){
 const E=expected(),A=require('./frontier-lib.js'),C=require('./price-cells.js'),a=Array(8).fill(0n);let widths=0,Rlast=0,smax=0;
 for(let R=10;R<=946;R+=6){
  let model=null,u=0n;
  for(let s=(5*(R-1))%8;s<=2315;s+=8)if((R-1)*s>=45){
   const v=A.frontier(R,s);a[0]++;a[1]+=BigInt(v.M);a[2]+=BigInt(v.circ);a[3]+=BigInt(v.ideal);a[4]+=BigInt(v.heavy);a[5]+=BigInt(v.avg);
   if(!v.left)continue;
   if(s>=214&&model===null)model=C.actualModels(R);
   const G=s>=214?C.eligible(R,s,v.ranges,model):[],cut=G.reduce((c,[l,h])=>c+h-l,0);
   hit(cut<=v.left,'escaped exact physical frontier',R,s,v,G);a[6]+=BigInt(cut);a[7]+=BigInt(v.left-cut);
   if(v.left>cut){widths++;Rlast=R;smax=Math.max(smax,s);u+=BigInt(v.left-cut);}
  }hit(Number(u)===(E.frontierPerAspect[R]??0),'changed exact physical frontier',R,u);
 }
 hit(a.map(String).join()===E.totals.join()&&widths===3774&&Rlast===430&&smax===2029,'physical finite case counts',a,widths,Rlast,smax);
 out({stage:'disjoint complete original finite frontier',totals:a,widths,Rlast,smax});
}
function aspect(R){
 const E=expected(),one=E.rows.find(x=>x.R===R);hit(one,'not an exact residual-aspect row',R);
 const M=require('./exact-solver.js'),z=M.checkAspect(R),p=JSON.parse(M.how(z));
 for(const x of Object.keys(one))hit(JSON.stringify(one[x])===JSON.stringify(p[x]),'axis replay differs',R,x,one[x],p[x]);
 out({stage:'exact original axis',R,z});
}
function controls(){for(const s of ['r4-tail-controls','source-controls','transfer-controls','heavy-controls','pure-controls','large-controls','old-guard-controls','labels','circular-controls'])require('./'+s+'.js');}
function r4(){const E=expected(),J=require('./r4-direct.js');for(const {lo,hi,...regular}of E.r4){const p=J(lo,hi);hit(JSON.stringify(regular)===JSON.stringify(p),'aspect four block changed',lo,hi,regular,p);out({stage:'exact aspect-four block',lo,hi,summary:p});}}
function all(){
 hashes();ideal();frontier();controls();r4();
 const E=expected(),a=new Set(E.rows.map(r=>r.R));for(const R of Object.keys(E.frontierPerAspect).map(Number))hit(a.has(R),'missing exact physical axis',R);
 for(const {R}of E.rows)aspect(R);
}
const [arg,...args]=process.argv.slice(2);
if(!arg||arg==='--help')console.log('node run.js --hashes | --controls | --ideal | --frontier | --aspect R | --r4 | --full');
else if(arg==='--full')all();
else{hashes();if(arg==='--hashes')out({hashes:'passed'});else if(arg==='--ideal')ideal();else if(arg==='--frontier')frontier();else if(arg==='--r4')r4();else if(arg==='--controls')controls();else if(arg==='--aspect'&&args.length===1)aspect(Number(args[0]));else hit(false,'invalid replay command',arg,args);}
