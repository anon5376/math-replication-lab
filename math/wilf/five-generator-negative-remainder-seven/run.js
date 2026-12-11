#!/usr/bin/env node
'use strict';
const fs=require('node:fs'), path=require('node:path'), crypto=require('node:crypto');
const base=__dirname;
const K=require('./finite-kernel.js');
const read=n=>fs.readFileSync(path.join(base,n),'utf8');
const fail=(x,...args)=>{if(!x)throw new Error(K.how(args));};
function hashes(){
 for(const line of read('SHA256SUMS').trimEnd().split(/\r?\n/)){
  const m=line.match(/^([0-9a-f]{64})  ([a-zA-Z0-9_.-]+)$/);fail(m,'bad checksum row',line);
  fail(crypto.createHash('sha256').update(fs.readFileSync(path.join(base,m[2]))).digest('hex')===m[1],'bad digest',m[2]);
 }
}
const expected=JSON.parse(read('expected.json'));
const stages=['literal-winding','r4-transfer','r4-direct','analytic-regressions','middle-transfer','middle-ideal','last-seam'];
function stage(n){fail(stages.includes(n),'unknown stage',n);require('./'+n+'.js');}
function caps(lo,hi){const r=K.auditCaps(lo,hi);console.log(K.how({lo,hi,caps:r}));return r;}
function tabulate(lo,hi){
 const actual=K.band(lo,hi),checks=K.auditCaps(lo,hi);
 fail(checks.rows===actual.widthRows&&checks.heavy===BigInt(actual.heavy)&&checks.prices===BigInt(actual.heavy+actual.ideal+actual.prices),'literal independent price partition',actual,checks);
 fail(actual.min!==null&&BigInt(actual.min)>0n,'positive direct scope',actual);
 const want=expected.rows.find(x=>x[0]===lo&&x[1]===hi);
 if(want){
  const row=[lo,hi,actual.widthRows,actual.prices,actual.heavy,actual.ideal,actual.intervals,actual.endpoints,Number(actual.min)];
  fail(row.join()===want.join(),'ledger mismatch',row,want);
 }
 console.log(K.how(actual));return actual;
}
function lateClosedCounts(){
 const D=[0n,8008n,0n,8188n,0n,8372n,0n,8556n],tot=[0n,0n,0n,0n];
 for(let R=1018;R<=2764;R+=6){
  const s=(3*(R-1))%8,p=(BigInt(R-1)*23n*BigInt(s+88)-345n)/3n,x=K.auditCaps(R,R);
  fail(x.rows===23&&x.prices===p&&x.heavy===p-D[s],'wrong closed source count',R,s,p,x);
  [23n,p,D[s],p-D[s]].forEach((v,i)=>{tot[i]+=v;});
 }
 fail(tot.join()==='6716,389219064,2418052,386801012','closed late count totals',tot);
 console.log(K.how({closedLateCounts:tot}));
}
function full(){
 lateClosedCounts();
 for(const s of stages)stage(s);
 const b=caps(10,2764);fail([b.rows,b.prices,b.heavy,b.cap,b.sum].join()===expected.audit.join(),'global BigInt bounds',b);
 let last=4,tot=Array(6).fill(0);
 for(const [a,z]of expected.rows){
  fail(a===last+6&&z>=a&&(z-a)%6===0,'noncontiguous aspect scope',last,a,z);last=z;
  const r=tabulate(a,z);[r.widthRows,r.prices,r.heavy,r.ideal,r.intervals,r.endpoints].forEach((x,i)=>{tot[i]+=x;});
 }
 fail(last===2764&&tot.join()===expected.counts.join(),'wrong union totals',last,tot);
 fail(BigInt(tot[1]+tot[2]+tot[3])===b.prices,'wrong disjoint price totals',tot,b);
 console.log(K.how({status:'all stages and disjoint bands passed',totals:tot}));
}
function cli(args){
 if(args.length===0||args[0]==='--help'){
  console.log('node run.js --verify-hashes | --quick | --full | --stage NAME | --band LO HI');
  console.log('stages: '+stages.join(', '));return;
 }
 hashes();if(args[0]==='--verify-hashes'){console.log('hashes passed');return;}
 const n=K.checkFast();fail(n===81,'source strip control count',n);
 if(args[0]==='--quick'){stage('literal-winding');stage('r4-transfer');stage('last-seam');caps(10,2764);lateClosedCounts();tabulate(10,10);return;}
 if(args[0]==='--full'&&args.length===1){full();return;}
 if(args[0]==='--stage'&&args.length===2){stage(args[1]);return;}
 if(args[0]==='--band'&&args.length===3){
  const [a,z]=args.slice(1).map(Number);
  fail(a>=10&&z<=2764&&a<=z&&(a%6)===4&&(z%6)===4,'invalid certified aspect band',a,z);tabulate(a,z);return;
 }
 fail(false,'invalid command',args);
}
cli(process.argv.slice(2));
