import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {spawnSync} from 'node:child_process';

function audit50(Q,A,Y){
 const need=(x,msg)=>{if(!x)throw Error(msg);},key=q=>q.chain.join('-');
 const inv=new Map(Q.I.rows.map(r=>[key(r),r])),cmp=new Map(Q.C.chains.map(r=>[key(r),r])),scp=new Map(Q.scopes.map(r=>[key(r),r]));
 need(inv.size===19&&cmp.size===19&&scp.size===19&&Q.I.fullOrders===4827000&&Q.I.markedRoles===275021&&Q.C.allExact,'true physical compact inventory');
 const all={last:0,order2:0,soleOdd:0,shared:0,mesh:0,reps:0,sharedMesh:0};
 for(const a of inv.values()){
  const b=cmp.get(key(a)),s=scp.get(key(a));
  need(b&&s&&b.count===a.physical&&s.roles===a.role&&s.roles===s.last+s.order2+s.soleOdd+s.shared+s.mesh,'ordered and disjoint roles');
  need(b.Cpr.z.C===b.Cmin&&b.Hpr.z.A[b.rank-1]===b.Hmin&&b.Cpr.certificate.verified&&b.Hpr.certificate.verified,'true min witnesses');
  for(const k of Object.keys(all))all[k]+=s[k];
 }
 need(all.last===31750&&all.order2===57960&&all.soleOdd===47399&&all.shared===240&&all.mesh===137672&&all.reps===67352,'analytic and numeric partition totals');
 need(A.last.length===3&&A.sole.length===5&&A.shared.length===3&&A.parity.w[10]===110&&A.parity.draft[10]===160,'analytic envelope controls');
 need(Math.min(...Q.C.chains.filter(c=>c.g===25).map(c=>c.Cmin))===398&&A.order2.z.C===398&&Math.min(...A.order2.rows.map(x=>x.n))===2485,'exact order-two physical C threshold');
 let roles=0,reps=0,boxes=0,checks=0,shared=0,middle=0;const seen=new Set();
 for(const r of Y.results){
  const k=key(r),s=scp.get(k),b=cmp.get(k),x=r.total;
  need(s&&b&&s.mesh>0&&!seen.has(k)&&r.obstruction===null&&r.raw===s.mesh&&x.represented===s.mesh&&x.supports===s.reps,'residual shape matched');
  need(r.C0===b.Cmin&&r.H0===b.Hmin&&r.K===82,'actual C/anchor prices');
  need(x.shared*s.kernel===s.sharedMesh&&x.boxes===2*(x.ratio+x.physical+x.cheap+x.middle+x.primitive+x.empty)-x.supports,'shared role and exact branch ledger');
  seen.add(k);roles+=x.represented;reps+=x.supports;boxes+=x.boxes;checks+=x.checks;shared+=x.shared;middle+=x.middle;
 }
 need(seen.size===9&&roles===all.mesh&&reps===all.reps&&boxes===23473814&&checks===2493&&middle===16008,'all residual role orbits covered');
 need(Y.affine.D===640&&Y.affine.V===23120&&Y.affine.H===230&&Y.affine.T===2725,'actual low-ratio control');
 return {m:50,e:5,Wmin:9,...all,boxes,checks,middle,sharedReps:shared};
}
const manifest=[
  [
    "wilf-m50-e5-disjoint-census-and-compact-20261211.mjs",
    "44e7210dcc31da7d52974e4d3d10316f75111a60b3d07f717de3fa0ca29b57c0"
  ],
  [
    "wilf-m50-e5-real-carry-low-order-analytic-20261211.mjs",
    "2e2f70e93797d6e8d2342d5c8d8908e76a571af1bfbfd4023b57c978ae667506"
  ],
  [
    "wilf-m50-e5-residual-orbit-price-sheets-20261211.mjs",
    "3c8fa12090727edb3d584692a8a131188d3d9c2921b2ade48c50222095af3825"
  ]
];
const x=manifest.map(([n,h])=>{const u=new URL(n,import.meta.url);if(createHash('sha256').update(readFileSync(u)).digest('hex')!==h)throw Error('digest mismatch '+n);const r=spawnSync(process.execPath,[fileURLToPath(u)],{encoding:'utf8',maxBuffer:33554432});if(r.error||r.status!==0)throw Error(n+': '+(r.error??r.stderr));return JSON.parse(r.stdout);});
console.log(JSON.stringify(audit50(...x),null,2));
