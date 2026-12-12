import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {spawnSync} from 'node:child_process';

function audit48(C,L,O,T,U,I,R,P){
 const need=(v,s)=>{if(!v)throw Error(s);},primary=C.inventory;
 const enc=x=>x.chain.join('-');
 const all=new Map(primary.rows.map(x=>[enc(x),x])),cpt=new Map(C.compact.chains.map(x=>[enc(x),x]));
 const inv=new Map(I.map(x=>[enc(x),x]));
 const seen=new Set(),coverage={rank4:0,g24:0,g16:0,unit:0,residual:0};
 need(all.size===86&&cpt.size===86&&C.compact.allExact&&primary.fullOrders===4036320&&primary.markedRoles===496524,'complete m48 physical partition');
 for(const x of all.values()){
  const q=cpt.get(enc(x));
  need(q&&q.physical===x.physical&&q.count===x.physical&&q.count===q.cheapCut+q.degreeCut+q.eval&&q.Cpr.z.C===q.Cmin&&q.Hpr.z.A[q.rank-1]===q.Hmin&&q.Cpr.certificate.verified&&q.Hpr.certificate.verified,'exact physical witness minima');
 }
 function mark(q,label){const k=enc(q);need(!seen.has(k),'overlapping chain proofs');seen.add(k);coverage[label]+=q.role;}
 need(L.rank4===52&&L.roles===97312&&L.controls.length===10&&L.I.fullOrders===primary.fullOrders,'last-anchor exact scope');
 for(const x of all.values())if(x.rank===4)mark(x,'rank4');
 need(O.z.C===383&&Math.min(...O.rows.map(x=>x.num))===2328&&Math.min(...C.compact.chains.filter(x=>x.g===24).map(x=>x.Cmin))===383,'actual direct order-2 minimum');
 for(const x of all.values())if(x.rank<4&&x.g===24)mark(x,'g24');
 function legacy(x,label){
  const k=enc(x),q=all.get(k),c=cpt.get(k),t=x.total;
  need(q&&c&&!x.obstruction&&t.supports===q.role&&x.C0===c.Cmin&&x.H0===c.Hmin&&x.K===79,'strict legacy mesh proof scope');
  need(t.boxes===2*(t.ratio+t.physical+t.cheap+t.primitive+t.empty)-t.supports,'complete old partition tree');
  mark(q,label);
 }
 need(T.length===5,'all order-three cheap chains');
 for(const x of T){need(x.g===16&&x.rank<4,'other proof branch');legacy(x,'g16');}
 need(U.cover.g===1&&U.cover.rank===1,'unit sheet');legacy(U.cover,'unit');
 let reps=0,boxes=0,checks=0,rotated=0,middle=0;
 for(const x of R){
  const k=enc(x),q=all.get(k),c=cpt.get(k),r=inv.get(k),s=x.total;
  need(q&&c&&r&&x.obstruction===null&&x.raw===q.role&&r.roles===q.role&&r.rolesRepresented===q.role&&s.represented===q.role,'exact residual marked role scope');
  need(r.reps===s.supports&&r.sharedReps===s.shared&&s.represented===s.supports*x.kernel.length,'exact stable orbit denominator');
  need(x.C0===c.Cmin&&x.H0===c.Hmin&&x.K===79,'true residual physical price scale');
  need(s.boxes===2*(s.ratio+s.physical+s.cheap+s.middle+s.primitive+s.empty)-s.supports,'complete residual tree');
  reps+=s.supports;boxes+=s.boxes;checks+=s.checks;rotated+=s.rotatedChecks;middle+=s.middle;
  mark(q,'residual');
 }
 need(I.length===21&&R.length===21&&seen.size===86&&coverage.rank4===97312&&coverage.g24===48224&&coverage.g16===46992&&coverage.unit===15180&&coverage.residual===288816,'exact disjoint all-m48 coverage');
 need(reps===84898&&boxes===19482946&&checks===2889&&rotated===2889&&middle===24367,'residual precise replay figures');
 need(P.raw.length===42&&P.floor.om.every(x=>x===2)&&P.looseProjected.realLabel===292&&P.looseProjected.invalidLabel===340&&P.family.at(-1).scenarios[0]===false&&P.family.at(-1).scenarios[2]===true,'physical countercontrols');
 return {m:48,e:5,Wmin:9,roles:496524,coverage,reps,boxes,checks,rotated,middle};
}
const manifest=[
  [
    "wilf-m48-e5-ordered-compact-by-86-chains-20261211.mjs",
    "c6af6d2e201ab3399c337bb3573f69f753e069be9582c2a2e647ba07d97bee3f"
  ],
  [
    "wilf-m48-e5-chain-and-rankfour-partition-20261211.mjs",
    "a302f75fae47e88ba7b6354e2e0e4aa4bcca84bc5821e855b57b60679a32a02b"
  ],
  [
    "wilf-m48-e5-cheapest-order-two-direct-20261211.mjs",
    "1cb3c285fbe34d4d54e6ed1b9bfe97b8831663bec72d5aabd6e138a679889c9a"
  ],
  [
    "wilf-m48-e5-cheapest-order-three-complete-20261211.mjs",
    "1a39b5fa8c75692cb359fbcd2a09b3c70f7d0cce69d413a124575f95f17dbf78"
  ],
  [
    "wilf-m48-e5-cheapest-unit-strict-price-sheet-20261211.mjs",
    "669ef46d54aa9ac78e095c56d5044f8ef5f04d6b7439c2f20485874be85de026"
  ],
  [
    "wilf-m48-e5-residual-orbit-census-20261211.mjs",
    "6284a7d6a7c9288ae9472f3cdd4679d7297f4f208bce72e8131ba75b1e2ca717"
  ],
  [
    "wilf-m48-e5-residual-orbit-price-replay-20261211.mjs",
    "d038f4798d4550615faa33306f4e119492100d9e8953a584b3b57466f6e8b65f"
  ],
  [
    "wilf-m48-e5-residual-physical-countercontrols-20261211.mjs",
    "d85742826b2c704fbbfabe43ea36c38d9d5633edcfae584cce6d5e7e54ec3c05"
  ]
];
const x=manifest.map(([n,h])=>{const f=new URL(n,import.meta.url);if(createHash('sha256').update(readFileSync(f)).digest('hex')!==h)throw Error('digest mismatch '+n);const r=spawnSync(process.execPath,[fileURLToPath(f)],{encoding:'utf8',maxBuffer:33554432});if(r.error||r.status!==0)throw Error(n+': '+(r.error??r.stderr));return JSON.parse(r.stdout);});
console.log(JSON.stringify(audit48(...x),null,2));
