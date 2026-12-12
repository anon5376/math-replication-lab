import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {spawnSync} from 'node:child_process';

function audit45(inventory,compact,last,mesh){
 function need(pred,msg){if(!pred)throw Error(msg);}
 const ix=new Map(inventory.rows.map(r=>[r.chain.join('-'),r]));
 const cx=new Map(compact.chains.map(r=>[r.chain.join('-'),r]));
 const seen=new Set(),counter={lowRoles:0,highRoles:0,boxes:0,checks:0},limits=[];
 need(ix.size===21&&cx.size===21&&inventory.fullOrders===3232320&&inventory.markedRoles===199637&&compact.allExact,'exhaustive gcd chains and exact compact minima');
 for(const c of compact.chains){
  const r=ix.get(c.chain.join('-')),j=r.rank-1;
  need(r.physical===c.count&&c.count===c.eval+c.degreeCut+c.cheapCut&&c.Cpr.z.C===c.Cmin&&c.Hpr.z.A[j]===c.Hmin,'true ordered compact proof or physical denominator');
  need(c.Cpr.certificate.verified&&c.Hpr.certificate.verified,'literal membership of compact equality witnesses');
 }
 for(const r of mesh){
  const k=r.chain.join('-'),c=cx.get(k),j=ix.get(k);
  need(c&&j&&j.rank<=3&&!seen.has(k)&&r.obstruction===null&&r.total.supports===j.role,'wrong, incomplete, or duplicated price branch');
  need(r.C0===c.Cmin&&r.H0===c.Hmin&&r.K===75,'mesh did not use exact physical thresholds');
  const x=r.total;need(x.boxes===2*(x.ratio+x.physical+x.cheap+x.primitive+x.empty)-x.supports,'dyadic cover incomplete');
  counter.lowRoles+=x.supports;counter.boxes+=x.boxes;counter.checks+=x.checks;limits.push(r.K-66);seen.add(k);
 }
 for(const r of last){
  const k=r.chain.join('-'),c=cx.get(k),j=ix.get(k);
  need(c&&j&&j.rank===4&&!seen.has(k)&&r.role===j.role,'wrong or duplicate last-anchor chain');
  need(r.H===c.Hmin&&r.h===r.chain[2]&&r.W0===3*((r.h-1)*r.H-44)/2,'wrong analytic bound');
  counter.highRoles+=r.role;limits.push(r.W0);seen.add(k);
 }
 need(seen.size===21&&mesh.length===12&&last.length===9,'incomplete or wrong rank partition');
 need(counter.lowRoles===182573&&counter.highRoles===17064&&counter.boxes===27824121&&counter.checks===6546,'global ledger mismatch');
 const Wmin=Math.min(...limits);need(Wmin===9,'physical Wilf lower bound');
 return {m:45,e:5,Wmin,...counter};
}
const manifest=[
  [
    "wilf-m45-e5-gcd-chain-inventory-20261211.mjs",
    "654e3e9e901ffa3e40999c7bc0d8e10bbf844f9e638b057479155637b08f38f0"
  ],
  [
    "wilf-m45-e5-ordered-compact-by-chain-20261211.mjs",
    "738063806a9b82a79a0d60b5a9336ba5c796c8dbec878420bb6b91f76fe9e133"
  ],
  [
    "wilf-m45-e5-last-anchor-all-chains-20261211.mjs",
    "283ece687abae73b091f130c0eccc6e9ae248672143417fe78487d2e6169869e"
  ],
  [
    "wilf-m45-e5-prices-ranks123-20261211.mjs",
    "33a4959131a6048100439b5bbeb3298e63a0db3c2d86ad4878670d959830f0a9"
  ]
];
const ledgers=manifest.map(([name,h])=>{const f=new URL(name,import.meta.url);if(createHash('sha256').update(readFileSync(f)).digest('hex')!==h)throw Error('digest mismatch '+name);const r=spawnSync(process.execPath,[fileURLToPath(f)],{encoding:'utf-8',maxBuffer:33554432});if(r.error||r.status!==0)throw Error(name+': '+(r.error??r.stderr));return JSON.parse(r.stdout);});
console.log(JSON.stringify(audit45(...ledgers),null,2));
