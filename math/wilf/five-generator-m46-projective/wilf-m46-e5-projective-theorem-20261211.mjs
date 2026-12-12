import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {spawnSync} from 'node:child_process';

function audit46(pack,mesh,single,order2){
 const {inventory,compact}=pack,need=(x,y)=>{if(!x)throw Error(y);};
 const by=new Map(inventory.rows.map(q=>[q.chain.join('-'),q]));
 const cx=new Map(compact.chains.map(q=>[q.chain.join('-'),q]));
 need(by.size===5&&cx.size===5&&inventory.fullOrders===3400320&&inventory.markedRoles===103691&&compact.allExact,'m46 physical chain support underlying proof');
 const expected=[[237,47],[248,49],[245,51],[281,53],[366,70]];
 for(const [i,r] of compact.chains.entries()){
  const ch=r.chain.join('-'),j=r.rank-1,k=by.get(ch);
  need(k&&k.physical===r.count&&r.count===r.eval+r.degreeCut+r.cheapCut,'compact physical coverage');
  need(r.Cmin===expected[i][0]&&r.Hmin===expected[i][1]&&r.Cpr.z.C===r.Cmin&&r.Hpr.z.A[j]===r.Hmin&&r.Cpr.certificate.verified&&r.Hpr.certificate.verified,'actual equality witnesses');
 }
 let roles=0,total=0,boxes=0,checks=0,boxesFull=0,checksFull=0;const seen=new Set();const tests=[];
 for(const m of mesh){
  const k=m.chain.join('-'),r=by.get(k),g=cx.get(k),x=m.total;
  need(!seen.has(k)&&r&&g&&m.obstruction===null&&x.supports===r.role&&m.C0===g.Cmin&&m.H0===g.Hmin&&m.K===76,'incomplete mesh role or physical thresholds');
  need(x.boxes===2*(x.ratio+x.physical+x.cheap+x.primitive+x.empty)-x.supports,'invalid closed box ledger');
  total+=x.supports;boxesFull+=x.boxes;checksFull+=x.checks;
  if(r.g!==23){roles+=x.supports;boxes+=x.boxes;checks+=x.checks;tests.push(Math.ceil(m.K-135/2));}
  seen.add(k);
 }
 need(seen.size===4&&!seen.has('2-2-2-1')&&roles===54299&&total===94031&&boxes===17559937&&checks===1818&&boxesFull===19404769&&checksFull===3138,'complete disjoint mesh scope and supplementary g23 mesh');
 need(single.counts[4]===by.get('2-2-2-1').role&&single.counts[4]===9660,'all rank-last are sole odd');
 tests.push(Math.ceil(3*(cx.get('2-2-2-1').Hmin-45)/2+132/23));
 need(cx.get('23-1-1-1').Cmin===366&&order2.exact.length===7&&Math.min(...order2.exact.map(q=>q.num))===2091,'order-two packed endpoint lower table');
 tests.push(Math.ceil(2091/184));
 const Wmin=Math.min(...tests);
 need(roles+single.counts[4]+by.get('23-1-1-1').role===103691&&Wmin===9,'all logical branches exhausted');
 return {m:46,e:5,Wmin,primaryMeshRoles:roles,primaryMeshBoxes:boxes,primaryChecks:checks,allMeshBoxes:boxesFull,allMeshChecks:checksFull,soleOddRank4W:tests.at(-2),g23DirectW:tests.at(-1)};
}
const manifest=[
  [
    "wilf-m46-e5-chain-and-compact-inventory-20261211.mjs",
    "4c0d278c51ba9f147496298a90b2e1afb88b2d8ebc4f07a1ad6790e0005e83f9"
  ],
  [
    "wilf-m46-e5-price-chains-20261211.mjs",
    "d66de3a2c145697cc8816be20e76dc2b6cf7476c3c973099434b1dbbd3408316"
  ],
  [
    "wilf-m46-e5-single-odd-discrete-fibre-bonus-20261211.mjs",
    "d23003a90dc6a8494fdf82bf885d3eed497fd245152ce4b39ed918d68dc0b55c"
  ],
  [
    "wilf-order-two-cheapest-endpoint-capacity-20261211.mjs",
    "c1b44f16a2d450b4828e49b2a574f88e9e3da7ef4d3d0dd405951e0aeaf3fecf"
  ]
];
const ledgers=manifest.map(([n,h])=>{const f=new URL(n,import.meta.url);if(createHash('sha256').update(readFileSync(f)).digest('hex')!==h)throw Error('digest mismatch '+n);const r=spawnSync(process.execPath,[fileURLToPath(f)],{encoding:'utf8',maxBuffer:33554432});if(r.error||r.status!==0)throw Error(n+': '+(r.error??r.stderr));return JSON.parse(r.stdout);});
console.log(JSON.stringify(audit46(...ledgers),null,2));
