import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {spawnSync} from 'node:child_process';

function audit49(P,L,S,V){
 const need=(v,s)=>{if(!v)throw Error(s);},key=x=>x.chain.join('-');
 const all=new Map(P.I.rows.map(x=>[key(x),x])),cpt=new Map(P.C.chains.map(x=>[key(x),x])),seen=new Set();
 need(all.size===4&&cpt.size===4&&P.I.fullOrders===4669560&&P.I.markedRoles===69975&&P.C.allExact,'physical prime-power roles');
 for(const e of all.values()){
  const x=cpt.get(key(e));need(x&&x.count===e.physical&&x.Cpr.z.C===x.Cmin&&x.Hpr.z.A[x.rank-1]===x.Hmin&&x.Cpr.certificate.verified&&x.Hpr.certificate.verified,'genuine physical equality bounds');
 }
 need(L.roles===840&&all.get('7-7-7-1').role===840&&L.Wmin===610&&L.smallHSupports===20&&cpt.get('7-7-7-1').Hmin===71,'true prime-power last carry');
 need(S.coverage===1260&&S.tests.length===5&&all.get('7-7-1-1').role===9450&&cpt.get('7-7-1-1').Hmin===64,'shared-rank-three analytic scope');
 let rep=0,price=0,boxes=0,checks=0;
 for(const x of V.rows){
  const k=key(x),a=all.get(k),b=cpt.get(k),s=x.total;
  need(a&&b&&x.obstruction===null&&x.K===81&&x.C0===b.Cmin&&x.H0===b.Hmin&&!seen.has(k),'physical box baseline');
  const n=a.role-(k==='7-7-1-1'?1260:0);
  need(x.raw===n&&s.represented===n&&s.supports*x.kernel.length===n&&s.boxes===2*(s.ratio+s.physical+s.cheap+s.middle+s.primitive+s.empty)-s.supports,'exact sheet role and box denominator');
  if(k==='7-7-1-1')need(s.shared===0,'shared rank3 must not duplicate analytic');
  seen.add(k);rep+=s.supports;price+=n;boxes+=s.boxes;checks+=s.checks;
 }
 need(seen.size===3&&!seen.has('7-7-7-1')&&price+L.roles+S.coverage===69975&&rep===23595&&boxes===6323377&&checks===807,'complete prime-power partition');
 need(V.affine.D===4&&V.affine.T===143&&V.affine.c0===80&&V.affine.t0===1274,'real low-ratio countercontrol');
 return {m:49,e:5,Wmin:9,roles:69975,priceRoles:price,representatives:rep,priceBoxes:boxes,independentChecks:checks,sharedRoles:S.coverage,lastAnchorRoles:L.roles};
}
const manifest=[
  [
    "wilf-m49-e5-chain-and-compact-inventory-20261211.mjs",
    "06608361f7afe3ad4a33f2ce9c59cc359da1f2516749039951f80ccbbbf087a2"
  ],
  [
    "wilf-m49-e5-prime-power-rank-four-direct-20261211.mjs",
    "521d0612af582b9d27642f1e72d0127c683c8df8a5240a0cca1dd130b014cee4"
  ],
  [
    "wilf-m49-e5-shared-costly-quotient-direct-proof-20261211.mjs",
    "ca3a294d499ce3aac6fd1b56a656b60c675014a7689ee2734d1a4f772c4f9e9d"
  ],
  [
    "wilf-m49-e5-orbit-price-sheets-20261211.mjs",
    "3c95418d8517c1b31a93e4903737a8b3380af27477a7c4ff2e32e1926e9f41ae"
  ]
];
const x=manifest.map(([n,h])=>{const f=new URL(n,import.meta.url);if(createHash('sha256').update(readFileSync(f)).digest('hex')!==h)throw Error('digest mismatch '+n);const r=spawnSync(process.execPath,[fileURLToPath(f)],{encoding:'utf8',maxBuffer:33554432});if(r.error||r.status!==0)throw Error(n+': '+(r.error??r.stderr));return JSON.parse(r.stdout);});
console.log(JSON.stringify(audit49(...x),null,2));
