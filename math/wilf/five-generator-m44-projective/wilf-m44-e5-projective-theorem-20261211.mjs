import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {spawnSync} from 'node:child_process';

const manifest=[
  [
    "wilf-m44-e5-nonunit-anchor-20261211.mjs",
    "086d07b853cf873cf6cb0f5258b174ffb9ba9ae57496ed67a2feb3fa0e7897ae"
  ],
  [
    "wilf-m44-e5-g2-first-spanning-rank2-20261211.mjs",
    "065f1248db8be86b79b4fd3bfd6ad7d9c67ea6eaa3d59fe57732369c069eab9e"
  ],
  [
    "wilf-m44-e5-g2-first-spanning-rank3-20261211.mjs",
    "16ebd21f493383f0fbf681ada88772bcfd6f3e47d1f9ae01b6435eff1304126c"
  ],
  [
    "wilf-m44-e5-g2-first-spanning-rank4-20261211.mjs",
    "c7a2d71735da821873921b649a0713844df2e47f4d35f3dd512e28899fb5bab2"
  ],
  [
    "wilf-m44-e5-rank3-compact-and-g4-subgroup-20261211.mjs",
    "0e04ae141168bef0d57e09f0efa1cd275c4f9587701ff95d1d6e505896f7161e"
  ],
  [
    "wilf-m44-e5-g4-first-spanning-rank2-hybrid-20261211.mjs",
    "9d1b3283ba29d11f123c98fd6673263703166dd768d6fc3281650cc2c7a43eac"
  ],
  [
    "wilf-m44-e5-g4-first-spanning-rank3-20261211.mjs",
    "57c4e4416e0072c0be058074a32cb22649ff4ca91a952c3e0ef349151e5a676c"
  ],
  [
    "wilf-m44-e5-anchor-last-g4-20261211.mjs",
    "44c1eb708f312bb09d9237c00fa6536d084cdc84ddaeab23010a76ef85bc8fdf"
  ],
  [
    "wilf-m44-e5-g4-first-spanning-rank4-mixed-20261211.mjs",
    "62d6aa165b4063f58220d79aaeb2b41bb5964c4891098eb912d82c26f1c6a3eb"
  ],
  [
    "wilf-m44-e5-g11-g22-ordered-compact-20261211.mjs",
    "05b3f981b571ce21edeafbca593530a7a92f7c08cf33aadd0ea7fe6fdce73df0"
  ],
  [
    "wilf-m44-e5-g22-slice-theorem-20261211.mjs",
    "db28265bbc00bdbc33d25601635132474f189c5c3140f17f8f2f99573afea9db"
  ],
  [
    "wilf-m44-e5-g11-slice-theorem-20261211.mjs",
    "2b62d203e5be0f017569b47a2c180f2610b99f101bd6754b04f632ef17fd47b3"
  ],
  [
    "wilf-m44-e5-g1-slice-theorem-20261211.mjs",
    "27e9e31e349e78833bf2232a91baf8e1973e7220f5df2bf10854fbbc3d496ff3"
  ],
  [
    "wilf-m44-e5-g4-first-spanning-rank3-mixed-20261211.mjs",
    "86072af18f159c1a989749496586c46d6b4ed51fbe646b38e08b767ad87daafe"
  ]
];

function audit(i,row){
 const eq=(actual,expected)=>{if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error('ledger '+i+': '+JSON.stringify(actual)+' != '+JSON.stringify(expected));};
 const cover=(a,s,b)=>{eq(a.obstruction,null);eq([a.total.supports,a.total.boxes],[s,b]);};
 switch(i){
  case 0:
   eq(row.compact.gs,[1,2,4,11,22]);
   eq(row.compact.gs.map(g=>row.compact.byG[g].best.C),[219,223,231,258,350]);
   eq(row.compact.gs.map(g=>row.ranks[g].normalized),[[0,11480,0,0,0],[0,0,18040,17600,4180],[0,0,18040,17600,4180],[0,0,32800,3200,40],[0,0,16400,20800,4220]]);
   break;
  case 1: cover(row,18040,10588414);eq([row.g,row.num,row.den],[2,1,3]);break;
  case 2: cover(row.cover,17600,5476988);eq(row.compact.best.C,238);break;
  case 3: cover(row.cover,2090,9594);eq([row.cover.normalizedAssignmentsRepresented,row.compact.best.C],[4180,263]);break;
  case 4: eq([row.g2.best.C,row.g4.best.C],[238,267]);break;
  case 5: cover(row.cover,18040,4738780);eq([row.compactG4.best.C,row.cover.physicalThreshold],[231,76]);break;
  case 6: cover(row.cover,7920,759256);eq(row.compact.best.C,267);break;
  case 7: eq([row.N,row.Dmax,row.markedRankLastSubgroup4],[120,4,792]);break;
  case 8: cover(row.cover,1694,7284);eq([row.cover.normalizedAssignmentsRepresented,row.compact.best.C],[3388,271]);break;
  case 9:
   eq(row.map(a=>a.g),[22,11]);
   eq(row.map(a=>a.aggregate.map(b=>[b.k,b.count,b.C0,b.H0])),[[[2,32800,350,67],[3,20800,353,69],[4,8440,357,71]],[[2,131200,258,56],[3,6400,355,67],[4,160,857,78]]]);
   break;
  case 10: case 11: {
   const cases=i===10?[[16400,828740,350,67],[20800,1440240,353,69],[8440,541400,357,71]]:[[32800,3117522,258,56],[3200,45400,355,67],[80,80,857,78]];
   eq(row.length,3);
   for(let j=0;j<3;j++){
    cover(row[j],cases[j][0],cases[j][1]);
    eq([row[j].g,row[j].rank,row[j].C0,row[j].H0,row[j].K],[i===10?22:11,j+2,cases[j][2],cases[j][3],i===10?100:90]);
   }
   break;
  }
  case 12: cover(row,11480,3427972);eq([row.g,row.rank,row.C0,row.H0,row.K],[1,1,219,45,73]);break;
  case 13: cover(row.cover,9680,1954004);eq([row.compact.best.C,row.compact.total.supports],[231,96800]);break;
  default: throw Error('unknown replay index');
 }
}
function parseLedger(s,i){
 return i>=9&&i<=11?s.trim().split('\n').map(x=>JSON.parse(x)):JSON.parse(s);
}
for(let i=0;i<manifest.length;i++){
 const [name,wanted]=manifest[i],file=new URL(name,import.meta.url);
 const hash=createHash('sha256').update(readFileSync(file)).digest('hex');
 if(hash!==wanted)throw Error('source hash mismatch: '+name);
 const r=spawnSync(process.execPath,[fileURLToPath(file)],{encoding:'utf8',maxBuffer:33554432});
 if(r.error||r.status!==0)throw Error(name+': '+(r.error??r.stderr));
 audit(i,parseLedger(r.stdout,i));
 console.log('verified',name);
}
console.log('Verified m=44, e=5: Wilf margin W >= 9 at every conductor.');
