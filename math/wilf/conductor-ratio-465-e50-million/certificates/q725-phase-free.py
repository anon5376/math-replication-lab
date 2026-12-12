import sys,hashlib
from pathlib import Path
from fractions import Fraction as F
def body(i,digest):
 b=Path(sys.argv[i]).read_bytes();assert hashlib.sha256(b).hexdigest()==digest
 return b.decode()
s=body(1,"c25e898f6c87e2fc37eb8900fe6fc5b5b30279f87922557d50fa9976d20c44ef").split("\n# END OF EXACT ANALYTIC SECTION",1)[0]
outer=body(2,"5db0c5cc5eb297c57d160ad56ff647c6d0a2dd3a2d8d96cb577d8d67670a3efb")
key='    tFloor=F("1.052") if F(".856")<=rr<=rhi<=F(".875") else F("1.05105") if F(".840")<=rr<=rhi<=F(".875") else F("1.05045") if F(".83527")<=rr<=rhi<=F(".840") else T'
assert s.count(key)==1
s=s.replace(key,'    tFloor=F("1.052") if F(".856")<=rr<=rhi<=F(".881") else T')
g={};exec(compile(s,"Q725 exact common-nu exterior kernel","exec"),g,g)
driver="def plain_grid("+outer.split("\ndef plain_grid(",1)[1].split("\nimport sys\nchecks=",1)[0]
exec(compile(driver,"Q725 exact external cover","exec"),g,g)
real={
"density":(".7456,.775,.795,.815",".236",".725",(".249",".29",".31",".330",".345",".365",".375",".410",".425",".44",".5")),
"low":(".815,.829,.835,.843,.856,.875",".236",".300",(".26",".28")),
"left-high":(".815,.819",".375",".725",(".39",".41",".425",".44",".48")),
"middle-high":(".819,.822,.824,.825",".375",".425",(".382",".390",".405",".415")),
"upper-seam":(".819,.825,.827,.829",".425",".725",(".44",".48",".50",".60")),
"right-low":(".856,.859,.862,.866,.869,.875",".236",".315",(".25",".275",".300")),
"right-high":(".856,.859,.862,.866,.869,.875",".375",".725",(".38",".39",".41",".425",".44",".48")),
"higher-inner":(".829,.835,.837,.843,.850,.856",".425",".725",(".44",".50")),
"rightmost":(".875,.877,.879,.881",".236",".725",(".25",".28",".30",".315",".330",".35",".37",".39",".41",".425",".44",".5",".52",".55")),
}
for branch in sys.argv[3:]:
 r,l,h,pts=real[branch];v=r.split(",")
 for a,b in zip(v,v[1:]):g["run"](branch,a,b,l,h,pts)
