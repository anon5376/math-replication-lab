import sys,hashlib
from pathlib import Path
p=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(p).hexdigest()=="c25e898f6c87e2fc37eb8900fe6fc5b5b30279f87922557d50fa9976d20c44ef"
s=p.decode().split("\n# END OF EXACT ANALYTIC SECTION",1)[0]
for a,b in [('Tw=F("1.080600")','Tw=F("1.082767")'),('R,RH,NU=F(".7456"),F(".881"),F("4.533")','R,RH,NU=F(".7396"),F(".884"),F("4.533")'),('eta=F(".000170")','eta=F(".000190")')]:
 assert s.count(a)==1,(a,s.count(a));s=s.replace(a,b,1)
g={};exec(compile(s,"Q725 independently reloaded absolute, prior finite errors", "exec"),g,g)
g["verify"](True,g["R"],g["RH"])
