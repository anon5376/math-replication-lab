import sys,hashlib
from pathlib import Path
b=Path(sys.argv.pop(1)).read_bytes()
assert hashlib.sha256(b).hexdigest()=="0f0bab995b3038cde4026d7b2ca68c61955d097ffabfbb0c85126132dccac23a"

s=b.decode()
s=s.replace("eta=F('.000181')","eta=F('.000170')").replace('F(".000222")','F(".000207")').replace("F('.000222')","F('.000207')")
s=s.replace("F('1.05045')","F('1.05105')").replace("l,h=F('.83527'),F('.840')","l,h=F('.840'),F('.875')")
s=s.replace("run(RANGES[:5])","CAP={k:v[5:] for k,v in CAP.items()}\nrun(RANGES[5:])")
sys.argv=[sys.argv[0],"1.05105",sys.argv[1]]
exec(compile(s,"Q725 physical same-grid untyped .840-.875", "exec"),{})
