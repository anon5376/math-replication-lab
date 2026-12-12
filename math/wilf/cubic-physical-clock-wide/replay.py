from pathlib import Path
from hashlib import sha256
import json,subprocess,sys
if not __debug__:raise SystemExit('assertions required')
R=Path(__file__).resolve().parent
M=json.loads((R/'MANIFEST.json').read_text())
for x,h in M.items():
    assert not Path(x).is_absolute()
    assert '..' not in Path(x).parts
    assert sha256((R/x).read_bytes()).hexdigest()==h,x
root=R/'dependencies/protected-middle'
subprocess.run([sys.executable,'-B','check.py'],cwd=root,check=True)
subprocess.run([sys.executable,'-B','-X','dev','rank.py'],cwd=R,check=True)
subprocess.run([sys.executable,'-B','check.py'],cwd=R,check=True)
print('FULL EXACT WILF FOR 5 <= c/m <= 29/5 AND 110 m <= e^4, e >= 300000000',flush=True)
