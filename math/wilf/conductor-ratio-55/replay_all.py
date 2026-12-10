from hashlib import sha256
from pathlib import Path, PurePosixPath
from subprocess import run
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import sys

if sys.flags.optimize:
    raise RuntimeError("exact verification requires assertions")
base=Path(__file__).resolve().parent
for row in (base/"SHA256SUMS").read_text(encoding="utf-8").splitlines():
    expected,name=row.split("  ",1)
    q=PurePosixPath(name)
    assert not q.is_absolute() and ".." not in q.parts
    assert sha256((base/name).read_bytes()).hexdigest()==expected,name
run([sys.executable,"-B","replay.py"],cwd=base/"base",check=True)
for key in ("5406","5410","5450","5470","5478","5500"):
    name=base/"extensions"/(key+".zip")
    with TemporaryDirectory() as tmp, ZipFile(name) as archive:
        for f in archive.infolist():
            p=PurePosixPath(f.filename)
            assert not p.is_absolute() and ".." not in p.parts and (f.external_attr>>28)!=10
        archive.extractall(tmp)
        run([sys.executable,"-B","replay.py"],cwd=tmp,check=True)
print("PASS: all seven exact closed interval packages cover [4.7, 5.50].")
