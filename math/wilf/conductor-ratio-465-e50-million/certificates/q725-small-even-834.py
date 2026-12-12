import sys,zlib,base64,hashlib
raw=zlib.decompress(base64.b64decode(sys.argv.pop(1)));assert hashlib.sha256(raw).hexdigest()=="55ff660a5b1819347430036ec0a54fd5bdf5f25e3f8ffbda957f05b96dd04ab1"
src=raw.decode().split('assert qd==F("1.05105")',1)[0]
src=src.replace('F(".532")**2','F(sys.argv[5])**2')
src+= '''assert F("1.05035")<qd<F("1.052") and sys.argv[2]=="verify"
for ph in CAP:CAP[ph]=[CAP[ph][4][:]]
CAP[1][0][1]=24600
run([[int(sys.argv[3]),int(sys.argv[4])]])
'''
exec(compile(src,"actual-small-even-Q725","exec"))
