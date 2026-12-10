from fractions import Fraction as F
def cover(a,b,rows):
 a,b=F(a),F(b);cur=a
 for lo,hi in sorted((F(l),F(h)) for l,h in rows):
  if hi<a or lo>b: continue
  assert lo<=cur,(a,b,cur,lo,hi)
  cur=max(cur,hi)
 assert cur>=b,(a,b,cur)
 return cur
qband=[('4.75','4.8'),('4.8','4.82')]
assert cover('4.75','4.82',qband)==F('4.82')
domains=[('.8','.85'),('.85','.855'),('.855','.865'),('.865','.879')]
assert cover('.8','.879',domains)==F('.879')
aff=[('.36','.385'),('.38','.42'),('.40','.44'),('.44','.48'),('.46','.52'),('.52','.56'),('.54','.6137')]
pos=[('.25','.29'),('.29','.32'),('.31','.36')]+aff
lat=[('.40','.44'),('.43','.46'),('.45','.48'),('.47','.51'),('.50','.57'),('.54','.6137')]
n1=[('.25','.303'),('.303','.3135'),('.3135','.324'),('.324','.342'),('.342','.36'),('.36','.385'),('.375','.40')]+lat
n2=[('.25','.294'),('.294','.3045'),('.3045','.315'),('.315','.332'),('.332','.35'),('.35','.385'),('.385','.42')]+lat
for name,rr in [('low positive',pos),('low negative Q<=4.8',n1),('low negative Q>=4.8',n2)]:
 stop=cover('.25','.6137',rr);assert stop==F('.6137')
 print(name,len(rr),'closed intervals, exact range [.25,.6137]',flush=True)

