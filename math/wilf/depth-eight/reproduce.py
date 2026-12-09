#!/usr/bin/env python3
"""Replay the finite and continuous verification using Python 3 and C++17.
No network, prebuilt programs, or third-party Python packages are required.
"""
import argparse, concurrent.futures, functools, hashlib, heapq, itertools, json, math
import os, pathlib, re, subprocess, tempfile

P = pathlib.Path(__file__).resolve().parent
D = json.loads((P / 'results.json').read_text())

def must(ok, msg):
    if not ok: raise RuntimeError(msg)

def num(line, key):
    mo=re.search(r'\b'+key+r'=(\d+)',line)
    must(mo is not None, (key,line))
    return int(mo.group(1))

@functools.lru_cache(None)
def orbits(m,e):
    units=[t for t in range(1,m) if math.gcd(t,m)==1]; seen=set(); reps=[]
    for r in itertools.combinations(range(1,m),e-1):
        if r in seen or functools.reduce(math.gcd,r,m)!=1: continue
        orbit={tuple(sorted(u*t%m for t in r)) for u in units}
        must(r==min(orbit) and not seen.intersection(orbit),r)
        seen.update(orbit); reps.append((r,len(orbit)))
    return reps

def independent_witness(row, with_genus=False):
    gens=row[:-4] if with_genus else row[:-3]
    c,n=row[len(gens):len(gens)+2]; w=row[-1]
    m=gens[0]; e=len(gens)
    must(gens==sorted(set(gens)) and functools.reduce(math.gcd,gens)==1, row)
    # Cyclic Dijkstra from scratch; count gaps by residue.
    d=[None]*m; d[0]=0; heap=[(0,0)]
    while heap:
        x,r=heapq.heappop(heap)
        if d[r]!=x: continue
        for a in gens[1:]:
            v=(r+a)%m; y=x+a
            if d[v] is None or y<d[v]: d[v]=y; heapq.heappush(heap,(y,v))
    genus=sum((x-r)//m for r,x in enumerate(d))
    must((max(d)-m+1,c-genus,e*n-c)==(c,n,w),row)
    if with_genus: must(genus==row[-2],row)
    # Independent Boolean reachability plus every candidate primitive.
    B=max(max(gens),c+m-1)
    b=[i==0 for i in range(B+1)]
    for v in range(1,B+1): b[v]=any(v>=a and b[v-a] for a in gens)
    must(not b[c-1] and all(b[c:c+m]) and sum(b[:c])==n,row)
    for x in gens:
        must(not any(b[i] and b[x-i] for i in range(1,x//2+1)),('decomposable',x,row))

def build(tmp):
    out={}; cc=os.environ.get('CXX','c++')
    for p in sorted((P/'src').glob('*.cpp')):
        must(hashlib.sha256(p.read_bytes()).hexdigest()==D['source_sha256'][p.name],('source digest',p.name))
        for e in ([5,6] if p.stem.startswith('box_') else [0]):
            k=p.stem+(str(e) if e else '')
            target=pathlib.Path(tmp)/k
            subprocess.run([cc,'-std=c++17','-O3','-UNDEBUG']+(['-DE=%d'%e] if e else [])+[str(p),'-o',str(target)],check=True)
            out[k]=str(target)
    must(len(out)==8,'wrong number of checkers')
    return out

def invoke(exe,*args):
    p=subprocess.run([exe]+list(map(str,args)),stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
    must(p.returncode==0 and 'NEGATIVE' not in (p.stdout+p.stderr),(pathlib.Path(exe).name,args,p.returncode,p.stdout[-1400:],p.stderr[-1400:]))
    return p.stdout.strip().splitlines()

def box(exe,kind,m,e,q0,power,first,stop,unresolved=(),expected_nodes=None):
    reps=orbits(m,e); lines=invoke(exe,m,q0,power,first,stop)
    want=list(range(first,min(stop,len(reps)))); must(len(lines)==len(want)+1,'orbit count')
    unknown=[]; nodes=0; summary=lines[-1]
    for i,line in zip(want,lines[:-1]):
        ma=re.search(r'labels=([\d,]+)',line)
        labels=tuple(int(t) for t in ma.group(1).rstrip(',').split(','))
        must((labels,num(line,'size'))==reps[i] and num(line,'orbit')==i,(m,e,i,line))
        v=num(line,'boxes'); nodes+=v
        if 'PASS' not in line:
            must('UNKNOWN' in line or 'UNRESOLVED' in line,line); unknown.append(i); continue
        if kind=='diameter':
            leaves=num(line,'by_diameter')+num(line,'by_mean')
            must(v==2*leaves-1,('binary tree',line))
        else:
            leaves=num(line,'label')+num(line,'mean')
            must(3*leaves==2*v+e-1,('ternary forest',line))
    must(unknown==list(unresolved),(m,e,q0,unknown))
    must((num(summary,'passed'),num(summary,'unresolved'))==(len(want)-len(unknown),len(unknown)),summary)
    must(nodes==num(summary,'boxes' if kind=='diameter' else 'face_boxes'),summary)
    if expected_nodes is not None: must(nodes==expected_nodes,('node total',kind,m,e,q0,nodes,expected_nodes))
    return '%s e=%d m=%d c>%dm, %d checked, %d unresolved, %d nodes'%(kind,e,m,q0,len(want),len(unknown),nodes)

def finite(exe,kind,q,lo,hi,count,witness=None,quick=False):
    lines=invoke(exe,q,lo,hi)
    if kind=='apery':
        z=lines[-1].split(); actual=int(z[z.index('exact')+1]); row=list(map(int,z[z.index('witness')+1:]))
        if actual==0: row=None
    else:
        plain=[s for s in lines if s.startswith('m=')]; must(len(plain)==hi-lo+1,(q,lo,hi,len(plain)))
        counts={}; prev=0
        for m,line in zip(range(lo,hi+1),plain):
            cur=num(line,'exact_depth')
            must(num(line,'m')==m and num(line,'prefix_cost_cuts')==0 and cur>=prev,line)
            counts[m]=cur-prev; prev=cur
        actual=prev
        candidates=[list(map(int,s.split()[1:])) for s in lines if s.startswith('CANDIDATE')]
        row=min(candidates) if candidates else None
        if q==8 and (lo,hi)==(19,35):
            must(len(candidates)==1,'claimed unique minimum')
        if q==8 and (lo,hi)==(201,300):
            must(max(m for m in counts if counts[m])==D['finite_q8']['largest_m_with_example'],'maximum multiplicity')
    if row is not None: independent_witness(row)
    must(actual==count and (quick or row==witness),(kind,q,(lo,hi),actual,count,row,witness))
    return '%s e=5 q=%d m=%d..%d: %d semigroups'%(kind,q,lo,hi,actual)

def exception(exe,kind):
    s=invoke(exe)[-1]; x=D['m19_e6_finite_residual']
    must(num(s,'supports')==18 and num(s,'primitive_semigroups')==x['semigroups'] and num(s,'min')==x['min_W'],s)
    must(num(s,'all_assignments' if kind=='apery' else 'candidate_assignments')==x['label_assignments'],s)
    row=list(map(int,s.split(' witness ')[1].split()))
    must(row==x['witness'],s);independent_witness(row,True)
    return '%s e=6 m=19 residual 3m<c<=18m: %d semigroups, minimum W=%d'%(kind,x['semigroups'],x['min_W'])

def main():
    ap=argparse.ArgumentParser(description=__doc__);modes=ap.add_mutually_exclusive_group()
    for t in ['quick','finite','boxes','full']: modes.add_argument('--'+t,action='store_true')
    ap.add_argument('--jobs',type=int,default=1,help='simultaneous checks, default 1')
    args=ap.parse_args();must(1<=args.jobs<=32,'--jobs must be 1..32')
    quick=args.quick or not (args.full or args.boxes or args.finite)
    for x in D['finite_q4_to_q7_m_ge_19']+D['finite_q8']['intervals']:
        if x['witness'] is not None: independent_witness(x['witness'])
    independent_witness(D['m19_e6_finite_residual']['witness'],True)
    independent_witness([25,76,79,82,83,225,57,60])
    rows=D['e5_unbounded']['rows']; ex=D['m19_e6_unbounded']; r6=orbits(19,6)
    must(len(r6)==ex['orbits'] and sum(s for _,s in r6)==ex['supports'] and r6[ex['unresolved_orbit']]==(tuple(ex['labels']),ex['orbit_size']),'e6 support coverage')
    for v in rows:
        o=orbits(v['m'],5);must(len(o)==v['orbits'] and sum(s for _,s in o)==v['supports'],('e5 support coverage',v['m']))
    must(sum(z['semigroups'] for z in D['finite_q8']['intervals'])==D['finite_q8']['total'],'q8 total')
    must(sum(z['semigroups'] for z in D['finite_q8']['intervals'][1:])==D['finite_q8']['m_ge_19'],'q8 m>=19 total')
    with tempfile.TemporaryDirectory(prefix='wilf-check-') as tmp:
        b=build(tmp);tasks=[]
        for idx,kind in enumerate(['diameter','generator']):
            exp5=[11,7][idx];exp6=[10,7][idx];column=['dyadic_nodes','ternary_nodes'][idx]
            if args.boxes or args.full:
                for v in rows:
                    tasks.append((box,(b['box_'+kind+'5'],kind,v['m'],5,8,exp5,0,100000,(),v[column])))
                tasks.append((box,(b['box_'+kind+'6'],kind,19,6,3,exp6,0,100000,[447],ex[column])))
            elif quick:
                tasks.append((box,(b['box_'+kind+'5'],kind,19,5,8,exp5,0,1)))
            if args.boxes or args.full or quick:
                tasks.append((box,(b['box_'+kind+'6'],kind,19,6,18,[11,7][idx],447,448,(),ex[column+'_residual'])))
        for kind in ['apery','membership']:
            if args.finite or args.full:
                for x in D['finite_q4_to_q7_m_ge_19']+[{**v,'q':8} for v in D['finite_q8']['intervals']]:
                    tasks.append((finite,(b['finite_'+kind],kind,x['q'],*x['m'],x['semigroups'],x['witness'])))
            elif quick:
                tasks.append((finite,(b['finite_'+kind],kind,8,5,5,351,None,True)))
            if args.finite or args.full or quick: tasks.append((exception,(b['exception_'+kind],kind)))
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futures=[pool.submit(fn,*par) for fn,par in tasks]
            for f in concurrent.futures.as_completed(futures): print('OK',f.result(),flush=True)
    print('PASS',('smoke checks only; use --full for the complete certificate' if quick else ('all packaged computations' if args.full else 'selected computations')))
if __name__=='__main__':main()
