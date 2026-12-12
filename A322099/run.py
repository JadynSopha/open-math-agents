"""Generate, check, cache and combine finite proofs. No external Python packages."""
import argparse,hashlib,json,os,subprocess,time,sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import codec
from codec import ROOT
BUILD=ROOT/'build'
LEAN=os.environ.get('LEAN','lean')
ENV=dict(os.environ,LEAN_PATH=str(BUILD))
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def packed(a,w):
    # Pack eight fields at a time. Eight w-bit fields occupy exactly w bytes.
    buf=bytearray()
    rem=len(a)%8
    if rem:
        v=0
        for x in a[:rem]:v=(v<<w)+x
        buf.extend(v.to_bytes(w,'big'))
    for j in range(rem,len(a),8):
        v=0
        for x in a[j:j+8]:v=(v<<w)+x
        buf.extend(v.to_bytes(w,'big'))
    return int.from_bytes(buf,'big')
def literal(v):
    if v.bit_length()<=4096:return hex(v)
    t=((v.bit_length()//2+3)//4)*4
    return f'(Nat.lor {literal(v%(1<<t))} (Nat.shiftLeft {literal(v>>t)} {t}))'
def proof(n):
    a=codec.tokens(n)
    w=max(a).bit_length()
    v=packed(a,w)
    ty,method=('Good','fastDirect') if n<6000 else ('Seed','fastSeed')
    return f"""set_option maxRecDepth 80000 in
set_option maxHeartbeats 15000000 in
theorem case{n} : {ty} {n} :=
  {method} {n} {w} {literal(v)} (by decide) (by decide) (by decide +kernel)
"""
def combine(items):
    if len(items)==1:return items[0]
    m=len(items)//2
    return f'(Sun.merge {combine(items[:m])} {combine(items[m:])})'
def window(a,b):
    if not 8<=a<b<=12720 or a<6000<b:raise ValueError((a,b))
    P='Good' if a<6000 else 'Seed'
    name=f'span{a}to{b}'
    leaves=[f'(Sun.atom (P := {P}) (lo := {i}) case{i})' for i in range(a,b)]
    body='import Kernel\nopen Sun\n'+''.join(proof(i) for i in range(a,b))
    body+=f'set_option maxHeartbeats 4000000 in\ntheorem {name} : Span {P} {a} {b} :=\n  {combine(leaves)}\n#print axioms {name}\n'
    return name,body
def batches(a,b):
    # Ensure the previous checkpoint is a union of entire shards.
    while a<b:
        edge=next(x for x in [258,600,601,1000,1001,6000,6002,12720] if x>a)
        z=min(b,edge,a+min(64,max(2,44000//codec.count(a))))
        yield a,z
        a=z
def check(task):
    name,body,targets,base=task
    src=BUILD/(name+'.lean');obj=src.with_suffix('.olean')
    receipt=src.with_suffix('.json')
    key=hashlib.sha256((base+body).encode()).hexdigest()
    if receipt.exists() and obj.exists() and src.exists():
        info=json.loads(receipt.read_text())
        if info['key']==key and digest(obj)==info['object'] and src.read_text()==body:
            print('cached',name,flush=True)
            return info
    receipt.unlink(missing_ok=True)
    obj.unlink(missing_ok=True)
    src.write_text(body)
    t=time.monotonic()
    r=subprocess.run([LEAN,'-j1','-s','65536','-o',obj.name,src.name],cwd=BUILD,env=ENV,
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    dt=round(time.monotonic()-t,3)
    src.with_suffix('.log').write_text(r.stdout)
    expected=[f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in targets]
    if r.returncode or not obj.exists() or 'sorryAx' in r.stdout or any(x not in r.stdout.splitlines() for x in expected):
        raise RuntimeError(f"{name} failed (exit {r.returncode}). Inspect {name}.log\n"+r.stdout[:600])
    rec=dict(module=name,key=key,object=digest(obj),seconds=dt,targets=targets,version=VERSION,source=digest(src))
    tmp=receipt.with_suffix('.tmp')
    tmp.write_text(json.dumps(rec,indent=2)+'\n')
    tmp.replace(receipt)
    print('checked',name,dt,flush=True)
    return rec
def main():
    global VERSION
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ranges',nargs='*',help='inclusive ranges e.g. 258-500 6002-6010 12719')
    parser.add_argument('--all',action='store_true')
    parser.add_argument('--remaining',action='store_true',help='only the original 12458 outstanding checks')
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--emit',type=int,help='print standalone Lean source for one base case')
    args=parser.parse_args()
    if args.emit is not None:
        n=args.emit
        print((ROOT/'Kernel.lean').read_text(),'\nopen Sun\n',proof(n))
        if n>=6000:
            print(f'theorem family{n} (t : Nat) : IndexedGood ({n}+6720*t) := toIndexed _ (from_seed {n} (by decide) case{n} t)')
        else:print(f'theorem checked{n} : IndexedGood {n} := toIndexed _ case{n}')
        return
    if sum(map(bool,[args.all,args.remaining,args.ranges]))!=1 or args.jobs<1:parser.error('choose --all, --remaining, or ranges and positive --jobs')
    if args.all:intervals=[(8,12720)]
    elif args.remaining:intervals=[(258,600),(601,1000),(1001,6000),(6002,12720)]
    else:
        intervals=[]
        for spec in args.ranges:
            a,_,b=spec.partition('-')
            intervals.append((int(a),int(b or a)+1))
    intervals.sort()
    prev=8
    for a,b in intervals:
        if not prev<=a<b<=12720:parser.error('overlap or invalid base interval')
        prev=b
    BUILD.mkdir(exist_ok=True)
    VERSION=subprocess.check_output([LEAN,'--version'],text=True).strip()
    headers=['Sun.fastDirect','Sun.fastSeed','Sun.complete']
    kernel=(ROOT/'Kernel.lean').read_text()+''.join('#print axioms '+x+'\n' for x in headers)
    core=check(('Kernel',kernel,headers,VERSION))
    spans=[p for a,b in intervals for p in batches(a,b)]
    codec.neighbors()
    def worker(p):
        a,b=p
        target,body=window(a,b)
        return check((f'Cases{a}to{b}',body,[target],core['key']))
    with ThreadPoolExecutor(args.jobs) as pool:
        finished=list(pool.map(worker,spans))
    # Build a theorem for each contiguous range, including a progression for each covered seed.
    body=''.join('import '+x['module']+'\n' for x in finished)+'open Sun\n'
    groups=[]
    for (a,b),x in zip(spans,finished):
        if not groups or groups[-1][1]!=a or a==6000:groups.append([a,b,[]])
        groups[-1][1]=b
        groups[-1][2].append(x['targets'][0])
    targets=[]
    for a,b,ns in groups:
        name=f'block{a}to{b}'
        typ='Good' if a<6000 else 'Seed'
        body+=f'set_option maxHeartbeats 12000000 in\ntheorem {name} : Span {typ} {a} {b} := {combine(ns)}\n'
        if a<6000:
            body+=f'theorem indexed{a}to{b} (m : Nat) (lo : {a} ≤ m) (hi : m < {b}) : IndexedGood m := toIndexed _ ({name} m lo hi)\n'
        else:
            body+=f'theorem indexed{a}to{b} (m t : Nat) (lo : {a} ≤ m) (hi : m < {b}) : IndexedGood (m+6720*t) := toIndexed _ (from_seed m (by omega) ({name} m lo hi) t)\n'
        targets.append(f'indexed{a}to{b}')
    # Produce a conditional reduction whose premises are precisely the unchecked intervals.
    missing=[];proofs=[]
    for start,stop,ty in [(8,6000,'Good'),(6000,12720,'Seed')]:
        parts=[];pos=start
        for a,b,_ in groups+[(stop,stop,[])]:
            if a<start or b>stop:continue
            if pos<a:
                missing.append(f'(gap{pos} : Span {ty} {pos} {a})')
                parts.append(f'gap{pos}')
            if a<b:parts.append(f'block{a}to{b}')
            pos=b
        proofs.append(combine(parts))
    name='remainingRanges' if missing else 'allIndexed'
    body+='theorem '+name+' '+' '.join(missing)+' : ∀ n, 7 < n → IndexedGood n :=\n  Sun.complete '+' '.join(proofs)+'\n'
    targets.append(name)
    body+=''.join('#print axioms '+n+'\n' for n in targets)
    end=check(('Aggregate',body,targets,''.join(x['key'] for x in finished)))
    (BUILD/'verified.json').write_text(json.dumps(dict(intervals_half_open=intervals,core=core,shards=finished,aggregate=end),indent=2)+'\n')
    print('PASS',sum(b-a for a,b in intervals),'base cases. See build/Aggregate.lean')
if __name__=='__main__':main()
