"""Deterministic storage codec. Lean checks the outputs, never the codec."""
import sys,zipfile,hashlib,struct
from array import array
from pathlib import Path
from functools import lru_cache
ROOT=Path(__file__).resolve().parent
DATA=ROOT/'routes.zip'
D=17734003261542334012670424000
ORIGINAL='ca555b2b5e85fb629cc23c1afd71ff4080e96d9406352d2eb12aacd6e5004a29'
def tab(name):
    s=(ROOT/'Kernel.lean').read_text().split('def '+name+' : Nat := ',1)[1].splitlines()[0]
    t=int(s,16)
    return [(t>>(12*i))&4095 for i in range(1050)]
left,right=tab('leftTab'),tab('rightTab')
tag={x:i for i,x in enumerate(left)}
exit_offset=dict(zip(left,right))
def count(n):
    return n if n<6000 else n-1470
def block(n):
    return 8+32*((n-8)//32)
def offsets(n):
    return sum(count(m) for m in range(block(n),n))
def encode_token(n,x):
    if n<6000:return x
    if x<=n-2940:return x+1469
    if 2100<=n-x<2520:return n-x-1050
    return tag[n-x]
@lru_cache(maxsize=1)
def neighbors():
    # A gap is (x+y)(x-y). Enumerate its factors with the same parity.
    div=[i for i in range(1,25439) if D%i==0]
    adj=[[] for _ in range(12720)]
    for s in div:
        q=D//s
        for d in div:
            if d>=s or s+d>25438:break
            if (s^d)&1 or q%d:continue
            a,b=(s+d)//2,(s-d)//2
            adj[a].append(b)
            adj[b].append(a)
    return [array('H',sorted(a)) for a in adj]
def as_le(a):
    if sys.byteorder=='little':return a.tobytes()
    return b''.join(struct.pack('<H',x) for x in a)
def make(source):
    if hashlib.sha256(source.read_bytes()).hexdigest()!=ORIGINAL:raise ValueError('wrong input digest')
    idx=[]
    for row in neighbors():
        v=array('H',[65535])*12720
        for i,y in enumerate(row):v[y]=i
        idx.append(v)
    with source.open('rb') as f,zipfile.ZipFile(DATA,'w',zipfile.ZIP_DEFLATED,compresslevel=5) as z:
        for lo in range(8,12720,32):
            packet=array('H')
            for n in range(lo,min(lo+32,12720)):
                a=array('H')
                a.fromfile(f,count(n))
                if sys.byteorder!='little':a.byteswap()
                packet.append(a[0])
                prev=a[0]
                for x in a[1:]:
                    end=prev if n<6000 else n-exit_offset.get(n-prev,n-prev)
                    rank=idx[end][x]
                    if rank==65535:raise ValueError((n,end,x))
                    packet.append(rank)
                    prev=x
            raw=as_le(packet)
            z.writestr(str(lo),raw[::2]+raw[1::2])
            if lo%1024==8:print(lo,flush=True)
@lru_cache(maxsize=2)
def load(lo):
    with zipfile.ZipFile(DATA) as z:raw=z.read(str(lo))
    if len(raw)!=2*sum(count(n) for n in range(lo,min(12720,lo+32))):raise ValueError('bad length')
    return raw
def record(n):
    if not 8<=n<12720:raise ValueError(n)
    adj=neighbors()
    a=load(block(n)); i=offsets(n); k=len(a)//2
    x=a[i]+(a[k+i]<<8)
    out=array('H',[x])
    for j in range(i+1,i+count(n)):
        end=x if n<6000 else n-exit_offset.get(n-x,n-x)
        x=adj[end][a[j]+(a[k+j]<<8)]
        out.append(x)
    return out
def tokens(n):
    if n<6000:return record(n)
    return [encode_token(n,x) for x in record(n)]
def audit():
    sha=hashlib.sha256()
    for n in range(8,12720):
        r=record(n)
        sha.update(as_le(r))
        seen=bytearray(len(r));s=0;last=0
        for x in r:
            i=encode_token(n,x)-(n<6000)
            if not 0<=i<len(seen) or seen[i]:raise ValueError(('coverage',n,i))
            seen[i]=1
            if last:
                c,rem=divmod(D,last*last-x*x)
                if rem:raise ValueError(('gap',n,x))
                s+=c
            last=x if n<6000 else n-exit_offset.get(n-x,n-x)
        if s or last<=r[0]:raise ValueError(('weight or orientation',n))
        if n%1000==0:print('audited through',n,flush=True)
    if sha.hexdigest()!=ORIGINAL: raise ValueError('round trip digest mismatch')
    print('PASS 12712 records, byte-exact SHA-256',sha.hexdigest())
if __name__=='__main__':
    if len(sys.argv)==2:make(Path(sys.argv[1]))
    else:audit()
