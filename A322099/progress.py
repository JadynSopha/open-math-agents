"""Progress from successful shard receipts, irrespective of aggregate status."""
from pathlib import Path
import json,re,hashlib
root=Path(__file__).resolve().parent/'build'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def ranges():
    by_type={False:set(),True:set()}
    for p in root.glob('Cases*to*.json'):
        m=re.fullmatch(r'Cases(\d+)to(\d+)',p.stem)
        if not m:continue
        a,b=map(int,m.groups())
        rec=json.loads(p.read_text())
        obj=p.with_suffix('.olean')
        src=p.with_suffix('.lean')
        if obj.exists() and src.exists() and sha(src)==rec['source'] and sha(obj)==rec['object']:
            by_type[a>=6000].update(range(a,b))
    return by_type
if __name__=='__main__':
    r=ranges()
    for key,lo,hi in [(False,8,6000),(True,6000,12720)]:
        missing=sorted(set(range(lo,hi))-r[key])
        print('seeds' if key else 'ordinary',len(r[key]),'of',hi-lo,'first missing',missing[:1])
    print('Checked leaf cases',sum(map(len,r.values())),'of 12712. Aggregate proof is a separate step.')
