"""Restore the exact modular Lean sources from the compact archive without compiling."""
from pathlib import Path
import json,hashlib,re
from run import window,ROOT
def verify_and_save(output,rec,content):
    if hashlib.sha256(content).hexdigest()!=rec['source']:
        raise ValueError('source digest mismatch for '+rec['module'])
    (output/(rec['module']+'.lean')).write_bytes(content)
def restore(evidence,out):
    rec=json.loads((evidence/'verified.json').read_text())
    out.mkdir(exist_ok=True)
    for key in ('core','aggregate'):
        r=rec[key]
        verify_and_save(out,r,(evidence/(r['module']+'.lean')).read_bytes())
    for r in rec['shards']:
        a,b=map(int,re.fullmatch(r'Cases(\d+)to(\d+)',r['module']).groups())
        name,text=window(a,b)
        if [name]!=r['targets']:raise ValueError(name)
        verify_and_save(out,r,text.encode())
    (out/'verified.json').write_bytes((evidence/'verified.json').read_bytes())
    print(len(rec['shards']),'case modules plus Kernel and Aggregate restored with verified source digests.')
if __name__=='__main__':
    restore(ROOT/'evidence',ROOT/'proof')
