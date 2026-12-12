"""Join exactly the kernel-checked source modules recorded by run.py.

This operation is textual. It does not claim that the result has been checked as a
single file, nor that it fits any external submission limit.
"""
from pathlib import Path
import argparse,hashlib,json
import os
ROOT=Path(__file__).resolve().parent
def export(source,dest,project):
    rec=json.loads((source/'verified.json').read_text())
    if project and 'allIndexed' not in rec['aggregate']['targets']:
        raise ValueError('The full indexed result is required before exporting an OMA candidate')
    if dest.exists():raise FileExistsError(dest)
    tmp=dest.with_suffix('.part')
    with tmp.open('x',encoding='utf8') as out:
        out.write('import OMAStatements.S_oeis_a322099\n' if project else 'import Std\n')
        for x in [rec['core'],*rec['shards'],rec['aggregate']]:
            p=source/(x['module']+'.lean')
            data=p.read_bytes()
            if hashlib.sha256(data).hexdigest()!=x['source']:raise ValueError('stale source '+x['module'])
            out.write('\n')
            for line in data.decode().splitlines():
                if not line.startswith(('import ','#print ')):out.write(line+'\n')
        if project:out.write((ROOT/'adapter.txt').read_text())
    tmp.replace(dest)
    print(dest,dest.stat().st_size,'bytes. This export requires a fresh single-file check.')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('dest',type=Path)
    p.add_argument('--source',type=Path,default=ROOT/'build')
    p.add_argument('--project',action='store_true',help='emit an untested candidate using the OMA import and Mathlib adapter')
    a=p.parse_args()
    export(a.source,a.dest,a.project)
