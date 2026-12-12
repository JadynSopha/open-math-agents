"""Review the receipts, axioms and generated Lean source of the completed run."""
from pathlib import Path
import hashlib,json,re
base=Path(__file__).resolve().parent
root=base/'build'
def check(flag):
    if not flag:raise RuntimeError('consistency check failed')
rec=json.loads((root/'verified.json').read_text())
check(rec['intervals_half_open']==[[8,12720]])
check('allIndexed' in rec['aggregate']['targets'])
check('remainingRanges' not in (root/'Aggregate.lean').read_text())
blocked=re.compile(rb'\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern|run_cmd|opaque)\b')
for row in [rec['core'],*rec['shards'],rec['aggregate']]:
    m=row['module']
    for suffix,field in [('.lean','source'),('.olean','object')]:
        data=(root/(m+suffix)).read_bytes()
        check(hashlib.sha256(data).hexdigest()==row[field])
        if field=='source':check(not blocked.search(data))
    logs=(root/(m+'.log')).read_text().splitlines()
    for th in row['targets']:
        check("'"+th+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in logs)
pos=8
for row in rec['shards']:
    name=row['module']
    a,b=map(int,re.fullmatch(r'Cases(\d+)to(\d+)',name).groups())
    check(pos==a and a<b and not a<6000<b)
    check([int(x) for x in re.findall(r'^theorem case(\d+) : ',(root/(name+'.lean')).read_text(),re.M)]==list(range(a,b)))
    pos=b
check(pos==12720)
print('Checked all generated source and object digests and axiom reports.')
print('Contiguous partition [8,12720),',len(rec['shards']),'modules and',pos-8,'leaf theorems.')
print('No occurrences of excluded proof shortcuts found.')
