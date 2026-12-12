"""Compile only the archived Lean sources, with no certificate-generation code."""
import argparse,concurrent.futures,hashlib,json,os,subprocess
from pathlib import Path
def replay(folder,jobs):
    info=json.loads((folder/'verified.json').read_text())
    base=folder/'compiled'
    base.mkdir(exist_ok=True)
    def check(item):
        m=item['module']
        path=folder/(m+'.lean')
        if hashlib.sha256(path.read_bytes()).hexdigest()!=item['source']:raise ValueError(m)
        r=subprocess.run([os.environ.get('LEAN','lean'),'-j1','-s','65536','-o',str(base/(m+'.olean')),m+'.lean'],
           cwd=folder,env=dict(os.environ,LEAN_PATH=str(base)),stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if r.returncode or 'sorryAx' in r.stdout or any(
           ("'"+x+"' depends on axioms: [propext, Classical.choice, Quot.sound]") not in r.stdout.splitlines()
           for x in item['targets']):
            raise RuntimeError(m+' '+r.stdout[:1500])
        print(r.stdout.strip(),flush=True)
    check(info['core'])
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        list(pool.map(check,info['shards']))
    check(info['aggregate'])
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--folder',type=Path,default=Path('proof'))
    a=p.parse_args()
    replay(a.folder.resolve(),a.jobs)
