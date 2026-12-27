"""Verify the full integer/interval cover, with optional independent shards."""
from pathlib import Path
from fractions import Fraction as F
import json,gzip,subprocess,sys
ROOT=Path(__file__).resolve().parent
D=ROOT/'certificates'
manifest=json.loads((D/'manifest.json').read_text())
N=8
expected0=set(range(5,21))|{0,32,65,257,513}
assert {int(k)for k in manifest}==expected0
def fn(b):
    path=D/manifest[str(b)]
    assert path.is_file() and path.resolve().parent==D
    q=F(json.loads(gzip.decompress(path.read_bytes()))['y'])
    assert q==(F(2,b-1)if b else F(0))
    return str(path)
pieces=[
    [(32,20,20,31),(65,32,32,64)],
    [(257,65,65,128)],
    [(257,65,129,192)],
    [(257,65,193,256)],
    [(513,257,257,341)],
    [(513,257,342,426)],
    [(513,257,427,512)],
]
ix=list(range(5,20))
for p in pieces:
    for left,right,n0,n1 in p:
        assert left>=n1>=n0>=right
        ix.extend(range(n0,n1+1))
assert sorted(ix)==list(range(5,513))
def run(module,*args):
    subprocess.run([sys.executable,str(ROOT/module),*map(str,args)],check=True,cwd=ROOT)
def do(i):
    assert 0<=i<N
    if i==0:
        assert F(2,513-1)==F(1,256)
        run('verify_portable_point.py',*[fn(k)for k in range(5,20)])
        run('portable_interp.py',fn(0),fn(513))
    else:
        for a,b,l,h in pieces[i-1]:
            run('portable_integer_cover.py',fn(a),fn(b),l,h)
    print('Verified coverage shard',i,flush=True)
if __name__=='__main__':
    if not (ROOT/'portable-d4'/'groups.json').is_file():
        run('portable_pencil.py')
    if len(sys.argv)==2:do(int(sys.argv[1]))
    else:
        for i in range(N):do(i)
        print('All integers b >= 5 covered exactly.',flush=True)
