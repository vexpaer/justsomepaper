"""Cover every b>5 using strict Gram witnesses."""
import gzip,json,os,subprocess,sys,tarfile
from fractions import Fraction as F
from pathlib import Path
ROOT=Path(__file__).resolve().parent
D=ROOT/'certificates'
direct=(*range(6,20),*range(23,28))
pieces=[
 [(32,20,20,22),(32,20,28,31)],
 [(65,32,32,64)],
 [(257,65,65,128)],
 [(257,65,129,192)],
 [(257,65,193,256)],
 [(513,257,257,341)],
 [(513,257,342,426)],
 [(513,257,427,512)],
]
manifest=json.loads((D/'manifest.json').read_text())
assert set(map(int,manifest))==set(direct)|{0,20,32,65,257,513}
ix=list(direct)
for p in pieces:
    for left,right,n0,n1 in p:
        assert left>=n1>=n0>=right>5
        ix.extend(range(n0,n1+1))
assert sorted(ix)==list(range(6,513))
def fn(b):
    path=D/manifest[str(b)]
    assert path.resolve().parent==D and path.is_file()
    assert F(json.loads(gzip.decompress(path.read_bytes()))['y'])==(F(2,b-1)if b else F(0))
    return str(path)
def run(module,*args):
    env=dict(os.environ,WH_LOW='5')
    subprocess.run([sys.executable,str(ROOT/module),*map(str,args)],check=True,cwd=ROOT,env=env)
def do(i):
    assert 0<=i<=len(pieces)
    if i==0:
        assert F(2,513-1)==F(1,256)
        run('verify_direct_compact.py',*map(fn,direct))
        run('portable_recenter_strict_low.py',fn(0),fn(513),'0','1/256')
    else:
        for a,b,l,h in pieces[i-1]:
            run('portable_integer_strict_low.py',fn(a),fn(b),l,h)
    print('Verified strict coverage shard',i,flush=True)
if __name__=='__main__':
    assert __debug__
    if not (ROOT/'portable-d5'/'groups.json').exists():
        with tarfile.open(ROOT/'compression-d5.tar.gz') as z:
            for v in z.getmembers():
                assert not v.issym() and not v.islnk()
                assert (ROOT/v.name).resolve().is_relative_to(ROOT)
            z.extractall(ROOT,filter='data')
        run('portable_dlow.py')
    if len(sys.argv)==2:do(int(sys.argv[1]))
    else:
        for i in range(len(pieces)+1):do(i)
        print('All integers b > 5 covered exactly with strict positive margins.',flush=True)
