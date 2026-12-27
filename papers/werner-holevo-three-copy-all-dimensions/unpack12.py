"""Unpack the public 12-copy split certificate tables, with exact index checks."""
from fractions import Fraction as Q
from pathlib import Path
import gzip,json,lzma,sys
scope=sys.argv[1]
prefix='n12-covered-charts.json.xz' if scope=='charts' else 'n12-finite-points.json.xz'
files=sorted(Path('.').glob(prefix+'.part*'));assert files
assert [p.name for p in files]==[f'{prefix}.part{i:03}' for i in range(len(files))]
data=json.loads(lzma.decompress(b''.join(p.read_bytes() for p in files)))
if scope=='charts':
 assert isinstance(data,list) and len(data)==41
 with gzip.open('n12-covered-charts.json.gz','wt') as z:json.dump(data,z,separators=(',',':'))
elif scope=='points':
 assert set(data)=={str(d) for d in range(4,29)}
 for d,s in data.items():
  y=Q(2,int(d)-1);assert Q(s['y'])==y
  f='certificate12-'+str(y).replace('/','_')+'-charts.json.gz'
  with gzip.open(f,'wt') as z:json.dump(s,z,separators=(',',':'))
else:raise RuntimeError('unknown scope')
