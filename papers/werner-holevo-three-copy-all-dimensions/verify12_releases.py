"""Coverage glue for the n=12 release, with exact point and interval replays."""
from pathlib import Path
from subprocess import check_output
from fractions import Fraction as Q
import gzip,json,re,sys
def charts():
 p='n12-covered-charts.json.gz'
 a=json.load(gzip.open(p))
 out=check_output([sys.executable,'-u','check_mid12.py','12',p],text=True)
 hits=set(re.findall(r'12-copy exact chart ([\d/]+) to ([\d/]+)',out))
 z=Q(0)
 for r in a:
  l,h=map(Q,(r['l'],r['h']))
  assert l==z and h>l and (r['l'],r['h']) in hits
  z=h
 assert z>=Q(1,14),z
 print('Exact connected charts cover all d>=29')
def points():
 files=[f'certificate12-{str(Q(2,d-1)).replace("/","_")}-charts.json.gz' for d in range(4,29)]
 out=check_output([sys.executable,'-u','verify_fast_even.py','12',*files],text=True)
 got={Q(y) for y in re.findall(r'12 copy rational certificate: ([\d/]+) all 207 equations and 331 strict blocks passed',out)}
 assert got=={Q(2,d-1) for d in range(4,29)},got
 print('Exact point certificates cover every integer 4≤d≤28')
if sys.argv[1]=='charts':charts()
elif sys.argv[1]=='points':points()
else:raise ValueError('charts or points')
