from pathlib import Path
import re
from math import isqrt
for p in (1000003,1000033):
 assert all(p%d for d in range(2,isqrt(p)+1))
 lines=Path(f'link-{p}.log').read_text().splitlines()
 failures=[line for line in lines if line.startswith('FAIL')]
 expected={'FAIL 15032385535 0 rank=20','FAIL 17179869183 0 rank=20','FAIL 6148914691236517207 3 rank=21'}
 assert set(failures)<=expected
 roots=[l for l in lines if not l.startswith('FAIL')]
 assert len(roots)==10 and sum(int(re.search(r'fails=(\d+)',l).group(1))for l in roots)==len(failures)
 print(p,'link runs',len(roots),'exception masks',len(failures),
       'certified branches',sum(map(int,re.findall(r'cert=(\d+)','\n'.join(roots)))),
       'direct rank checks',sum(map(int,re.findall(r'direct_checks=(\d+)','\n'.join(roots)))))
 for line in failures:
  _,a,b,rank=line.split(); x=int(a)+(int(b)<<64)
  fam=[f for f in range(128) if x>>f&1]
  print('maximal faces',[f for f in fam if not any(f!=g and f&g==f for g in fam)],rank)
assert 'cert=492545 fails=0' in Path('mix-1000003-a102.log').read_text()
assert 'fails=1' in Path('mix-1000033-a102.log').read_text()
print('ALL AUDIT CHECKS PASS')
