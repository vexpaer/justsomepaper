from pathlib import Path
import re
tasks=[tuple(map(int,l.split())) for l in Path('needed.txt').read_text().splitlines() if l]
expected={
 (3,6,33,20,1):{(8589934591,0,19)},
 (3,6,34,21,1):{(17179869183,0,20)},
 (3,7,34,21,1):{(8589934591,1,20)},
 (3,7,35,22,1):{(17179869183,1,21),(6148914691236517207,3,21)}
}
certs=direct=0
for p in (1000003,1000033):
 t=None; seen=[]; exceptions=set()
 for l in Path(f'link-{p}.log').read_text().splitlines():
  if l.startswith('K='):
   assert t is None
   t=tuple(map(int,re.findall(r'=([0-9]+)',l)));exceptions=set()
  elif l.startswith('FAIL'):
   m=re.fullmatch(r'FAIL (\d+) (\d+) rank=(\d+)',l); assert m
   exceptions.add(tuple(map(int,m.groups())))
  else:
   s={k:int(v) for k,v in re.findall(r'([a-zA-Z_]+)=(\d+)',l)}
   assert t is not None and (s['n'],s['m'],s['target'],s['md'])==t[1:] and s['prime']==p
   assert exceptions==expected.get(t,set()) and s['fails']==len(exceptions)
   seen.append(t);t=None;certs+=s['cert'];direct+=s['direct_checks']
 assert t is None and seen==tasks
 for key in [p]:
  s={k:int(v) for k,v in re.findall(r'([a-zA-Z_]+)=(\d+)',Path(f'mixed-{key}.log').read_text())}
  assert s['b']==5 and s['h']==103 and s['C']==104 and s['deletion']==25 and s['prime']==key and s['fails']==0
  certs+=s['cert'];direct+=s['direct_checks']
print(f'{2*len(tasks)} link runs plus 2 mixed runs; {certs:,} certified branches; {direct:,} independent reverse elimination comparisons; all 5 structural exceptional masks match in each field.')
# Check maximal faces of each exceptional mask explicitly rather than inferring from rank.
for t,ex in expected.items():
 for a,b,r in ex:
  f=[i for i in range(1<<t[1]) if ((a+(b<<64))>>i)&1]
  maxf=[i for i in f if not any(i!=j and i&j==i for j in f)]
  assert len(f)==t[2]
  print(t,'maximal masks',maxf)
