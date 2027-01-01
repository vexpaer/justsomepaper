"""Exact reproducible certificates for every high-vertex rank-ten first-row tuple."""
import ast,os,subprocess,tempfile
from pathlib import Path
os.chdir(Path(__file__).resolve().parent)
env={**os.environ,'FLAGS':'eca'}
# Two newly used monotonic extensions are discussed in the manuscript.
output=subprocess.check_output(['python3','dp10-firstrow-v2.py'],env=env,text=True)
tuples=ast.literal_eval(output.splitlines()[-1])
assert len(tuples)==47 and sum(x[2]>=8 for x in tuples)==18
assert [x for x in tuples if x[2]>=8 and x[1]>22]==[(81,27,8,6,54,80),(81,28,8,7,53,80),(81,29,8,7,52,80)]
print(output.splitlines()[0],flush=True)
exec(open('cases9.py').read().split('for typ in (0,1):')[0])
assert L[52]==140<7*(29-7)
with tempfile.TemporaryDirectory() as td:
 for prime,seed in [(1000003,20270101),(1000033,20270102)]:
  runenv={**env,'PRIME':str(prime)}
  subprocess.check_call(['python3','factor-firstrow.py'],env=runenv)
  exe=str(Path(td)/'cert')
  args=['g++','-std=c++20','-O3',f'-DPRIME={prime}',f'-DSEED={seed}']
  subprocess.check_call(args+['link-rank3.cpp','-o',exe])
  summaries=[]
  for n,m,target,md,expect in [(6,27,20,1,61),(7,28,21,2,0),(7,29,22,3,1)]:
   out=subprocess.check_output([exe,str(n),str(m),str(target),str(md)],text=True)
   fs=[line for line in out.splitlines() if line.startswith('FAIL')]
   assert len(fs)==expect
   for line in fs:
    _,a,b,r=line.split();s=int(a)+(int(b)<<64);faces=[f for f in range(1<<n) if s>>f&1]
    assert len(faces)==m
    assert all((f^(1<<j)) in faces for f in faces for j in range(n) if f>>j&1)
    inc=[sum(f>>j&1 for f in faces) for j in range(n)]
    if n==6:assert min(inc)==1
    else:assert set(faces)=={f for f in range(128) if f.bit_count()<=2}
   assert f'fails={expect} ' in out.splitlines()[-1]
   print(out.splitlines()[-1],flush=True)
  subprocess.check_call(args+['audit-rank.cpp','-o',exe])
  subprocess.check_call([exe])
print('Exact rank-ten first row: all 18 high-vertex residuals covered. PASS')
