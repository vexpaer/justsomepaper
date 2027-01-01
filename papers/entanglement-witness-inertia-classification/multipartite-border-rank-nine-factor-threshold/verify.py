"""Replay the exact nine-tuple reduction and the pure-Python factor proof."""
import os,ast,subprocess
from pathlib import Path
here=Path(__file__).resolve().parent
os.chdir(here)
expected=[
 (71,14,9,4,57,71,70),(71,20,8,5,51,71,70),
 (72,14,9,4,58,72,71),(72,14,10,4,58,72,71),
 (72,15,9,4,57,72,71),(72,15,9,5,57,72,71),
 (72,20,8,5,52,72,71),(72,21,8,6,51,72,71),(72,22,9,7,50,72,71)]
out=subprocess.check_output(['python3','dp9-ref1418b.py'],env={**os.environ,'FLAGS':'eca'},text=True)
lists=[ast.literal_eval(s) for s in out.splitlines() if s.startswith('[')]
assert lists==[[],expected],out
os.environ['FLAGS']='eca'
exec(open('dp9-ref1418b.py').read().split('for typ in (0,1):\n cases=[]')[0])
for m,t,v,b,a,target,r in expected:
 if t in (14,15):
  assert lower(7,a,v-1,(t+1)//2,True)>=a-3
  assert lower(2,t,b,1,True)>=t-7
assert lower(7,51,7,11,True)>=49
assert lower(7,50,8,11,True)==50
for p in (1000003,1000033):
 out=subprocess.check_output(['python3','jet-factor-r9.py'],env={**os.environ,'PRIME':str(p)},text=True)
 assert 'domains 33 patterns 60 checks 10440 failures 0 product exclusions 13' in out,out
 print(out.splitlines()[0])
for p in (1000003,1000033):
 for n,c1,c2 in [('t20',99,1391),('t21',1,1)]:
  s=(here/'logs'/f'{n}-{p}.log').read_text()
  assert 'failed 0' in s and 'FAIL' not in s
  if n=='t20':
   assert f'size 71 checked {c1} failed 0' in s and f'size 72 checked {c2} failed 0' in s
  else: assert 'size 72 checked 1 failed 0' in s
print('All exact DP and partial-jet factor checks passed; preserved large census logs are recorded separately.')
