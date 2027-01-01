"""Exact integer checks for initial-band and factor-gap inequalities."""
from math import prod
L=[0]*139
for m in range(2,len(L)):
 L[m]=max(L[m-t]+L[t]+t for t in range(1,m//2+1))
count=0
for m0,kind in [(129,'unrestricted'),(126,'at most six factors')]:
 print(kind)
 for s in range(10):
  m=m0+s
  ts=[]
  for t in range(1,m//2+1):
   count+=1
   if 8*t<=L[m-t]+L[t]+t:ts.append(t)
  T=max(ts)
  # t<=s uses prior residue; t>=s+1 uses the already proved R10=81 lower bound.
  assert all(min(m-t,80)+min(10,t)>=81+s for t in ts if t>=s+1)
  assert m-T>=71+s
  print(f's={s} m={m} max_t={T} min_deletion={m-T} target_deletion={71+s}')
print('exact initial band incidences',count)
# Higher band induction inequality 2^(d-1)/(d+1)>=10 is true at d=8,
# and the ratio grows thereafter. Higher factor gap H ceil((2^d-18(d+1))/(d+2)).
assert 2**7>=10*9
for d in range(8,513):
 assert 2**(d-1)>=10*(d+1)
 Q=2**d-10*(d+1)
 H=(2**d-18*(d+1)+d+1)//(d+2)
 h=H-1
 assert H>=1 and 0<=h<2**(d-2) and H<=Q
 assert h*(d+2)<2**d-18*(d+1)
 assert 2**d-h>3*2**(d-2)
 assert (2**d-h)*(d+2)>2*(d+1)*(2**(d-1)+9)
print('higher-band inequalities',505,'PASS')
print('rank-ten unrestricted envelope and full attainment threshold PASS')
# Stronger residue-dependent bounds in the d=7 band with <=6 factors.
# M[0]=97 is the exact first-row result.  More faces preserve each lower bound.
M=[97]
for s in range(1,10):
 target=81+s
 for m in range(M[-1]+1,138):
  for t in range(1,m//2+1):
   a=m-t
   if 8*t>L[a]+L[t]+t:continue
   if min(a,80)+min(10,t)>=target:continue
   if any(a>=M[j] and 81+j+min(t,10)>=target for j in range(s)):continue
   break
  else:
   M.append(m);break
 else:raise AssertionError(s)
assert M==[97,120,121,123,125,126,129,130,133,135]
print('restricted upper bounds', [m-1-(80+s) for s,m in enumerate(M)])
# Perfect Hamming code length 7: parity check with distinct nonzero 3-bit columns.
code=[w for w in range(128) if __import__('functools').reduce(int.__xor__,[j+1 for j in range(7) if w>>j&1],0)==0]
assert len(code)==16
cov=[sum((w^c).bit_count()<=1 for c in code) for w in range(128)]
assert cov==[1]*128
assert [128-8*k for k in range(10,16)]==[48,40,32,24,16,8]
assert [max(0,96-8*k) for k in range(10,16)]==[16,8,0,0,0,0]
assert all(8*k+1<=128 for k in range(10,16)) and 129-9==120 and 145<=256
print('length-seven Hamming tangent cover and first rows 10–15 PASS')
import subprocess, tempfile
from pathlib import Path
subprocess.check_call(['python3','initial11-12.py'])
with tempfile.TemporaryDirectory() as td:
 for prime,seed in [(1000003,20270101),(1000033,20270102)]:
  exe=str(Path(td)/'link-rank3')
  subprocess.check_call(['g++','-std=c++20','-O3',f'-DPRIME={prime}',f'-DSEED={seed}','link-rank3.cpp','-o',exe])
  for t in (44,45,46):
   out=subprocess.check_output([exe,'6',str(t),'21','1'],text=True)
   assert 'fails=0 ' in out and 'leaves=0 ' in out
   print(out.strip())
print('rank-eleven and rank-twelve envelopes PASS')
