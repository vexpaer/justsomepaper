import re,pathlib
p=pathlib.Path(__file__).resolve().parent
expected={(m,n) for m in range(2,9) for n in range(m+2,10)}
seen={};leaf=0;tested=0
for line in p.joinpath('verification.log').read_text().splitlines():
 a=re.fullmatch(r'(\d+) (\d+) (\d+) cells min 4x gap (\d+) / (\d+)',line)
 b=re.fullmatch(r'(\d+) (\d+) (\d+) leaf cells (\d+) tested cells max denominator (\d+) min 4x gap (\d+) / (\d+)',line)
 if not (a or b):raise ArithmeticError(line)
 if a:
  m,n,c,v,d=map(int,a.groups());t=c
  if c!=512*10240:raise ArithmeticError(line)
 else:
  m,n,c,t,dep,v,d=map(int,b.groups())
  if c%10240 or t%10240 or c<512*10240 or t!=2*c-512*10240 or dep<512 or dep>32768 or dep&(dep-1):raise ArithmeticError(line)
 if d!=2**80 or 100*v<=d or (m,n) in seen:raise ArithmeticError(line)
 seen[m,n]=v;leaf+=c;tested+=t
if set(seen)!=expected:raise ArithmeticError((set(seen),expected))
k=min(seen,key=seen.get)
print('PASS',len(seen),'pairs',leaf,'leaf cells',tested,'tested cells','minimum numerator',seen[k],'pair',k,'denominator',2**80)
