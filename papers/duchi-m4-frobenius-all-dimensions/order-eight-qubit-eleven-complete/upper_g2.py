from pathlib import Path
from fractions import Fraction as F
from math import ceil
import json,sys
cert=json.load(open('g2_certificate.json'))
D={tuple(map(int,k.split(','))):v['max'] for k,v in cert.items()}
counts=[(a,b,c,d,8-a-b-c-d) for a in range(9) for b in range(9-a) for c in range(9-a-b) for d in range(9-a-b-c)]
SD={k:[d for d in range(1,6) for _ in range(k[d-1])] for k in counts}
def direct(a):
 n=len(a);dp=[[0]*n for _ in range(1<<n)]
 for i in range(n):dp[1<<i][i]=1
 for m in range(1,1<<n):
  for i in range(n):
   if dp[m][i]:
    for j in range(n):
     if a[i]>>j&1 and not(m>>j&1):dp[m|1<<j][j]+=dp[m][i]
 S=sum(dp[-1]);R=sum((a[i]>>j&1)*(a[j]>>i&1)for i in range(n)for j in range(i));T=sum((a[i]>>j&1)*(a[j]>>k&1)*(a[k]>>i&1)for i in range(n)for j in range(n)for k in range(n))
 d=[m.bit_count()for m in a];ins=[sum(m>>j&1 for m in a)for j in range(n)]
 return S+24*R+2*T+2*(sum(c*(c-1)for c in ins)-2*sum(c*k for c,k in zip(ins,d)))
for k,v in D.items():
 z=cert[','.join(map(str,k))];a=z['masks']
 assert len(a)==8 and all(not (m>>i&1) for i,m in enumerate(a))
 assert sorted(m.bit_count()for m in a)==SD[k] and direct(a)==v
 if '--replay' in sys.argv:
  ss=Path('g2-'+'-'.join(map(str,k))+'.log').read_text().splitlines()[-1].split()
  assert ss[0]=='MAX' and int(ss[6])==v and int(ss[ss.index('prefix')+1])==z['prefixes'] and int(ss[ss.index('leaves')+1])==z['partial_paths']
U={}
for k in counts:
 t=SD[k];ts=sum(t)
 def bound(k0,v):
  f=SD[k0];out=F(v+28*sum(f))
  for a,b in zip(t,f):
   if a>b:out*=F(a,b)
   elif a<b:out*=F(7-a,7-b)
  old=out+28*ts
  ps=[min(F(1),F(b,a)) for a,b in zip(t,f)]
  qs=[F(max(0,b-a),7-a) for a,b in zip(t,f)]
  P=F(1)
  for p in ps:P*=p
  p2=sorted(ps)[0]*sorted(ps)[1]
  q0,rem=divmod(ts,8)
  minip=8*q0*(q0-1)+2*q0*rem
  minr=max(0,ts-28)
  add=(F(v+28*sum(f),1)-(p2-P)*(24*minr+2*minip))/P
  for i in range(8):
   coeff=[]
   for j in range(8):
    if i==j:continue
    add-=4*qs[i]*(7-f[j])/P
    coeff.append(4*((7-t[j])-(ps[i]-qs[i])*(7-f[j])/P))
   add+=sum(sorted(coeff,reverse=True)[:t[i]])
  return min(old,add+28*ts)
 U[k]=ceil(min(bound(k0,v)for k0,v in D.items()))
for k in sorted(counts,key=lambda k:sum(SD[k]),reverse=True):
 for j in range(4):
  if k[j]:
   kk=list(k);kk[j]-=1;kk[j+1]+=1;U[k]=min(U[k],U[tuple(kk)])
 if k in D:assert U[k]==D[k]+56*sum(SD[k]),(k,U[k],D[k])
for k,v in U.items():
 for j in range(4):
  if k[j]:
   kk=list(k);kk[j]-=1;kk[j+1]+=1;assert U[tuple(kk)]>=v
text=''.join(' '.join(map(str,(*k,v)))+'\n' for k,v in sorted(U.items()))
if Path('g2upper.txt').exists():assert Path('g2upper.txt').read_text()==text
else:Path('g2upper.txt').write_text(text)
obj={','.join(map(str,k)):v for k,v in U.items()}
if Path('g2upper.json').exists():assert json.load(open('g2upper.json'))==obj
else:Path('g2upper.json').write_text(json.dumps(obj,sort_keys=True)+'\n')
print('Exact profiles and witnesses',len(D),'upper bounds',len(U),'PASS')
