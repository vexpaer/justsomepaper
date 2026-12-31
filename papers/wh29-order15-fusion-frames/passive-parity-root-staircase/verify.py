#!/usr/bin/env python3
from itertools import product
from collections import Counter
from math import prod,isqrt
M=20000
spf=list(range(M+2))
for p in range(2,isqrt(M+1)+1):
 if spf[p]==p:
  for k in range(p*p,M+2,p):
   if spf[k]==k:spf[k]=p
def facts(N):
 out=[]
 while N>1:
  p=spf[N];q=1
  while N%p==0:q*=p;N//=p
  v=p*p-1;b=(v&-v).bit_length()-1;out.append((q,b))
 return out
def Ts(m,case,sig):
 if case==1 or sig==-1:return (0,)if m%4==0 else(-1,1)
 return (-2,0,2)if m%4==0 else(-1,1)
def possible(m,U,r,case,sig):
 if U==1:return False
 return any(abs(m-2*T*U)<=U*U-1 and (m-2*T*U)%(1<<r)==0 for T in Ts(m,case,sig))
def q8(m,fac,case,sig):
 # Active commutator (-1)^((Mactive-1)/2) P_M: eigenvalue 1 needed.
 a=m-1 if case==1 else m+1
 if sig!=(-1)**((a-1)//2):return False
 # Exact test all binary columns. Three nonidentity elements must independently pass R397.
 for cols in product(range(4),repeat=len(fac)):
  U=[prod(q for (q,b),c in zip(fac,cols)if (c&k).bit_count()%2) for k in (1,2,3)]
  if all(possible(m,u,2,case,sig)for u in U):return True
 return False
def old_thresh(m,U,case,sig):
 if U<=1:return False
 return abs(m)<=U*U-1 if Ts(m,case,sig)==(0,)else m<=U*U-1+max(Ts(m,case,sig))*2*U
def old_q8(m,fac,case,sig):
 N=prod(q for q,b in fac)
 return old_thresh(m,N//max(q for q,b in fac),case,sig)
def rootcap(m,af,pf,case,sig,old=False):
 cap=min(b-1 for q,b in af)
 for r in range(cap,1,-1):
  fac=[q for q,b in pf if b>=r]
  if old:
   if old_thresh(m,prod(fac),case,sig):return r
  elif any(possible(m,prod(q for i,q in enumerate(fac)if mask>>i&1),r,case,sig)for mask in range(1,1<<len(fac))):return r
 return 1
counts=Counter();newq=[];newr=[];ex=[];test=0
for m in range(4,M+1,2):
 f1,f2=facts(m-1),facts(m+1)
 for case,af,pf in [(1,f1,f2),(2,f2,f1)]:
  sigs=[1]if case==1 else[-1,1]
  oldq=any(old_q8(m,pf,case,sig)for sig in sigs)
  nq=any(q8(m,pf,case,sig)for sig in sigs)
  assert not nq or oldq;test+=1
  counts['oldex',case]+=not oldq;counts['newex',case]+=not nq
  if oldq and not nq:newq.append((m,case))
  oc=max(rootcap(m,af,pf,case,sig,True)for sig in sigs)
  nc=max(rootcap(m,af,pf,case,sig)for sig in sigs)
  assert nc<=oc;test+=1
  counts['capsharpen',case]+=nc<oc
  counts['rootmax2',case]+=nc==1
  if nc<oc:newr.append((m,case,oc,nc))
  if len(af)==1 and len(pf)>=2:
   counts['primetotal',case]+=1
   counts['oldcyclic',case]+=not oldq
   counts['newcyclic',case]+=not nq
   counts['newcyc2or4',case]+=(not nq and nc<=2)
   if not nq and (oldq or nc<oc):ex.append((m,case,oldq,nq,oc,nc))
print('exact independent assertions',test)
for c in [1,2]:
 print('case',c, {k:counts[k,c]for k in ['oldex','newex','capsharpen','rootmax2','primetotal','oldcyclic','newcyclic','newcyc2or4']})
print('first new Q8 exclusions',newq[:20])
print('first stronger root caps',newr[:20])
print('first prime-active stronger cyclic caps',ex[:20])
