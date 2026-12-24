#!/usr/bin/env python3
"""Exact rational replay of full length-17 qubit spectral certificate."""
import gzip,json,glob,sys
from checkaff import *
from multiprocessing import Pool
def split(box):
 axis=0 if box[1]-box[0]>=box[3]-box[2] else 2
 m=(box[axis]+box[axis+1])/2;A=list(box);B=list(box);A[axis+1]=m;B[axis]=m
 return tuple(A),tuple(B)
def leaves(known):
 out=[];seen=set()
 def visit(box,p):
  assert len(p)<=23
  if p in known:
   seen.add(p);z=known[p]
   if z is None:assert feasible_box(17,box) is None,(p,box);return
   assert feasible_box(17,box) is not None and z[0]=='leaf'
   assert len(z[1])==len({int(j)for j,k in z[1]})
   assert all(isinstance(j,int)and isinstance(k,int)and 0<=j<N and k>0 for j,k in z[1])
   out.append((p,box,z[1]));return
  A,B=split(box);visit(A,p+'0');visit(B,p+'1')
 visit((F(1,3),F(1),F(0),F(1,2)),'')
 assert seen==set(known),'unreachable/overlapping certificate entries'
 return out
def verify(item):
 p,box,row=item
 gap=af_row(17,box,row)
 assert gap>0,(p,box,gap)
 return gap
def read(path):
 known={}
 if path:
  with gzip.open(path,'rt')as f:
   for l in f:
    p,z=json.loads(l);assert p not in known;known[p]=z
 else:
  for fn in sorted(glob.glob('aff17v2_*.jsonl')):
   for l in open(fn):
    p,z=json.loads(l);assert p not in known or known[p]==z;known[p]=z
 return known
if __name__=='__main__':
 known=read(sys.argv[1]if len(sys.argv)>1 else 'cert17aff.jsonl.gz')
 out=leaves(known)
 print('Coverage',len(known),'leaves total',len(out),'nonempty',len(valid),'word equality types',flush=True)
 with Pool(8)as p:
  gaps=[]
  for g in p.imap_unordered(verify,out,chunksize=1):
   gaps.append(g)
   if len(gaps)%100==0:print('verified',len(gaps),flush=True)
 print('CERTIFIED',len(gaps),'exact word inequalities',len(gaps)*len(valid),'min gap >',min(gaps)*10**9//1,'/10^9',flush=True)
