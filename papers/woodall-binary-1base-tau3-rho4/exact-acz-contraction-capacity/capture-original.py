import importlib.util
def load(name, file):
 spec=importlib.util.spec_from_file_location(name,file); mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod);return mod
a=load("g2319","source-r19-quotient.py");b=load("g2462","source-r462.py")
from collections import defaultdict
import json
cert=[]
old=a.verify_exact_partition
def w(nL,nR,edges,packing,check_contracted_side=None):
 old(nL,nR,edges,packing,check_contracted_side)
 cert.append({'source':'G2-03 R19','n':nL+nR,'arcs':[(u,nL+v) for u,v in edges],'packs':[list(f) for f in packing]})
a.verify_exact_partition=w
a.main()
oldb=b.greedy_dijoin_pack
def wb(n,arcs,k,*args,**kwargs):
 p=oldb(n,arcs,k,*args,**kwargs)
 if p is not None:
  ix=defaultdict(list)
  for i,e in enumerate(arcs):ix[tuple(e)].append(i)
  packs=[[ix[tuple(e)].pop() for e in F] for F in p]
  cert.append({'source':'G2-05 R462','n':n,'arcs':[list(e[:2]) for e in arcs],'packs':packs})
 return p
b.greedy_dijoin_pack=wb
b.main()
open('quotient-certificates.json','w').write(json.dumps(cert,separators=(',',':'))+'\n')
print('certificates',len(cert))
