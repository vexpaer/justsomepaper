"""Exact small algebra needed for polynomial continuation of the LA lift."""
from verify_structural_tail import P,A,B,I,IX,inv,mul,cyc,V,make_local,local_checks
import numpy as np

def lift_local_checks():
 # All entries polynomials of degree at most six; exact grid gives identities.
 for y in range(10):
  g=1+y
  c=make_local(y)['A']
  u=[V(mul(inv(p),I),y)+V(mul(inv(p),B),y) for p in P]
  v=[3*sum(u)-2*u0 for u0 in u]
  L=[sum(s*np.array(x,dtype=object) for s,x in zip(v,b)) for b in c]
  assert np.array_equal(L[0],[[48*(2-y)**2*g]])
  assert np.array_equal(L[1],[[0]])
  assert np.array_equal(L[2],[[144*(2-y)*(2+3*y),0],[0,0]])
 print('Exact complementary-lift singleton contractions verified.',flush=True)

def lift_group_scale(sel,r,K,X):
 odd=[i for i in range(3) if sel.count(i)%2]
 assert all(e>=0 for row in X for e in row)
 if len(odd)!=1 or odd[0]==1:return
 for v,e in zip(K,X,strict=True):
  assert len({2*b+j for j,(a,b) in enumerate(zip(v,e)) if a and (r+j)%2==0})<=1

if __name__=='__main__':
 local_checks();lift_local_checks()
