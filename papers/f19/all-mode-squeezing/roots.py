import json, mpmath as mp
from scipy.special import roots_laguerre
mp.mp.dps=110
d={}
for n in range(8,41):
 r=[]
 for v in roots_laguerre(n)[0]:
  v=mp.mpf(float(v))/2
  root=mp.findroot(lambda x:mp.laguerre(n,0,2*x),(v*(1-mp.mpf('1e-7')),v*(1+mp.mpf('1e-7'))))
  r.append(str(int(mp.floor(root*10**70))))
 d[n]=r
json.dump(d,open('roots.json','w'),indent=2)
