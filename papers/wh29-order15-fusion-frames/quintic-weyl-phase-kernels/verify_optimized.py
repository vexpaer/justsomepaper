import json
from round404_original_verify import cheb_to_mono_int,sturm_roots_in_closed_m1_p1,poly_eval_sign
for r in json.load(open('opt.json')):
 L,b,c,cs=r['L'],r['b'],r['c'],r['coef']
 g=cheb_to_mono_int([b,L,c,-b,0,-c]);p=cheb_to_mono_int(cs)
 for sign in [-1,1]:
  q=[z+sign*(g[i] if i<len(g) else 0) for i,z in enumerate(p)]
  assert poly_eval_sign(q,-1)>0 and poly_eval_sign(q,1)>0
  assert sturm_roots_in_closed_m1_p1(q)==0
 print('exact strict majorant degree',len(cs)-1,'scale',L,'constant',cs[0])
