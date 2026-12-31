import ast
from pathlib import Path
from round403_original_verify import cheb_to_mono_int,poly_eval_sign,sturm_roots_in_closed_m1_p1
for n in (24,32,48,64):
    L,b,c=ast.literal_eval(Path(f'coeff{n}.txt').read_text())
    assert len(c)==n+1
    pp=cheb_to_mono_int(c)
    for s in (-1,1):
        p=pp.copy()
        for i,t in enumerate([b,L+3*b,0,-4*b]):p[i]+=s*t
        assert poly_eval_sign(p,-1)>0 and poly_eval_sign(p,1)>0
        assert sturm_roots_in_closed_m1_p1(p)==0
    print('PASS exact Sturm',n,L,c[0])
