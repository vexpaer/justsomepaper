"""Replay compact dyadic witnesses without an exact solution in the input.

The same strict arithmetic reconstruction used in the finite integer
cover is used with a constant baseline. Error from dyadic rounding
is included in the checked residual, not assumed to be negligible.
"""
import gzip,json,sys
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from portable_integer_strict_low import verify_point
from portable_interp_low import setting
from portable_chart_low import bench_poly,vanish
from portable_dlow import newton_i,interpolation,Root

def direct(path):
    data=json.loads(gzip.decompress(Path(path).read_bytes()))
    y=F(data['y'])
    assert 0<y<=F(2,3)
    lo,hi,A,W,B,S,D,detail=setting(dict(data,y='0'),data,detail=True)
    assert lo==0 and hi==y
    assert verify_point(y,lo,hi,A,W,B,S,D,detail),(path,y)
    print('Reconstructed strict direct point',2/y+1,flush=True)
if __name__=='__main__':
    B=bench_poly()
    for q in range(16):
        sel=tuple(i for j,i in enumerate((0,1,2,4))if q>>j&1)
        v=interpolation(lambda t:newton_i(3,sel,t),7)
        vanish(v[:,:,None],B)
    print('Exact polynomial annihilation of all sixteen low-site Newton probes',flush=True)
    for path in sys.argv[1:]:direct(path)
