"""Verify an explicit upper bound for the closed endpoint's missing mass."""
from fractions import Fraction as F
from itertools import pairwise
from pathlib import Path
import argparse
import subprocess
import tempfile

D = F(2**21, 3**12)
PAD = F(1,1000)

def weights(H, A, B):
    """Exactly list row weights in [A,B] at ternary exponents < H."""
    p = 1
    for j in range(H):
        w = p*F(2)**(-2*H-8)
        while w < A:
            w *= 2
        while w <= B:
            yield w
            w *= 2
        p *= 3

def sample_phases(H, L, U):
    assert L < U and 0 < L
    walls = {L,U}
    for w in weights(H,L,D*U):
        if L < w < U:
            walls.add(w)
        if L < w/D < U:
            walls.add(w/D)
    walls = sorted(walls)
    return walls+[(x+y)/2 for x,y in pairwise(walls)]

def row_layout(x,H,strict=False):
    jstep=F(1)
    power=F(1)
    while power<x: power*=2
    while power/2>=x: power/=2
    signature=[]
    for j in range(H):
        prev=power
        while jstep*power/2>=x: power/=2
        assert x<=jstep*power<2*x
        r=int(prev/power)
        top=2*jstep*power
        Q=4 if (top<D*x if strict else top<=D*x) else 2
        signature.append((r,Q,power))
        jstep*=3
    return tuple(signature)

def specification(h,a,b):
    H=h+12
    layouts=sorted(set(row_layout(x,H) for x in sample_phases(H,b/(D-2),a)))
    return specification_layouts(layouts,H)

def specification_layouts(layouts,H):
    out=[f"{len(layouts)} {H}"]
    first=True
    for row in zip(*layouts):
        anchor=min(s for _,_,s in row)
        fac=1 if first else int(prev/anchor)
        out.append(" ".join(map(str,[fac]+[k for r,Q,s in row for k in (r,Q,int(s/anchor))])))
        prev=anchor
        first=False
    return "\n".join(out)+"\n"

if __name__=="__main__":
    par=argparse.ArgumentParser()
    par.add_argument("--deep",action="store_true")
    par.add_argument("--upper",action="store_true")
    par.add_argument("--bin",type=int)
    par.add_argument("--bins",type=int)
    args=par.parse_args()
    h,power,factor=(500,174,3) if args.deep else (133,55,1)
    if args.bins:
        bands=[(1+F(i,args.bins),1+F(i+1,args.bins)) for i in range(args.bins)]
    elif args.deep:
        edges=[F(1),F(9,8),F(5,4),F(3,2),F(7,4),F(2)]
        bands=list(pairwise(edges))
    else:
        bands=[(1+F(i,20),1+F(i+1,20)) for i in range(20)]
    indices=range(len(bands)) if args.bin is None else [args.bin]
    src=Path(__file__).with_name("endpoint_count.cpp")
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/"endpoint_count"
        subprocess.run(["c++","-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
        for i in indices:
            a,b=bands[i]
            a-=PAD
            b+=PAD
            cmd=[str(exe)]+(["upper"] if args.upper else [])
            proc=subprocess.run(cmd,input=specification(h,a,b),stdout=subprocess.PIPE,
                               text=True,check=True)
            n,miss,dead,distinct=map(int,proc.stdout.split())
            assert h==n
            # Exact comparisons; no claim all unresolved cylinders are missed.
            assert miss*10**power <factor*3**h, (i,h,miss)
            assert dead==0
            print(i,h,miss,dead,distinct,flush=True)
