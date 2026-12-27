"""Count distinct strict-exclusion cylinders sharing one closed lock."""
from verify_endpoint_count import D, F, row_layout, sample_phases, specification_layouts
from verify_deep_profile import R6
from verify_atoms import locked
from pathlib import Path
import argparse
import subprocess
import tempfile

def fixed_digits(layouts,R,prefix,upper):
    # With independent absolute (not relative) carries, compute which
    # normalized next digit keeps selecting R mod 3**(j+1).
    scale=max(s.denominator for row in layouts for _,_,s in row)
    A=[0]*len(layouts)
    N=[1]*len(layouts)
    p=1
    out=[]
    for j,row in enumerate(zip(*layouts)):
        if j==prefix: break
        anchor=(max if upper else min)(a for a,n in zip(A,N) if n)
        low_unit=int(min(s for _,_,s in row)*scale)
        v=anchor-R*scale if upper else R*scale-anchor
        assert v%p==0
        out.append(str((v//p)*pow(low_unit,-1,3)%3))
        for i,(r,Q,s) in enumerate(row):
            if not N[i]: continue
            unit=int(s*scale)
            A0=A[i]+(Q-1)*p*unit if upper else A[i]
            delta=A0-R*scale if upper else R*scale-A0
            assert delta%p==0
            k=(delta//p)*pow(unit,-1,3)%3
            N[i]=max(0,(r*(N[i]-1)+Q+2-k)//3)
            A[i]=A0-p*unit*k if upper else A0+p*unit*k
        p*=3
    return ''.join(out)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--upper",action="store_true")
    args=p.parse_args()
    a,b,aa,bb=map(F,[".54736",".55608",".547361",".556079"])
    x=F(3**26,2**43)
    assert a<aa<bb<b and x<aa<bb<(D-2)*x and (bb-aa)/aa>F(1,63)
    assert locked(D,x,35,R6%3**35)==4
    H=459
    layouts=sorted(set(row_layout(t,H,strict=True) for t in sample_phases(H,a/(D-2),b)))

    prefix=275
    path=fixed_digits(layouts,R6,prefix,args.upper)
    assert len(path)==prefix
    src=Path(__file__).with_name("endpoint_count.cpp")
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/"endpoint_count"
        subprocess.run(["c++","-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
        cmd=[str(exe),"upper" if args.upper else "lower",path,"dead"]
        out=subprocess.run(cmd,input=specification_layouts(layouts,H),
                           stdout=subprocess.PIPE,text=True,check=True)
    height,undischarged,dead,states=map(int,out.stdout.split())
    assert height==447 and dead==2**131
    print(height,prefix,undischarged,dead,states)

if __name__=="__main__":
    main()
