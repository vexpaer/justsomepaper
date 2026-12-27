"""Regenerate and independently check all exact trees. Run from this directory.
Needs Python 3 standard library and a C++17 compiler. Only exact integer
inequalities are proof-relevant; branching scores are used for search order.
"""
from exact_system import cases,system
from check import check
import pathlib,tempfile,subprocess,argparse
p=argparse.ArgumentParser();p.add_argument('names',nargs='*');a=p.parse_args()
chosen=[c for c in cases if not a.names or c[-1] in a.names]
with tempfile.TemporaryDirectory() as td:
    root=pathlib.Path(td);exe=root/'search';subprocess.run(['g++','-O3','-std=c++17','search.cpp','-o',str(exe)],check=True)
    total=[0,0,0]
    for c in chosen:
        keys,rows,g=system(*c);tree=root/'branch.tree'
        text=f'{len(keys)} {len(rows)}\n'+'\n'.join(' '.join(map(str,[b]+r)) for r,b in rows)+'\n'
        res=subprocess.run([str(exe),'10000000',str(tree)],input=text,text=True,capture_output=True,check=True)
        assert res.stdout.startswith('UNSAT'),(c[-1],res.stdout)
        n,m,b,l,k=check(c,tree);total[0]+=b;total[1]+=l;total[2]+=k
        print(c[-1],n,m,b,l,k,'PASS',flush=True)
    print('TOTAL',*total,flush=True)
