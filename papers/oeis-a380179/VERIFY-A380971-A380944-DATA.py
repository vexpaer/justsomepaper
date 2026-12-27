"""Independent exact extension of the existing sequences, not a submission."""
from math import comb
from functools import lru_cache
from pathlib import Path
import argparse

@lru_cache(None)
def b(n,k):
    if k==0:return 1
    if k<0 or n==0 or k>n.bit_count():return 0
    r=n//2
    s=b(r,k)+b(r,k-1)
    return s if n&1 else (r.bit_count()-k+1)*s

def row(n):
    p=[0]
    w=0
    for ch in bin(n)[2:]:
        if ch=='1':
            w+=1;p=[0]+p
        else:
            p=[0]+[j*p[j]+w*comb(w,j-1) for j in range(1,w+1)]
    return p

def row_independent(n):
    """Each zero creates a contribution propagated independently through later digits."""
    a=bin(n)[2:]
    p=[0]*(n.bit_count()+1)
    for i,ch in enumerate(a):
        if ch!='0':continue
        w=a[:i].count('1')
        for j in range(1,w+1):
            c=w*comb(w,j-1);d=j
            for bit in a[i+1:]:
                if bit=='1':d+=1
                else:c*=d
            p[d]+=c
    return p

def parse_bfile(path):
    lines=[l for l in Path(path).read_text().splitlines() if l.strip() and not l.lstrip().startswith('#')]
    entries=[tuple(map(int,l.split())) for l in lines]
    assert [i for i,_ in entries]==list(range(len(entries)))
    return entries

def text_data(values):
    return ''.join(f'{i} {v}\n' for i,v in enumerate(values))

def run(p944,p971,outdir,write):
    a=[];r=[];empty=0;coeff=0;matrix=0
    for n in range(10000):
        p=row(n); q=row_independent(n); assert p==q
        w=n.bit_count();assert len(p)==w+1
        assert all(x>=0 for x in p)
        assert (not any(p)) == (n==0 or n==(1<<w)-1)
        # Independent integer recurrence B versus the previously proven conjugation
        for k in range(w+1):
            v=comb(w,k)+sum((-1)**(w-i)*p[i]*comb(i-1,k-w-1+i) if 0<=k-w-1+i<=i-1 else 0 for i in range(1,w+1))
            assert b(n,k)==v,(n,k,b(n,k),v)
            matrix+=1
        val=b(n,w);assert val>0
        a.append(val);coeff+=w
        if n<2048:
            if any(p):r.extend(p[1:])
            else:empty+=1
    assert len(a)==10000 and len(r)==11198 and empty==12
    for p,values in [(p944,a),(p971,r)]:
        records=parse_bfile(p)
        assert len(records)<=len(values)
        assert all(values[i]==v for i,v in records)
        print(Path(p).name,'official prefix entries matched:',len(records))
    for name,values in [('A380944-DATA.txt',a),('A380971-DATA.txt',r)]:
        dst=outdir/name;data=text_data(values)
        if write:dst.write_text(data)
        else:assert dst.read_text()==data
        print(name,'rows:',len(values),'index range:',(0,len(values)-1),'last term:',values[-1])
    print('A380971 complete integer rows 0..2047; empty rows:',empty)
    print('Exact direct and per-zero row coefficient comparisons:',coeff)
    print('Exact independent B/conjugation coefficient comparisons:',matrix)
    print('PASS')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('b380944');p.add_argument('b380971');p.add_argument('--write',action='store_true')
    args=p.parse_args();run(args.b380944,args.b380971,Path(__file__).resolve().parent,args.write)
