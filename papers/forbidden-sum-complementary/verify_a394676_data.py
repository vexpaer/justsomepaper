"""Reproduce original-index A394676 data using independent exact constructions.

Pass the public b-file as the optional argument to compare published terms.
No new conjecture, proof, or submission is asserted.
"""
from bisect import bisect_right
from collections import deque
from pathlib import Path
import sys

N = 10_000

def greedy(n, m=4):
    a, forbidden = [], set()
    x = 0
    tail = deque(maxlen=m)
    for _ in range(n):
        x += 1
        while x in forbidden:
            x += 1
        a.append(x)
        tail.append(x)
        if len(tail) == m:
            forbidden.add(sum(tail))
    return a

def rank_select(n, m=4):
    a, b = [], []
    for k in range(1, n+1):
        lo, hi = k, k+len(b)
        while lo < hi:
            mid = (lo+hi)//2
            if mid-bisect_right(b, mid) < k:
                lo = mid+1
            else:
                hi = mid
        assert lo-bisect_right(b, lo) == k
        a.append(lo)
        if k >= m:
            s = sum(a[k-m:k])
            assert s > lo and (not b or s > b[-1])
            b.append(s)
    return a, b

def audit():
    a = greedy(N)
    alt, b = rank_select(N)
    assert a == alt
    assert set(a).isdisjoint(b)
    assert sorted(a + [s for s in b if s <= a[-1]]) == list(range(1,a[-1]+1))
    for k,x in enumerate(a,1):
        assert 0 <= (5*k-1)//4-x <= 2
    blocks = []
    s = None
    for k,x in enumerate(a,1):
        if x == (5*k-1)//4:
            if s is None: s = k
        elif s is not None:
            if k-s >= 4: blocks.append((s,k-1))
            s = None
    expected=[(1,4),(22,40),(358,616),(5734,9832)]
    assert blocks == expected, blocks
    data = Path(__file__).with_name("a394676_data.txt")
    output = ''.join(f"{k} {v}\n" for k,v in enumerate(a,1))
    if data.exists():
        assert data.read_text() == output
    else:
        data.write_text(output)
    if len(sys.argv)>1:
        official = [(int(p[0]),int(p[1])) for line in Path(sys.argv[1]).read_text().splitlines()
                    if len(p:=line.split())==2 and all(x.isdigit() for x in p)]
        assert official and all(a[k-1] == v for k,v in official if 1<=k<=N)
        assert all(1<=k<=N for k,v in official)
        print("Official terms matched:",len(official))
    print("Terms:",len(a),"Complement partition through:",a[-1],"Complete long runs:",blocks)

if __name__ == "__main__":
    audit()
