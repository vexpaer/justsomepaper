"""Exact replay of the finite examples (no external packages)."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

def grid(ds):
    return list(product(*(range(d) for d in ds)))

def downset(S):
    SS=set(S)
    return all(tuple(x-1 if i==j else x for i,x in enumerate(s)) in SS
               for s in S for j,a in enumerate(s) if a)

def determinant(A):
    A=[list(map(F,r)) for r in A]
    ans=F(1)
    for j in range(len(A)):
        pivot=next((i for i in range(j,len(A)) if A[i][j]),None)
        if pivot is None: return F(0)
        if pivot!=j:
            A[j],A[pivot]=A[pivot],A[j]
            ans=-ans
        p=A[j][j]
        ans*=p
        for i in range(j+1,len(A)):
            a=A[i][j]/p
            for l in range(j+1,len(A)): A[i][l]-=a*A[j][l]
            A[i][j]=0
    return ans

def H(S,ds,w):
    D=prod(ds)
    return [[F(w[0],D)+sum(F(w[i+1]*int(x[i]==y[i]),D//d)
                          for i,d in enumerate(ds)) for y in S] for x in S]

def pd_check(A,c):
    return [determinant([[c*int(i==j)-A[i][j] for j in range(n)]
                         for i in range(n)]) for n in range(1,len(A)+1)]

def moments(a,d,x,y,z):
    N=x*x+3*y*y+z*z
    return F((x+z)**2+3*y*y,a*N),F((x+3*y)**2+z*z,d*N),F((x+3*y+z)**2,a*d*N)

def check_examples():
    checked=0
    # w ordering in the general matrix is (b,p,q).
    for ds,w,c,expected in [((4,4),(2,1,1),F(1867,1000),5),
                            ((2,4),(1,1,1),F(4411,2000),2)]:
        all_shapes=[S for S in combinations(grid(ds),5) if downset(S)]
        assert len(all_shapes)==expected
        for S in all_shapes:
            assert all(x>0 for x in pd_check(H(S,ds,w),c));checked+=5
        # Independently verify the bound on every diagonal support, not only Ferrers.
        for S in combinations(grid(ds),5):
            assert all(x>0 for x in pd_check(H(S,ds,w),c));checked+=5
        print('all supports and Ferrers shapes:',ds,len(all_shapes),'PASS')
    S=[(i,j) for i,n in enumerate((3,2)) for j in range(n)]
    assert pd_check(H(S,(4,4),(2,1,1)),F(7,4))==list(map(F,['9/8','9/8','27/32','81/128','105/2048']))
    checked+=5
    # Verify the full characteristic polynomials using 6 distinct exact evaluations.
    for parts,expected in [((4,1),lambda l:(l-F(1,4))**2*(l-F(5,8))*(l*l-2*l+F(1,4))),
                           ((3,2),lambda l:l*(l-F(1,2))*(l**3-F(21,8)*l*l+F(27,16)*l-F(1,4))),
                           ((3,1,1),lambda l:(l-F(7,4))*(l-F(3,4))*(l-F(1,4))**2*(l-F(1,8)))]:
        S=[(i,j) for i,n in enumerate(parts) for j in range(n)]
        A=H(S,(4,4),(2,1,1))
        for l in map(F,range(6)):
            assert determinant([[l*int(i==j)-A[i][j] for j in range(5)] for i in range(5)])==expected(l)
            checked+=1
    assert F(867,1000)**2>F(3,4);checked+=1
    for a,d,q,p,triples in [(4,4,F(13,40),F(187,200),[(6,5,3),(1,1,1),(13,13,8)]),
                            (2,4,F(407,600),F(91,100),[(14,10,7),(1,1,1),(19,19,14)])]:
        target=(q,p,q*p)
        for pair,xyz in zip([(0,1),(0,2),(1,2)],triples):
            m=moments(a,d,*xyz)
            assert all(m[i]>=target[i] for i in pair)
            checked+=2
        assert 4<a*d*q*p<5;checked+=1
    assert F(13,40)+F(187,200)+2*F(2431,8000)>F(1867,1000)
    assert F(407,600)+F(91,100)+F(37037,60000)>F(4411,2000)
    checked+=2
    lo=list(map(F,['.51000','.6371','.96693','.96693']))
    hi=list(map(F,['.51001','.6372','.96695','.96695']))
    ql,qh=lo[0]*lo[1],hi[0]*hi[1]
    pl,ph=lo[2]*lo[3],hi[2]*hi[3]
    assert F('.3249')<=ql<=qh<=F(13,40)
    assert F('.9349')<=pl<=ph<=F(187,200)
    assert all(x>F(1,2) for x in lo)
    assert F('.3249')+F('.9349')+2*F('.3249')*F('.9349')==F(93364901,50000000)>F(1867,1000)
    assert 4<16*ql*pl<=16*qh*ph<5
    assert hi[0]*hi[2]==F(986308339,2000000000)<F(1,2)
    assert (hi[1]-F(1,2))**2+(hi[3]-F(1,2))**2==F(94746457,400000000)<F(1,4)
    assert F('.954')**2>F(91,100)
    assert (F(407,600)-F(1,2))**2+(F('.954')-F(1,2))**2<F(1,4)
    checked+=9
    # Independent exact finite test of selecting a tied downset via sorted additive scores.
    for ds in [(2,2),(2,3),(3,3),(2,2,2),(2,3,2)]:
        G=grid(ds)
        # Include tied values; enumerate monotone dual vectors with repetition.
        from itertools import combinations_with_replacement
        vectors=[list(combinations_with_replacement(range(3),d)) for d in ds]
        for vv in product(*vectors):
            scores={s:1+sum(vv[i][d-1-s[i]] for i,d in enumerate(ds)) for s in G}
            order=sorted(G,key=lambda s:(-scores[s],s))
            for k in range(1,len(G)+1):
                S=order[:k]
                assert downset(S)
                assert sum(scores[s]**2 for s in S)==sum(sorted((v*v for v in scores.values()),reverse=True)[:k])
                checked+=2
    print('exact rational/algebraic checks:',checked)
    print('ALL CHECKS PASSED')

if __name__=='__main__': check_examples()
