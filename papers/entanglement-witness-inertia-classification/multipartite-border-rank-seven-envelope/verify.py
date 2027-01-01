# Finite internal-edge upper bound for downward families.
# Split on any occupied vertex; base size a >= link size b >=1.
S=[0]*136
for m in range(2,len(S)):
    S[m]=max(S[m-b]+S[b]+b for b in range(1,m//2+1))
upper={68:[23],69:[23],70:[23,24],71:[23,24]}
necess={66:[22],67:[22],68:[22,23],69:[22,23],70:[22,23,24]}
for low,high,t0,T in [(65,71,23,upper),(64,70,22,necess)]:
    for m in range(low,high+1):
        ts=[t for t in range(t0,m//2+1) if S[m-t]+S[t]+t>=8*t]
        assert ts==T.get(m,[])
        for t in range(t0,m//2+1):
            assert S[m-t]+S[t]+t<9*t
        for t in ts:
            A=m-t
            # two missing link vertices impossible.
            assert 4*(m-2*t)<6*t
            vb=7 if m<3*t else 6
            p=A-42
            target=m-(15 if t0==23 else 14)
            if A+7+max(0,vb-p)<target:
                # The only exceptional A link partitions are in the companion census.
                assert (m,t,t0) in [(71,23,23),(70,22,22),(70,23,22)]
                assert A+7+max(0,vb-(A-43))>=target
for m in [71]:
    b=31
    assert 2**(14*b)<=m**m<2**(14*(b+1))
assert 135**8 < 2*128**8
for d in range(7,1007):
    assert 7*2**(d-1)>=56*(d+1)
    assert (2**d+7)**8<2*(2**d)**8
for d in range(6,1006):
    q=2**d-7*(d+1)
    assert q>0
    for s in range(7):
        assert 7*(d+1)+s+q==2**d+s
print('PASS finite incidence table, three exceptional cases, exact entropy cutoffs and 7000 plateau identities')
