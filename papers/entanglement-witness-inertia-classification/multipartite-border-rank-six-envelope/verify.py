# Independent exact integer checks for the finite entropy cutoffs and induction constants.
for m, b7, b8, b9 in [(64,27,24,21),(65,27,24,21),(66,28,24,22),(67,29,25,22),(68,29,25,22),(69,30,26,23),(70,30,26,23)]:
    for v,b in [(7,b7),(8,b8),(9,b9)]:
        # b=floor(m*log2(m)/(2*v)), no floating logs
        assert 2**(2*v*b)<=m**m<2**(2*v*(b+1))
    assert b9<=m-42
    if m>=66: assert b8<=m-42
assert 134**8<2*128**8
# d=7 extra 7, monotonic doubling over (d+1) proves all d.
assert 7*2**6>=6*8*8
for d in range(7,1007):
    assert 7*2**(d-1)>=6*8*(d+1)
    assert (2**d+6)**8<2*(2**d)**8
for d in range(6,1006):
    q=2**d-6*(d+1)
    assert q>0
    assert 2**(d+1)-6*(d+2)>q
    for s in range(6):
        r=6*(d+1)+s
        assert q+r==2**d+s
print('PASS exact entropy cutoffs, induction inequalities and 6000 plateau identities')
