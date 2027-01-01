"""Independent numerical matrix diagnostic; rigorous certificates are interval verifier."""
import numpy as np
import verify_round418 as v
pi_lo,pi_hi=v.pi_bracket(v.D)
total=0
for p in (5,11,17,23):
    d=-3%p
    def mul(a,b): return ((a[0]*b[0]+d*a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0])%p)
    def seq(a):
        g=[(1,0)]
        for j in range(p): g.append(mul(g[-1],a))
        return g
    alpha=next((x,y) for x in range(p) for y in range(p) if (x*x-d*y*y)%p==1 and len(set(seq((x,y))))==p+1)
    x,y=alpha
    j,k=np.indices((p,p))
    phase=((p+1)//2*pow(y,-1,p)*(x*j*j-2*j*k+x*k*k))%p
    U=np.exp(2j*np.pi*phase/p)/np.sqrt(p)
    U*= -1/np.trace(U)
    powers=[np.eye(p,dtype=complex)]
    for h in range(p): powers.append(powers[-1]@U)
    assert max(abs(np.trace(A)+1) for A in powers[1:])<1e-10
    assert np.max(abs(powers[-1]@U-np.eye(p)))<1e-10
    P=[sum(np.exp(-2j*np.pi*m*h/(p+1))*A for h,A in enumerate(powers))/(p+1) for m in range(1,p+1)]
    lo,hi=v.build_aniso_single_table(p,pi_lo,pi_hi)
    # Determine common shell scaling from direct expectation for all phase labels.
    table=np.array([[lo[m][r]/v.D for r in range(p)] for m in range(1,p+1)])
    actual={}
    for a in range(p):
      for b in range(p):
        D=np.zeros((p,p),complex)
        for t in range(p):D[(t+b)%p,t]=np.exp(2j*np.pi*((a*t+(p+1)//2*a*b)%p)/p)
        z=np.array([np.trace(Q@D) for Q in P])
        assert max(abs(z.imag))<1e-10
        inds=np.where(np.max(abs(table-z.real[:,None]),axis=0)<1e-10)[0]
        assert len(inds)>=1,(p,a,b,z,table)
        actual[a,b]=int(inds[0])
        total+=1
    assert len(set(actual.values()))==p
    print(f'q={p}: all {p*p} Weyl expectations matched a common shell across every rank-one projector; trace twist checked.')
print(f'PASS: {total} independent displacement-vector checks.')
