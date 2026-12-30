from math import gcd,isqrt
def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
n1=n2=n3=0
# Independently calculate the diagonal representative trace exponent at every nonzero lambda and every a,b for small primes.
for p in (5,13,17,29,37,41,73,97):
 for mu in range(2,p-1):
  c=-(mu+1)*pow(2*(mu-1),-1,p)%p
  # The unique fixed computational index of W_mu D^dagger is checked by enumeration.
  kmap={a:[k for k in range(p) if mu*(k-a)%p==k] for a in range(p)}
  assert all(len(L)==1 for L in kmap.values())
  for a,ks in kmap.items():
   for b in range(p):
    k=ks[0];e=(pow(2,-1,p)*a*b-b*k)%p
    assert e==c*a*b%p;n1+=1
# Check arithmetic collapse by directly enumerating all possible axis sums N0 bounded by 2(p-1)
# and imposing congruence, not by using manuscript's closed formula.
for p in range(17,3000,8):
 if not prime(p):continue
 R=2
 while (p-1)%(1<<(R+1))==0:R+=1
 for case in (1,2):
  M=p-2 if case==1 else p+2
  for S in range(3,isqrt(M)+1,2):
   if M%S:continue
   T=M//S
   if gcd(S,T)!=1 or S==T:continue
   for sig in (-1,1):
    h=S+T if case==1 else T-S
    m=p-1 if case==1 else p+1
    Sp=sig*p*h-m
    for r in range(3,R+1):
     n=2**r
     cand=[]
     for N0 in range(-2*(p-1),2*(p-1)+1,n):
      if (Sp-N0)%(n*(p-1))==0:cand.append(N0)
     # endpoints divisible by n for r<=v2(p-1)
     expected=[-(p-1)+sig*h] if case==1 and sig*h%n==0 else ([p-1+sig*h-2] if case==2 and (sig*h-2)%n==0 else [])
     assert cand==expected,(p,S,T,sig,r,cand,expected)
     for N0 in cand:
      bar=(Sp-N0)//(p-1)
      t=(m+N0-bar)//(2*p)
      assert (m+N0-bar)==2*p*t and t==(0 if case==1 else 1)
     n2+=1
# Independently check defect quantization by enumerating all admissible even n_S,n_T for small split pairs.
for S in range(3,40,2):
 for T in range(S+2,70,2):
  if gcd(S,T)!=1:continue
  m=S*T-1;q=m-1
  got=set()
  for nS in range(0,min(m,S*S-1)+1,2):
   for nT in range(0,min(m-nS,T*T-1)+1,2):
    if T*(m+S*S-1-2*nS)==S*(m+T*T-1-2*nT):got.add((nS,nT))
  want={(L*S-1,L*T-1) for L in range(1,S+1,2) if L*(S+T)-2<=m}
  assert got==want,(S,T)
  if S==3:assert got=={(2,T-1)}
  n3+=1
print(f'PASS {n1} independent diagonal trace exponents; {n2} exact axis-congruence cases; {n3} even axis-count enumerations')
