import sympy as S
w=S.symbols("w")
def mat(basis):
 n=len(basis)-1
 tau={3:S.Integer(3),4:S.Integer(1),5:5-2*S.sqrt(5),6:S.Rational(1,3)}
 out=[]
 for q,f in basis:
  # binomial convolution using recurrence
  a=tau[q]
  r=[S.expand(sum(S.binomial(-S.Rational(1,2),k)*S.binomial(-S.Rational(1,2),j-k)*(-a)**(j-k)/2**j for k in range(j+1))) for j in range(n)]
  k=f//2
  e=[S.Integer(1)]
  for j in range(1,n):
   e.append(S.expand(k*sum(r[i]*e[j-i] for i in range(1,j+1))/j))
  out.append([r[s] if k==0 else 0 if s<k else S.expand(sum(r[i]*e[s-k-i] for i in range(s-k+1))/2) for s in range(n)])
 return S.Matrix(out).T
for qs,basis,expected in [
((3,4,6),[(3,0),(4,0),(6,0),(4,4),(3,6),(6,6),(4,8),(3,12),(4,12),(6,12)],S.Rational(175,3456)),
((3,4,5),[(3,0),(4,0),(5,0),(4,4),(3,6),(4,8),(5,10),(3,12),(4,12)],7*(S.sqrt(5)-2)/256)]:
 M=mat(basis)
 D=S.simplify(S.expand(M[:,1:].det(method="domain-ge")))
 print(qs,D)
 assert S.simplify(D-expected)==0
 print('PASS')
