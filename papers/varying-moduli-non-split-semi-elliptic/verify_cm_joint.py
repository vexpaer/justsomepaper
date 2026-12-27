#!/usr/bin/env python3
"""Verify selected CM character and isogeny identities, not the rank theorem."""
import sympy as S
import mpmath as m
r,t,a,b,C,H=S.symbols('r t a b C H')
M=S.Matrix([[1,0,1],[-t,2*r,t],[1-t,2+2*r,1+2*r+t]])
assert S.expand(M.det()) == -4*(t-r*r)
u=S.symbols('u')
assert S.rem((a+b*u)**2,u*u-2*r*u+t,u)==a*a-b*b*t+(2*a*b+2*r*b*b)*u
m.mp.dps=65
cases=0
for tr in (-1,0,1,2):
 for n in range(1,10):
  if 4*n<=tr*tr: continue
  x=m.mpf(tr)/2
  y=m.sqrt(4*n-tr*tr)/2
  tau=m.mpc(x,y)
  q=m.exp(2*m.pi*1j*tau)
  qq=m.exp(m.pi*1j*tau)
  eta=m.pi**2/3*(1-24*m.fsum(j*q**j/(1-q**j) for j in range(1,140)))
  c=eta-m.pi/y
  def wp(z):
    a,b,d=(m.jtheta(1,m.pi*z,qq,k) for k in (0,1,2))
    return m.pi**2*((b/a)**2-d/a)-eta
  K=m.fsum(wp(j/tau) for j in range(1,n))
  assert abs(K-(tau*tau-n)*c)<m.mpf("1e-53"), (tr,n,K,c)
  for a,b in ((m.mpf(1)/2,0),(0,m.mpf(1)/2),(m.mpf(1)/2,m.mpf(1)/2),(m.mpf(1)/3,m.mpf(1)/5)):
   z=a+b*tau
   assert abs(eta*z*z/2-m.pi*1j*b*z-(z*z*c+abs(z)**2*m.pi/y)/2)<m.mpf("1e-57")
  cases+=1
print(f"PASS: 2 symbolic checks; {cases} CM isogeny sums and {4*cases} torsion exponent checks.")
