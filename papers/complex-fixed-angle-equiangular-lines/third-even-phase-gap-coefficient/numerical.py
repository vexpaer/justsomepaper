import scipy.integrate as I,numpy as np,math
tau=math.tanh(1);sech=1-tau*tau
def a(t):return math.cosh(1-2*t)/math.cosh(1)
def b(t):return -math.sinh(1-2*t)/math.cosh(1)
def vars(t,u):
 A=a(t);B=b(t);E=a(u);F=b(u);X=A+F;Y=B-E;K0=A*X-E*Y;K1=A*Y-E*X
 return A,B,E,F,X,Y,K0,K1
def tri(f):return I.dblquad(lambda u,t:f(t,u),0,1,lambda t:t,lambda t:1,epsabs=1e-10,epsrel=1e-10)[0]
def row(f,t):return I.quad(lambda u:f(t,u),t,1,epsabs=1e-10)[0]+I.quad(lambda u:f(u,t),0,t,epsabs=1e-10)[0]
I2=tri(lambda t,u:vars(t,u)[4]**2+vars(t,u)[5]**2)
def C(t,u):
 A,B,E,F,X,Y,K0,K1=vars(t,u)
 return X*X+Y*Y-2*I2,2*X*Y
def g(t):return row(lambda t,u:C(t,u)[0],t)
h4=2*tri(lambda t,u:C(t,u)[0]**2+C(t,u)[1]**2)-I.quad(lambda t:g(t)**2,0,1)[0]
norm=-32*tau*I2
def ell(t,u):
 A,B,E,F,X,Y,K0,K1=vars(t,u);C0,C1=C(t,u)
 return 2*C0-g(t)-g(u)+4*K0,2*C1+4*K1
ebar=2*tri(lambda t,u:ell(t,u)[0])
def k(t):return row(lambda t,u:ell(t,u)[0],t)
def m(t):
 return (I.quad(lambda u:ell(t,u)[1],t,1)[0]-I.quad(lambda u:ell(u,t)[1],0,t)[0])/2
Lcorr=.5*tri(lambda t,u:(ell(t,u)[0]-ebar)**2+ell(t,u)[1]**2)+.5*I.quad(lambda t:(k(t)-ebar)**2,0,1)[0]-2*I.quad(lambda t:m(t)**2,0,1)[0]
qdd=-.75+tau/4+tau**3/2+3*tau*tau/4;J=(tau-sech)/2
quad=(8/3)*sech-24*tau-16*J+48*tau*tau+16*qdd
lp=-I.quad(lambda t:-a(t)*((1+b(t))**2+(-tau-a(t))**2)+2*(1+b(t))*(-tau-a(t)),0,1)[0]
def cubic_integrand(t,u):
 A,B,E,F,X,Y,K0,K1=vars(t,u)
 return 16*(tau*(X*X+Y*Y)+(B-F)*X*Y+K0*(6*tau-A-E)+K1*(B-F))
cubic=-8*lp+tri(cubic_integrand)
h2=quad+cubic+h4+norm-Lcorr
coef=h2/2+20*tau-8*sech
print('I2',I2,'quad',quad,'cubic',cubic,'quartic',h4,'normalization',norm,'projection',-Lcorr,'h2',h2,'coef',coef)
