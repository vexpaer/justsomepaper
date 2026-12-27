"""Exact independent verification. Python standard library only."""
from fractions import Fraction as F
from math import comb

q=17
nodes=(0,2,8,14,16)
w=[]
for a in nodes:
    v=F(1)
    for b in nodes:
        if b != a:
            v *= F(q-b,a-b)
    w.append(v)
assert w==[F(405,3584),-F(51,224),F(85,256),-F(255,224),F(6885,3584)]
r=[F(1)-sum(z*F(comb(j,t),comb(q,t)) for j,z in zip(nodes,w))
   for t in range(q+1)]
assert r[:5]==[0]*5 and all(x>0 for x in r[5:]) and r[q]==1
assert r[5:]==[F(27,2912),F(27,832),F(9063,128128),F(31671,256256),
               F(85,448),F(137,512),F(91,256),F(1619,3584),
               F(71,128),F(2375,3584),F(1387,1792),F(3179,3584),F(1)]
top=-sum(z for z in w if z<0)
assert top==F(153,112) and 1<top<2
B=top-1
assert B==F(41,112)
assert all(r[t]>B for t in range(12,q))
pairs=[(i,j)for i in range(6,12)for j in range(i,12)
       if i+j>=q and r[i]+r[j]<=B]
assert pairs==[(7,10),(8,9)]
profiles=0
tested=0
survivors=0
# Entire finite space after the pair obstruction, not a symmetric restriction.
for i,j in pairs:
    left=B-r[i]-r[j]
    assert left < min(r[7:q]) and left<w[0] and left<w[-1]/q
    for h5 in range(1+left//r[5]):
        for h6 in range(1+(left-h5*r[5])//r[6]):
            H=[0]*(q+1)
            H[i]=H[j]=H[q]=1
            H[5]=h5
            H[6]=h6
            profiles+=1
            for a1 in range(q+1):
                for a2 in range(comb(q,2)+1):
                    H[1]=a1
                    H[2]=a2-(q-1)*a1
                    H[3]=q-4-3*H[1]-2*H[2]+sum((t-4)*H[t]for t in range(5,q))
                    H[4]=-sum(H[t]for t in range(q+1)if t!=4)
                    A=[sum(comb(q-t,z-t)*H[t]for t in range(z+1))
                       for z in range(q+1)]
                    assert A[:3]==[0,a1,a2] and A[-2:]==[0,0]
                    tested+=1
                    if all(0<=a<=comb(q,z)for z,a in enumerate(A)):
                        survivors+=1
assert (profiles,tested,survivors)==(12,29592,0)
print('Exact interpolation and budget checks PASS')
print('Positive complementary support degree pairs:',pairs)
print('High-degree profiles:',profiles)
print('Complete integer layer vectors:',tested)
print('Survivors:',survivors)
