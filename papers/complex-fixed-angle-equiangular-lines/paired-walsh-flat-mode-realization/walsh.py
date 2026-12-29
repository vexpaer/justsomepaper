"""Exact integer verification of the paired Walsh identities and component squares."""
import itertools,random
import numpy as np
PRIM={2:0b111,3:0b1011,4:0b10011,5:0b100101}
def mul(x,y,m):
 z=0
 while y:
  if y&1:z^=x
  y>>=1;x<<=1
  if x&(1<<m):x^=PRIM[m]
 return z
def apply(a,M,m):
 mask=(1<<m)-1; x,y=a&mask,a>>m
 s,t=M
 return (mul(s,x,m)^mul(t,y,m)) | (mul(s,y,m)<<m)
def signs(m,M):
 L=1<<(2*m)
 return np.array([[(-1)**((a&apply(b,M,m)).bit_count()%2) for b in range(L)] for a in range(L)],dtype=np.int64)
def rank(m,M):
 images={apply(b,M,m) for b in range(1<<(2*m))}
 return len(images).bit_length()-1
