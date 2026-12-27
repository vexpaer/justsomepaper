"""Strict definiteness of rational symmetric blocks with a rigorous rounding margin."""
from itertools import combinations_with_replacement

def strict_gram(entries, d):
 # Nearest-integer rounding of 2**p * G has entry error <= 1/2;
 # its spectral error is <= d/2.  Testing R - d I therefore
 # certifies strict positivity of the original rational block.
 height=max((abs(v.numerator).bit_length()-v.denominator.bit_length()
             for v in entries if v),default=0)
 for significant_bits in (96,160,256,512,1024,2048):
  shift=max(0,significant_bits-height)
  D=1<<shift
  S=[[0]*d for _ in range(d)]
  for (i,j),v in zip(combinations_with_replacement(range(d),2),entries,strict=True):
   z=round(v*D)-(d if i==j else 0)
   S[i][j]=S[j][i]=z
  prev=1
  for i in range(d):
   pivot=S[i][i]
   if pivot<=0:break
   for j in range(i+1,d):
    for k in range(j,d):
     raw=pivot*S[j][k]-S[i][j]*S[i][k]
     u,v=divmod(raw,prev)
     assert v==0
     S[j][k]=S[k][j]=u
   prev=pivot
  else:return True
 return False
