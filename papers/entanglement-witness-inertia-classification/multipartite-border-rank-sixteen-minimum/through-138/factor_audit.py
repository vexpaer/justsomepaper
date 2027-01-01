from ledger import low, cl, lru_cache
@lru_cache(None)
def D(k,m,d):
 if k==0:return 0
 if m==1:return 1
 return min(low(k,m,v,1) for v in range(cl(m),min(d,m-1)+1))
bad=[];cnt=0
for s in range(1,6):
 for f in range(2,2**s+1):
  for h in range(1,min(2**(8-s),106//f)+1):
   for x in range(13):
    for y in range(13-x):
     z=12-x-y
     for a in range(4):
      cnt+=1
      if D(x,f,s)+z+a<=f-2 and D(y,h,8-s)+z+3-a<=h-1:
       bad.append((s,f,h,x,y,z,a,D(x,f,s),D(y,h,8-s)))
assert cnt==246428 and not bad
print('factor test',cnt,'survivors',len(bad), 'rank12 deletion',low(12,106,8,16))
assert low(12,106,8,16)>=101 and low(13,106,8,16)>=106
