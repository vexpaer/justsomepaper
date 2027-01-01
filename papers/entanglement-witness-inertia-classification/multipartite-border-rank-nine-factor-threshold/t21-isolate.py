exec(open('t20-census.py').read().split('D=sum')[0])
D=sum(1<<f for f in range(32) if f&3!=3)
# remaining B: 0,1 double; 2 is mate to isolated w=5; 3,4 singles; x=6, z=7
E=sum(1<<f for f in range(32) if f&3!=3 and not f&4)
allD=ideals(D);allE=ideals(E)
Blist=[b for b in allD if b.bit_count()==20]
Wlist=[w for w in allE if w.bit_count()==10]
Llist=[l for l in allD if l.bit_count()==11]
V=[sum(1<<f for f in range(32) if f>>i&1) for i in range(5)]
out=[]
for B in Blist:
 for W in Wlist:
  if W&B!=W:continue
  for L in Llist:
   if W&L!=W or L&B!=L:continue
   # I restrictions: no z,x coface; z link comprises B plus singleton w.
   # A0 = B + wW; A1 = L + wW; Z = B + w singleton.
   if any(sum((C&v).bit_count() for C in (B,W,L,W,B))<21 for v in V):continue
   out.append((B,W,L,W,B,1))
with open('t21-72.txt','w') as file:
 for row in out:file.write(' '.join(map(str,row))+'\n')
print("B",len(Blist),"W",len(Wlist),"L",len(Llist),"eligible",len(out))
