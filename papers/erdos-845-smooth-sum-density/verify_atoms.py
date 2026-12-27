"""Exact replay for the two density atoms."""
from fractions import Fraction as F
from verify_populations import ceil_power

def finite_test(C,h,res,L,U):
    D=2**(2*h+6)
    coins=sorted((z,j) for j in range(h) for i in range(-2*h-6,2)
                 if L<=(z:=F(2)**i*3**j)<=C*U)
    assert F(2)**(-2*h-7)*3**(h-1)<L and F(2)**2>C*U
    walls=sorted({L,U}|{w for v,j in coins for w in (v,v/C) if L<w<U})
    grid=sorted(walls[1:-1]+[(x+y)/2 for x,y in zip(walls,walls[1:])])
    hits=[]
    for a in grid:
      for closed in [False,True]:
       boxes=[{0} for _ in range(h)]
       for z,j in coins:
           if a<=z and (z<C*a or closed and z==C*a):
               w=z*D
               assert w.denominator==1
               boxes[j] |= {v+int(w) for v in boxes[j]}
       curr={0}
       lo=hi=0
       prev=ceil_power(a,2)
       alive=True
       for j,B in enumerate(boxes):
          p=3**j
          curr={s+b for s in curr for b in B if (s+b-res*D)%(3*p)==0}
          if alive:
            s=ceil_power(a/p,2);g=int(s*D)*p
            assert B=={k*g for k in range(len(B))}
            assert (res*D-lo)%p==0 and len(B)>=prev/s
            off=(int((res*D-lo)//p)*pow(int(s*D),-1,3))%3
            hi+=(len(B)-1)*g
            lo+=off*g
            hi-=((hi-lo)//g)%3*g
            alive=hi>=lo
            if alive:
               assert curr==set(range(lo,hi+1,3*g))
            else:
               assert not curr
            prev=s
       assert alive==bool(curr)
       if curr:
          assert closed
          hits.append(a)
    return grid,hits

def locked(C,x,h,res):
    D=2**(2*h+6)
    prev=ceil_power(x,2)
    vals={0}
    for j in range(h):
        s=ceil_power(x/3**j,2)
        w=int(s*3**j*D)
        wh=w;box={0}
        while wh<=C*x*D:
            box|={v+wh for v in box}
            wh*=2
        vals={u+b for u in vals for b in box if (u+b-res*D)%3**(j+1)==0}
        assert vals
        ratio=prev/s
        prev=s
    assert ratio==2 and len(vals)>=4
    return len(vals)

def main():
    L=F(81,256)
    for C,h,R,x,H,T,a,b,hits,deficit in [
        (F(59049,16384),14,859430,F(27,64),19,5642399,F(52,100),F(54,100),[F(3,8),F(27,64)],100),
        (F(31381059609,8589934592),24,109736517197,F(3,8),29,674595590159,F(53,100),F(54,100),[F(3,8)],200),
    ]:
       U=2/C
       grid,closure=finite_test(C,h,R,L,U)
       assert closure==hits
       assert T%3**h==R
       N=locked(C,x,H,T)
       assert max(L*(C-2),x)<a<b<min(U,x*(C-2))
       assert (b-a)/(2*b)>F(1,deficit)
       print(C,len(grid),closure,H,T,N,(a,b),deficit,flush=True)

if __name__=='__main__':
    main()

