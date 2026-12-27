"""Exact integer comparisons for the sharp odd three-site bound."""
def sum_rad_ge(s, x, t, y):
    """Check s+sqrt(x) >= t+sqrt(y)."""
    if s < t:
        return not sum_rad_gt(t, y, s, x)
    if s == t: return x >= y
    r=s-t
    if y <= x+r*r:return True
    return (y-x-r*r)**2 <= 4*r*r*x
def sum_rad_gt(s, x, t, y):
    if s < t: return not sum_rad_ge(t,y,s,x)
    if s == t:return x > y
    r=s-t
    if y < x+r*r: return True
    return (y-x-r*r)**2 < 4*r*r*x
def main():
    count=0; sat=0
    for m in range(1,101):
        n=2*m+1; S=2*m*m+1; Y=3*(4*m*m-1)
        for a in range(1,m+1):
            for b in range(a,m+1):
                c=n-a-b
                if not b<=c<=m:continue
                if c*c>=a*a+a*b+b*b:
                    s,x=2*(a+b)**2,0
                else:
                    s,x=a*a+b*b+c*c,3*n*(n-2*a)*(n-2*b)*(n-2*c)
                assert sum_rad_ge(s,x,S,Y),(a,b,c)
                if not sum_rad_gt(s,x,S,Y):
                    assert (a,b,c)==(1,m,m)
                    sat+=1
                count+=1
    for m in range(1,7):
        # Squared comparison: (2m+1)+3(m-1)^2+2(m-1)sqrt(3(2m+1)) >= 4m²-1
        rhs=(4*m*m-1)-(2*m+1)-3*(m-1)**2
        assert rhs<=0 or 12*(m-1)**2*(2*m+1)>=rhs*rhs
    print(f"{count} exact triples, {sat} equality cases; endpoints verified.")
if __name__ == "__main__": main()
