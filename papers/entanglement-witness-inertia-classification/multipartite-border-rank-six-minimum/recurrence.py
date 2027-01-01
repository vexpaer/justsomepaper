b=0;c=42;d=5
want={6:(31,43),7:(38,50),8:(45,57),10:(59,72),100:(971,1005),1000:(13590,13735),100000:(2088068,2099192)}
def g(m):return 1+(m-1).bit_length()
for k in range(1,100001):
    while (1<<(d+1)) <= k*(d+2):d+=1
    m=b+1
    while m-g(m)<=b:m+=1
    b=m-1
    if k>6:
        assert (1<<d)<=k*(d+1) and (1<<(d+1))>k*(d+2)
        m=c+1
        while m-max(g(m),d+2)<=c:m+=1
        c=m-1
    if k in want:
        assert (b+1,c+1)==want[k]
        print(k,b+1,c+1)
print('100,000 recurrence steps PASS')
