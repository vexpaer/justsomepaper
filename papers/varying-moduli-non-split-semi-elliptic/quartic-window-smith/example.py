from verify import *
from collections import Counter
X,Z=axes(4,5,2,2);Y=X*Z
T=Matrix.diag(Y*X**4,Y*Z**4)
a=Counter(smith(window(X,Z)));b=Counter([1]*80+smith(T))
assert a==Counter({1:81,2:25,4:13,8:1}) and b==Counter({1:80,2:27,4:12,8:1})
print('120x120 full Smith quartic example:',a,b)
