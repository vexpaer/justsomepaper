import ast, base64, json, zlib
import verify_round435 as v
p=19
cnt=0
for a in range(p):
 for b in range(p):
  c,d=-b,a-b
  for x in range(p):
   for y in range(p):
    left=10*x*x+x*(y+a)+10*a*b+b*y
    right=10*c*d+d*(x-c)+10*(x-c)**2+(x-c)*y
    assert (left-right)%p==0
    cnt+=1
assert cnt==19**4
payload=json.loads(zlib.decompress(base64.b64decode(v.PAYLOAD_B64)))
w=list(map(int,payload['t1_dual']['w_lb_int']))
assert len(w)==60 and sum(w)==10**12 and sum(i<0 for i in w)==18
coords=list(map(tuple,payload['t2_primal']['coords61']))
assert len(coords)==len(set(coords))==61 and all(0<=a<49 and 0<=b<49 for a,b in coords)
assert len({tuple(sorted(x)) for x in coords})==61
assert coords[0]==(0,0)
assert payload['v0_col_idx']==list(range(7))
assert len(payload['t2_primal']['M_ub_flat'])==49*50//2
assert len(payload['t2_primal']['B61_flat'])==61**2
t=ast.parse(open('verify_round435.py').read())
assert not any(isinstance(x,ast.Div) or isinstance(x,ast.Constant) and isinstance(x.value,float) for x in ast.walk(t))
print(f'{cnt} exact covariance exponent identities; signed dual 18 negative / 60; 61 unique symmetric coordinates; payload sizes and zero-float AST PASS')
