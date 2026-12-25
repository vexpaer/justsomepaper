/* Independent exact recurrence vs primitive sum-of-four-squares enumeration; Node.js. */
function verify(p,N,K) {
const mod=x=>(x%N+N)%N, root=Array.from({length:N},(_,x)=>x).find(x=>x*x%N===p%N), inv=Array.from({length:N},(_,x)=>x).find(x=>x*root%N===1);
let sq=Math.floor(Math.sqrt(p)), S=[];
for(let a=-sq;a<=sq;a++)if((a-1)%4===0)for(let b=-sq;b<=sq;b++)if(b%2===0)for(let c=-sq;c<=sq;c++)if(c%2===0)for(let d=-sq;d<=sq;d++)if(d%2===0&&a*a+b*b+c*c+d*d===p)S.push([a,b,c,d]);
if(S.length!==p+1)throw Error("degree");
const enc=(a,b,c,d)=>mod(a)+N*(mod(b)+N*(mod(c)+N*mod(d))), dec=x=>{const q=[];for(let i=0;i<4;i++){q.push(x%N);x=Math.floor(x/N)}return q};
const G=S.map(s=>s.map(x=>mod(x*inv))), M=(x,y)=>{const [a,b,c,d]=dec(x),[A,B,C,D]=y;return enc(a*A-b*B-c*C-d*D,a*B+b*A+c*D-d*C,a*C-b*D+c*A+d*B,a*D+b*C-c*B+d*A)};
const z=Array.from({length:N},(_,x)=>x).filter(x=>x*x%N===1);
let prev=new Map([[1,1]]), cur=new Map(), report=[], steps=0;
for(let k=1;k<=K;k++){
let next=new Map(); for(const [x,w] of (k===1?prev:cur)) for(const g of G){const u=M(x,g); next.set(u,(next.get(u)||0)+w);steps++}
if(k>=2){const c=k===2?p+1:p;for(const [x,w] of prev){let t=(next.get(x)||0)-c*w;if(t<0)throw Error("negative");if(t===0)next.delete(x);else next.set(x,t)}}
if(k>1)prev=cur;cur=next;
const target=p**k,rk=mod(root**k), hmax=Math.floor(Math.sqrt(target)/(2*N)), vals=new Map();
let two=new Map(); for(let j=-hmax;j<=hmax;j++)for(let l=-hmax;l<=hmax;l++){const h=j*j+l*l;if(h>hmax*hmax+2*hmax+1)continue;let ar=two.get(h)||[];ar.push([j,l]);two.set(h,ar)}
for(let a=-Math.floor(Math.sqrt(target));a<=Math.floor(Math.sqrt(target));a++)if((a-1)%4===0&&(target-a*a)%(4*N*N)===0){
let h=(target-a*a)/(4*N*N); for(let i=-Math.floor(Math.sqrt(h));i<=Math.floor(Math.sqrt(h));i++){
let ar=two.get(h-i*i)||[];for(const [j,l] of ar){if(a%p===0&&i%p===0&&j%p===0&&l%p===0)continue;const c=a%N;vals.set(mod(c),(vals.get(mod(c))||0)+1)}
}}
const got=z.map(x=>cur.get(x)||0), expected=z.map(x=>vals.get(mod(x*rk))||0);if(got.join()!==expected.join())throw Error(JSON.stringify({p,N,k,got,expected}));
if([...cur.values()].reduce((a,b)=>a+b,0)!==(p+1)*p**(k-1))throw Error("total");
report.push({k,got,states:cur.size});
}
return {p,N,K,root,center:z,report,steps}
}
for(const t of [[13,9,5],[37,21,4],[37,33,4],[61,39,4],[29,35,4],[37,231,4]]) console.log(JSON.stringify(verify(...t)));

