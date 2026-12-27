// Independently audited R234 exact replay, run as node verify_r234.js
// No floating point approximation: all arithmetic on exact safe integers.
const result=(()=>{
const mod=(x,n)=>((x%n)+n)%n,gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),roots=n=>Array.from({length:n},(_,a)=>a).filter(a=>mod(a*a,n)==1);let checks=0,candidates=0,types={},inv=0,normal=0,sc=0,centred=0,uncentred=0,terms=0;
for(let n of [2,4,8,16,32,64,128])for(let l of roots(n)){const h=n/2;
for(let b1=0;b1<n;b1++)for(let b2=0;b2<n;b2++){checks++;let f=x=>mod(l*x+b1,n),t=x=>mod(h*x*x+2*b2*l*x,2*n),c=t(0)+t(f(0)),ok=true;
for(let x=0;x<n;x++)if(f(f(x))!==x||mod(t(x)+t(f(x))-c,2*n)!==0){ok=false;break}
let q1=mod((1+l)*b1,n),q2=mod((1+l)*b2+h*b1+h,n);if(ok!==(q1===0&&q2===0))throw Error('square mismatch '+[n,l,b1,b2]);if(!ok)continue;candidates++;
let [a,z]=n===2||l===n-1?[0,h]:l===1||l===1+h?[2,0]:[h,0];
for(let x=0;x<n;x++)if(f(mod(x+a,n))!==mod(f(x)+a,n)||mod(2*z*x+t(mod(x+a,n))-t(x)-2*z*f(x),2*n)!==n)throw Error('phase mismatch '+[n,l,b1,b2,a,z]);
types[n]=(types[n]||0)+1;
}}
for(let n of [2,4,8,16,32]){let h=n/2;for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let c=0;c<n;c++)for(let e=0;e<n;e++){
if(mod(a*e-b*c,n)!==1||mod(a*a+b*c,n)!==1||mod((a+e)*b,n)!==0||mod((a+e)*c,n)!==0||mod(e*e+b*c,n)!==1)continue;inv++;
if(b===0&&c===0&&a===e)continue;if(n!==2&&(a!==e||b%h||c%h||!roots(n).includes(a)))throw Error('classification '+[n,a,b,c,e]);normal++;
}}
for(let n=2;n<=28;n++)for(let l of roots(n)){let k=gcd(n,l-1),N=n/k;
for(let b1=0;b1<n;b1++)for(let b2=0;b2<n;b2++){if(mod((l+1)*b1,n)||mod((l+1)*b2,n))continue;sc++;
let cnt=0;for(let p1=0;p1<n;p1++)for(let p2=0;p2<n;p2++){let actual=mod(p1-b1,k)===0&&mod(p2-b2,k)===0,sol=[];
for(let x=0;x<n;x++)if(mod((l-1)*x+b1-p1,n)===0)sol.push(x);
let equal=sol.length>0&&sol.every(x=>mod((b2*l-p2)*(x-sol[0]),n)===0);
if(actual!==equal)throw Error('support '+[n,l,b1,b2,p1,p2]);
if(actual){if(sol.length!==k||mod((l+1)*p1,n)||mod((l+1)*p2,n))throw Error('support involution');cnt++}}
if(cnt!==N*N)throw Error('count');terms+=cnt;if(b1%k===0&&b2%k===0)centred++;else uncentred++;
}}
return {checks,candidates,types,inv,normal,sc,centred,uncentred,terms};
})();
console.log(JSON.stringify(result));
