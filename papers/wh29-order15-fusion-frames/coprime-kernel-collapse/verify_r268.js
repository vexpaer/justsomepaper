// Exact arithmetic replay, Node.js, no floating estimates.
const assert=require('node:assert/strict');
function fac(n){let r=[];for(let i=2;i*i<=n;i++){if(n%i)continue;let e=0;while(n%i===0){n/=i;e++}r.push([i,e])}if(n>1)r.push([n,1]);return r}
let allUnit=0,allHigher=0,nonMax=0,squarefree=0;
let count=0, unit=0, semi=0, twin=0, auto=0, bal=0, orderTests=0, higher=[];
for(let d=21;d<=5000;d+=2){
 let f=fac(d);if(f.length<2)continue;count++;
 let [p,e]=f.at(-1),D=p**e,E=d/D;
 let ok=0;
 for(let [r,a] of f){
  if(r<5||f.some(([t])=>t!==r&&(t%r===1||t%r===r-1)))continue;
  let L=r**a,J=d/L;
  for(let [t] of f)if(t!==r)assert.notEqual(t*(t*t-1)%r,0);
  if(a===1){assert((r-2)*(J-2)>3);allUnit++;ok++;if(r!==p)nonMax++}
  else if((r-2)*J>=2*L){assert(2*L*L<(r-2)*L*J+r);allHigher++}
 }
 if(f.every(x=>x[1]===1)&&ok===f.length)squarefree++;

 for(let [r,a] of f.slice(0,-1)){assert.notEqual(r*(r*r-1)%p,0);orderTests++;}
 if(e===1){assert((p-2)*(E-2)>3);unit++}
 else if((p-2)*E>=2*D){assert(2*D*D<(p-2)*D*E+p);higher.push(d)}
 if(f.length===2&&f.every(x=>x[1]===1)){
  semi++;const p=f[0][0],q=f[1][0];
  if(q===p+2){twin++;assert((q*q-1)%p!==0);}
  if((q*q-1)%p!==0)auto++;
  if(q>=p+2&&q<=2*p-2){bal++;assert((q*q-1)%p!==0)}
 }
}
assert.deepEqual([count,unit,higher.length,semi,twin,auto,bal],[1799,1738,9,979,6,557,87]);
assert.deepEqual(higher,[675,1225,1323,2025,2205,3267,3675,3969,4235]);
assert.deepEqual([allUnit,allHigher,nonMax,squarefree],[2744,74,1006,602]);
assert.equal(96,2*(7*7-1));assert.equal(12,4*3);
console.log({count,unit,higher,semi,twin,auto,bal,orderTests,allUnit,allHigher,nonMax,squarefree},'PASS');

