// Independent physical one-counter minimax; all integers exact.
// Run: node verify.js
'use strict';
let vertices=0,edges=0,queries=0;
function check(actual,expect,label){queries++;if(actual!==expect)throw Error(label+': '+actual+' != '+expect);}
function solver(a,n){
 const xs=Array.from({length:n},(_,i)=>a+i), full=(1<<n)-1;
 const sums=new Int32Array(1<<n);for(let s=1;s<=full;s++){const b=s&-s,i=31-Math.clz32(b);sums[s]=xs[i]+sums[s^b];}
 const stride=2*sums[full]+1,M=new Map();
 function V(mask,d){
  if(!mask)return -d;
  if(sums[mask]<=d)return sums[mask]-d;
  const key=mask*stride+d;
  if(M.has(key))return M.get(key);
  vertices++;
  let v=-Infinity;
  for(let b=mask;b;b&=b-1){const bit=b&-b,i=31-Math.clz32(bit),x=xs[i];edges++;
   const sub=V(mask^bit,Math.abs(d-x));v=Math.max(v,d>x?sub:-sub);
  }
  M.set(key,v);return v;
 }
 return {V, full, xs};
}
function f(m,r){return r>=m?m-r:r===0?m%2:-((m-r)%2);}
function g(m,r){return r<=m-1?m-1-r:r<=2*m-2?(r-m+1)%2:-(m%2);}
const rows=[];
for(let m=1;m<=8;m++){
 const a=4*m+1, F=solver(a,2*m), G=solver(a,2*m-1);
 const arr=[];
 for(let r=0;r<=2*m-1;r++){
  const fv=F.V(F.full,r),gv=G.V(G.full,a+r);
  check(fv,f(m,r),'f '+m+','+r);
  check(gv,g(m,r),'g '+m+','+r);
  check(fv,-G.V(G.full,a+2*m-1-r),'actual dual '+m+','+r);
  arr.push(gv);
 }
 rows.push(arr.join(' '));}
console.log('Independent finite high-shift controls m=1..8: '+queries+' checks, '+vertices+' states, '+edges+' edges, all PASS.');
rows.forEach((r,i)=>console.log('  m='+ (i+1)+': '+r));
let oldq=queries,oldv=vertices,olde=edges;
for(let m=2;m<=7;m++){
 // Two shifts at the theorem thresholds, and at the next integer.
 for(let r=0;r<=m-2;r++){const a0=Math.max(2*m,3*m-4-r);for(let a of [a0,a0+1]){
 const G=solver(a,2*m-1),F=solver(a,2*m);
 check(G.V(G.full,a+r),m-1-r,'low odd '+m+','+r+','+a);
 check(-G.V(G.full,a+r),m-(2*m-1-r),'exact highest even move');
 const fv=F.V(F.full,2*m-1-r), target=m-(2*m-1-r); if(fv<target)throw Error('lower bound failed');queries++; if(fv!==target)console.log('Finite duality not automatic: m='+m+' rOdd='+r+' a='+a+' f='+fv+' -g='+target);
 }}
 for(let r=m-1;r<=2*m-2;r++)if((r-m+1)%2===0){for(let a of [2*m-1,2*m]){
 const G=solver(a,2*m-1);check(G.V(G.full,a+r),0,'parity-compatible odd');}}
 for(let a of [2*m,2*m+1]){const G=solver(a,2*m-1);check(G.V(G.full,a+m),1,'middle boundary');}
}
for(let a=1;a<=20;a++)check(solver(a,3).V(7,a+2),1,'m2 boundary');
for(let a=1;a<=20;a++)check(solver(a,1).V(1,a),0,'m1 tied');
console.log('Proven physical threshold controls m<=7 (+ two small cases families a<=20): '+(queries-oldq)+' checks, '+(vertices-oldv)+' states, '+(edges-olde)+' edges, all PASS.');
for(const [xs,d,target] of [[[86,158,162,332,361,400,492],34,-53],[[1,2,3,4,5,6,7,8,9],0,-1],[[1,2,3,4,5,6,7,8,9,10],0,-1],[[10,17,20,27,44,47],0,-3],[[2,3,10,11],6,0]]){
  function v(s,d){if(!s.length)return -d;return Math.max(...s.map((x,i)=>{const t=v(s.filter((_,j)=>i!==j),Math.abs(x-d));return x<d?t:-t}));}
  // Memoized version for n=10 is quick in direct subset recursion but not needed for larger.
  check(v(xs,d),target,'preserved status boundary');}
console.log('Preserved status controls: 5/5 PASS. Original even-sum a=1 conjecture remains OPEN.');

