// Bounded integer comparisons use exact safe-integer arithmetic (all operands far below 2^53). No simulation of SIC existence.

function factor(n){let a=[];for(let p=2;p*p<=n;p++)if(n%p===0){let e=0,x=1;while(n%p===0){n/=p;e++;x*=p}a.push({p,e,x})}if(n>1)a.push({p:n,e:1,x:n});return a}
function active(a,q){return a.p===q||(a.p*a.p-1)%q===0}
function cyclic(a,q){return a.p!==q||a.e===1}
function semimax(x,q){let r=x%q;if(r===1)return (x+q-1)/q;if(r===q-1)return (x+1)/q;throw Error('inactive semisimple')}
function pureLocal(f,d,q,mode){let a=f.x;if(!active(f,q))return true;if(f.p===q){if(mode==='refined'){if(q>=5||f.e===1)return true;return d+1>(a/3+1)*(a+d/a)}return d+1>2*(a/q)*(a+d/a)}return d+1>semimax(a,q)*(a+d/a)}
function pairMax(a,b,q){if(a.p===q)return a.x/q*(b.x+1);if(b.p===q)return b.x/q*(a.x+1);return semimax(a.x*b.x,q)}
function qRank(f,d,q,mode){let s=f.length,idx=f.map((x,i)=>active(x,q)?i:-1).filter(i=>i>=0);if(idx.length===0)return 0;
// prior R233: local support only, characteristic local order q absent p>=5 or inject reduction for q=3, hence cyclic. Other factors cyclic.
if(idx.length===1&&mode==='refined')return pureLocal(f[idx[0]],d,q,mode)?0:1;
let best=Infinity;
for(let mask=0;mask<1<<s;mask++){let omit=f.map((_,i)=>i).filter(i=>mask>>i&1),keep=f.map((_,i)=>i).filter(i=>!(mask>>i&1)&&active(f[i],q));
if(keep.some(i=>!cyclic(f[i],q)))continue;
let A=omit.filter(i=>active(f[i],q));if(A.some(i=>!pureLocal(f[i],d,q,mode)))continue;
if(A.length>2)continue; // only singleton/two-local lemma
if(A.length===2){let [i,j]=A,p=f[i].x*f[j].x;if(!(d+1>pairMax(f[i],f[j],q)*(p+d/p)))continue}
best=Math.min(best,keep.length)
}
// If q characteristic primary 3 (e>=2) is exceptional pure-local, R233 rank kernel at most one upon projection to remaining cyclic groups; otherwise pure local already omitted above.
if(mode==='refined'){let c=f.findIndex(a=>a.p===3&&a.e>=2);if(q===3&&c>=0)best=Math.min(best,idx.filter(i=>i!==c).length+1)}
return best
}
function qs(f){let S=new Set();for(let a of f)for(let b of factor(a.p*(a.p*a.p-1)))if(b.p>2)S.add(b.p);return [...S]}
let counts={old3:0,new3:0,old4:0,new4:0,total3:0,total4:0}, fail3=[], fail4=[];
for(let d=2;d<=2000;d++){let f=factor(d);if(d<=1000&&f.length===3){counts.total3++;let old=qs(f).every(q=>qRank(f,d,q,'raw')<=1),good=qs(f).every(q=>qRank(f,d,q,'refined')<=1);counts.old3+=old;counts.new3+=good;if(!good)fail3.push([d,qs(f).filter(q=>qRank(f,d,q,'refined')>1)])}
if(f.length===4){counts.total4++;let old=qRank(f,d,3,'raw')<=2,good=qRank(f,d,3,'refined')<=2;counts.old4+=old;counts.new4+=good;if(!good)fail4.push(d)}}
if(counts.old3!==190||counts.new3!==200||counts.old4!==80||counts.new4!==80||counts.total3!==275||counts.total4!==81)throw Error('classification');
if(fail3.some(([d,qs])=>qs.length!==1||qs[0]!==3)||fail4.length!==1||fail4[0]!==1890)throw Error('uncertified');
console.log(JSON.stringify({counts,fail3,fail4}));


function assert(b,msg){if(!b)throw Error(msg)}
function bal(n,q,j){let base=Math.round(n/q),e=n-base*q;
return Array.from({length:q},(_,i)=>base+(i===j?e:0))}
function maxconv(a,b){let q=a.length,M=0;for(let c=0;c<q;c++){let z=0;for(let i=0;i<q;i++)z+=a[i]*b[(c-i+q)%q];M=Math.max(M,z)}return M}
let checks={balanced:0,mixed:0,majorization:0,family1:0,family2:0};
for(let q of [3,5,7,11,13,17,19,23,29,31]){
 for(let i=1;i<=8;i++)for(let j=1;j<=8;j++)for(let ei of [-1,1])for(let ej of [-1,1]){
 let a=i*q+ei,b=j*q+ej;
 for(let u=0;u<q;u++)for(let v of [0,1,q-1]){
 assert(maxconv(bal(a,q,u),bal(b,q,v))===semimax(a*b,q),'balanced convolution');checks.balanced++}}
 for(let k of [1,q,q*q])for(let i=1;i<=10;i++)for(let ei of [-1,1]){
 let a=i*q+ei, max=k*(a+1);for(let c=1;c<q;c++){
 let t=Array(q).fill(0);for(let x=0;x<q;x++)t[c*x*x%q]+=k;for(let u=0;u<q;u++){
 assert(maxconv(bal(a,q,u),t)===max,'mixed convolution');checks.mixed++}}
 }
 for(let k of [1,2,q]){let t=Array((q-1)/2).fill(2*k).concat([k],Array((q-1)/2).fill(0));
 let prefix=t.map((_,i)=>t.slice(0,i+1).reduce((s,u)=>s+u,0));for(let n=0;n<60;n++){
 let m=Array(q).fill(0),left=q*k,j=0;while(left){let u=(n+j*j+j*13)%q;if(m[u]<2*k){m[u]++;left--}j++;if(j>10000)break; if(j===q*4){for(let u=0;u<q&&left;u++){let z=Math.min(2*k-m[u],left);m[u]+=z;left-=z}}}
 assert(!left,'composition');m.sort((a,b)=>b-a);assert(m.every((_,i)=>m.slice(0,i+1).reduce((s,u)=>s+u,0)<=prefix[i]),'majorization');checks.majorization++}}
}
let pp=[];for(let a=5;a<=70;a++){let f=factor(a);if(f.length===1&&f[0].p>=5)pp.push(a)}
for(let A of pp)for(let B of pp){if(A>=B||factor(A)[0].p===factor(B)[0].p)continue;let d=2*A*B,f=factor(d);assert(qs(f).every(q=>qRank(f,d,q,'refined')<=1),'family1');checks.family1++}
for(let a=1;a<=5;a++)for(let e=1;e<=4;e++)for(let y of pp){let x=2**a,z=3**e;if((2*x-1)*y<z*x*(x+1))continue;let d=x*z*y,f=factor(d);assert(qs(f).every(q=>qRank(f,d,q,'refined')<=1),'family2');checks.family2++}
console.log(JSON.stringify(checks));

