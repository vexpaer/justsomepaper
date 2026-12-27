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

function pureMore(f,d,q){if(pureLocal(f,d,q,'refined'))return true;if(q===3&&f.p===3&&f.e>=2){let a=f.x,t=a/3;return d+1>(t+1)*(t+d/a)}return false;}
function pairMore(a,b,d,q){let p=a.x*b.x,c=d/p;if(d+1>pairMax(a,b,q)*(p+c))return true;
let A=a.p===q?a:b.p===q?b:null;if(!A)return false;let B=A===a?b:a;
if(q!==3)return false;
if(A.e===1)return 3*(d+1)>pairMax(a,b,q)*(p+3*c);
let K=A.x*A.x/9;
let principal=K*(d+1)>pairMax(a,b,q)*(p+K*c);
let zauner=3*(d+1)>(A.x/3*B.x+1)*(p+3*c);
return principal&&zauner
}
function rankMore(f,d,q){let s=f.length,idx=f.map((x,i)=>active(x,q)?i:-1).filter(i=>i>=0);if(idx.length===0)return 0;if(idx.length===1)return pureMore(f[idx[0]],d,q)?0:1;let best=Infinity;
for(let mask=0;mask<1<<s;mask++){let omit=f.map((_,i)=>i).filter(i=>mask>>i&1),keep=f.map((_,i)=>i).filter(i=>!(mask>>i&1)&&active(f[i],q));
if(keep.some(i=>!cyclic(f[i],q)))continue;let A=omit.filter(i=>active(f[i],q));if(A.some(i=>!pureMore(f[i],d,q)))continue;if(A.length>2)continue;if(A.length===2&&!pairMore(f[A[0]],f[A[1]],d,q))continue;best=Math.min(best,keep.length)}
return Math.min(best,qRank(f,d,q,'refined'))}
let cert=[],newly=[],remaining=[],cert4=[];for(let d=2;d<=2000;d++){let f=factor(d);if(d<=1000&&f.length===3){let old=qs(f).every(q=>qRank(f,d,q,'refined')<=1),good=qs(f).every(q=>rankMore(f,d,q)<=1);if(good)cert.push(d);if(good&&!old)newly.push(d);if(!good)remaining.push(d)}if(f.length===4&&rankMore(f,d,3)<=2)cert4.push(d)}
if(cert.length!==240||newly.length!==40||remaining.length!==35||cert4.length!==81||!cert4.includes(1890))throw Error('census');
console.log(JSON.stringify({total:cert.length,newly,remaining,new4:cert4.length,contains1890:cert4.includes(1890)}));

function check(b,m){if(!b)throw Error(m)}
let subgroupChecks=0,principals=0,nonprincipals=0,families=0;
const mod=(x,n)=>((x%n)+n)%n;
for(let n=2;n<=13;n++)for(let t=0;t<80;t++){let gs=[[t%n,(t*t+1)%n],[(t*7+1)%n,(t*13+3)%n]],K=new Set;for(let a=0;a<n;a++)for(let b=0;b<n;b++)K.add(mod(a*gs[0][0]+b*gs[1][0],n)*n+mod(a*gs[0][1]+b*gs[1][1],n));let h=0;for(let x=0;x<n;x++)for(let y=0;y<n;y++)if(gs.every(([a,b])=>mod(x*b-y*a,n)==0))h++;check(h*K.size===n*n,'annihilator size');subgroupChecks++}
for(let e=2;e<=5;e++){let n=3**e;for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++){if(!a&&!b&&!c)continue;let d=mod(-a,3),rank=mod(a*d-b*c,3)==0?1:2;let fix=0;for(let x=0;x<n;x++)for(let y=0;y<n;y++)if(mod(a*x+b*y,3)==0&&mod(c*x+d*y,3)==0)fix++;check(fix===n*n/3**rank,'principal fixed labels');principals++}}
for(let n of [3,9,27,81])for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let c=0;c<n;c++){let d=mod(-1-a,n);if(mod(a*d-b*c,n)!=1||[a-1,b,c,d-1].every(x=>x%3===0))continue;check(mod((a-1)*(d-1)-b*c,n)===3%n,'trace -1 det');const unit=[a-1,b,c,d-1].some(x=>x%3!==0);check(unit,'unit pivot');if(n<=27){let fix=0;for(let x=0;x<n;x++)for(let y=0;y<n;y++)if(!mod((a-1)*x+b*y,n)&&!mod(c*x+(d-1)*y,n))fix++;check(fix===3,'nonprincipal fixed labels')}if(n>=9){let t=n/3;check((t+1)**2+t*t+(t-1)**2===(n*n+6)/3,'Parseval');}nonprincipals++}
for(let e=1;e<=4;e++)for(let b=2;b<52;b++)for(let c=b+1;c<120;c++){if(b%3===0||c%3===0)continue;let a=3**e,t=a/3,d=a*b*c;if(e===1||((2*t*b-1)*c>t*b*(t*b+1)-1)){check(t*(b+1)*(b+c)<d+1,'principal');if(e>=2){check((t+1)*(t+b*c)<d+1,'pure A');check((t*b+1)*(t*b+c)<d+1,'Zauner')}families++}}
console.log({subgroupChecks,principals,nonprincipals,families});

