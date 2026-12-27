// Independent quotient enumeration and scaled integer path identities.
function perms(a){if(!a.length)return [[]];return a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j)).map(p=>[x,...p]))}
function partitions(m){let a=[];function walk(p,max){if(p.length===m){a.push(p);return}for(let x=0;x<=max+1;x++)if(p.at(-1)!==x)walk([...p,x],Math.max(max,x))}walk([0],0);return a}
function canon(p){let k=Math.max(...p)+1,es=p.slice(1).map((x,i)=>[p[i],x]),best=null;for(let q of perms(Array.from({length:k},(_,i)=>i))){let e=es.map(([x,y])=>[q[x],q[y]].sort().join("")).sort().join(",");if(best===null||e<best)best=e}return k+":"+best}
let coeff={};for(let p of partitions(5)){let ns=Array(Math.max(...p)+1).fill(0);p.forEach(x=>ns[x]++);let f=ns.reduce((x,y)=>x*(y===1?1:y===2?-1:y===3?2:-6),1),s=canon(p);coeff[s]=(coeff[s]??0)+f}
const expected={"2:01,01,01,01":-2,"3:01,01,01,02":2,"3:01,01,02,02":3,"3:01,01,02,12":3,"4:01,01,02,23":-2,"4:01,02,03,12":-2,"4:01,01,02,03":-1,"4:01,02,13,23":-1,"5:01,02,13,24":1};
if(Object.keys(coeff).length!==Object.keys(expected).length||Object.keys(expected).some(x=>expected[x]!==coeff[x]))throw Error("partition");
const add=(a,b)=>a+b,sum=a=>a.reduce(add,0n),matmul=(A,B)=>A.map(r=>B[0].map((_,j)=>sum(r.map((x,k)=>x*B[k][j])))),trace=A=>sum(A.map((r,i)=>r[i])),dot=(x,y)=>sum(x.map((a,i)=>a*y[i]));
const paths=(C,m)=>{let val=0n,count=0;function rec(p,s){if(p.length===m){val+=s;count++;return}for(let i=0;i<C.length;i++)if(!p.includes(i))rec([...p,i],s*(p.length?C[p.at(-1)][i]:1n))}rec([],1n);return {val,count}};
let cases=0,words=0;
function verify(C){let n=C.length,L=sum(C[0]);if(C.some(r=>sum(r)!==L))throw Error("row");let q=C.map(r=>sum(r.map(v=>v*v))),Q2=sum(q),Q3=sum(C.flat().map(x=>x**3n)),Q4=sum(C.flat().map(x=>x**4n)),P=matmul(C,C),C3=matmul(P,C),C4=matmul(C3,C),T3=trace(C3),T4=trace(C4),T2=sum(C.flatMap((r,i)=>r.map((v,j)=>v*v*P[i][j]))),s5=BigInt(n)*L**4n-3n*L*L*Q2-2n*L*T3-T4+2n*L*Q3+3n*sum(q.map(x=>x*x))+3n*T2-2n*Q4;
let p=paths(C,5);if(s5!==p.val)throw Error("identity");words+=p.count;cases++;}
for(let n=5;n<=9;n++)for(let seed=1;seed<=30;seed++){let w=Array.from({length:Math.floor(n/2)},(_,j)=>BigInt((seed*(j+3)+j*j)%19)),C=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?0n:w[Math.min(Math.abs(i-j),n-Math.abs(i-j))-1]));verify(C)}
// Seven Bloch vectors: equatorial trine plus two antipodal rational xz-plane pairs.
// Coordinates use metric diag(1,3,1) for rationalized y.
for(let u=1n;u<=16n;u++)for(let v=1n;v<=4n;v++){let d1=u*u+1n,d2=v*v+1n,D=2n*d1*d2,p=[(u*u-1n)*2n*d2,0n,4n*u*d2],q=[(v*v-1n)*2n*d1,0n,4n*v*d1],V=[[D,0n,0n],[-D/2n,D/2n,0n],[-D/2n,-D/2n,0n],p,p.map(x=>-x),q,q.map(x=>-x)];let G=V.map(a=>V.map(b=>a[0]*b[0]+3n*a[1]*b[1]+a[2]*b[2])),ds=D*D;let C=G.map((r,i)=>r.map((x,j)=>i===j?0n:ds+x));verify(C);let p6=paths(C,6);words+=p6.count;if(32n*p6.val>=5040n*(2n*ds)**5n)throw Error("comparison");
}
console.log(JSON.stringify({quotientPatterns:Object.keys(coeff).length,cases,words}));