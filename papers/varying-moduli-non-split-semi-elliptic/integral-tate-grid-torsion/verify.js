"use strict";
const assert=(x,m)=>{if(!x)throw Error(m)};
const F=["123","124","135","146","156","236","245","256","345","346"];
const E=[...new Set(F.flatMap(f=>[f[0]+f[1],f[0]+f[2],f[1]+f[2]]))].sort();
assert(E.length===15,"15 edges");
for(const e of E)assert(F.filter(f=>[...e].every(x=>f.includes(x))).length===2,"surface edge degree");
const T=F.flatMap(f=>E.filter(e=>[...e].every(x=>f.includes(x))).flatMap(e=>[...e].map(v=>["V"+v,"E"+e,"F"+f])));
assert(T.length===60,"flags");
const pairs=new Map();
T.forEach((t,i)=>{for(let j=0;j<3;j++){const key=t.filter((_,k)=>k!==j).join("|");if(!pairs.has(key))pairs.set(key,[]);pairs.get(key).push([i,(-1)**j])}});
assert(pairs.size===90,"90 edges");for(const v of pairs.values())assert(v.length===2,"edge adjacency");
let graph=T.map(()=>[]);for(const [key,[[i,s],[j,t]]] of pairs){graph[i].push([j,-s*t,key]);graph[j].push([i,-t*s,key])}
let signs=T.map(()=>0),q=[0],bad=new Set();signs[0]=1;
for(let k=0;k<q.length;k++){let i=q[k];for(const [j,s,e]of graph[i])if(!signs[j]){signs[j]=signs[i]*s;q.push(j)}else if(signs[j]!==signs[i]*s)bad.add(e)}
assert(q.length===60&&bad.size>0,"connected nonorientable");
let A=T.map(()=>Array(90).fill(0));[...pairs.values()].forEach((v,c)=>{for(const [i,s] of v)A[i][c]=s});
function rankp(p){let a=A.map(x=>x.map(y=>(y+p)%p)),r=0;
for(let c=0;c<90&&r<60;c++){let k=r;while(k<60&&!a[k][c])k++;if(k===60)continue;[a[r],a[k]]=[a[k],a[r]];let inv=1;while(a[r][c]*inv%p!==1)inv++;a[r]=a[r].map(v=>v*inv%p);
for(let i=r+1;i<60;i++){let v=a[i][c];if(v)a[i]=a[i].map((x,j)=>(x-v*a[r][j]+p*p)%p)}r++}return r}
const sizes=[9,25,49,4];
let C=[0,0,0,0];for(let b=1;b<16;b++){let prod=1,k=0;for(let i=0;i<4;i++)if(b>>i&1){k++;prod*=sizes[i]}C[k-1]+=prod}
assert(C.join(",")==="87,2223,18589,44100","counts");
let r1=C[1]-C[0]+1,r2=C[2]-r1;assert(r1===2137&&r2===16452,"full ranks");
let MOD=[2,3,5,7,11].map(p=>[p,rankp(p)]);for(let[p,r]of MOD)assert(r===(p===2?59:60),"modular flag rank");
const kept=C[2]-60;assert(kept===18529,"kept");
console.log(JSON.stringify({flags:T.length,edges:pairs.size,dualConnected:q.length,contradictoryEdges:[...bad],smithTorsion:2,modularFlagRanks:MOD,C,fullRank:r2,kept,retainedQ:r2,retainedF2:r2-1}));

function mappingCone(m){
 const T=[];let w=3*m+3;
 for(let i=0;i<3*m;i++){let j=(i+1)%(3*m),a=3*m+i%3,b=3*m+(i+1)%3;
 T.push([i,a,b],[i,j,b],[w,i,j]);}
 return T.map(t=>t.sort((a,b)=>a-b));
}
function coboundary(T){
 const E=new Map(),rows=[];
 for(let t of T){let row=[];for(let j=0;j<3;j++){let k=t.filter((_,i)=>i!==j).join(",");if(!E.has(k))E.set(k,E.size);row.push([E.get(k),(-1)**j])}rows.push(row)}
 return rows.map(row=>{let a=Array(E.size).fill(0);for(let [i,s] of row)a[i]=s;return a})
}
function modRank(A,p){let a=A.map(x=>x.map(v=>(v+p)%p)),r=0;for(let j=0;j<A[0].length&&r<A.length;j++){let k=r;while(k<A.length&&!a[k][j])k++;if(k===A.length)continue;[a[r],a[k]]=[a[k],a[r]];let iv=1;while(a[r][j]*iv%p!==1)iv++;a[r]=a[r].map(v=>v*iv%p);for(let i=r+1;i<a.length;i++){let v=a[i][j];if(v)a[i]=a[i].map((x,k)=>(x-v*a[r][k]+p*p)%p)}r++}return r}
let checks=0;for(let m=2;m<=9;m++){let A=coboundary(mappingCone(m));for(let p of [2,3,5,7,11]){assert(A.length-modRank(A,p)===(m%p===0?1:0),"mapping cone mod p");checks++}}
console.log("mapping cone modular rank checks "+checks);

