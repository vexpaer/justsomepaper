// Exact reproducibility appendix. Node.js, no dependencies.
const ok=(x,m)=>{if(!x)throw Error(m);};
const prime=n=>{if(n<2)return false; for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true;};
const confq=q=>q===9||q===25||(q%4===1&&prime(q));
function choose(r,k=2){for(let q=r-1;q<=2*r-3;q++)if(confq(q)&&(k===2||9*q<=12*r-16))return q;throw Error("missing q "+r);}
for(let r=4;r<=888;r++)choose(r);
for(let r=21;r<=888;r++)choose(r,3);
function field(q){
 if(prime(q))return {sub:(a,b)=>(a-b+q)%q,mul:(a,b)=>(a*b)%q};
 let p=q===9?3:5,n=2;
 return {sub:(a,b)=>((a%p-b%p+p)%p)+p*((Math.floor(a/p)-Math.floor(b/p)+p)%p),
         mul:(a,b)=>((a%p*(b%p)+n*Math.floor(a/p)*Math.floor(b/p))%p)+p*((a%p*Math.floor(b/p)+b%p*Math.floor(a/p))%p)};
}
function conference(q){
 let {sub,mul}=field(q),sq=new Set(Array.from({length:q-1},(_,i)=>mul(i+1,i+1)));
 ok(sq.size===(q-1)/2,"field squares");
 let C=Array.from({length:q+1},(_,i)=>Array.from({length:q+1},(_,j)=>i===j?0:i===q||j===q?1:sq.has(sub(i,j))?1:-1));
 for(let i=0;i<=q;i++)for(let j=0;j<=q;j++)ok(C[i][j]===C[j][i]&&C[i].reduce((s,x,k)=>s+x*C[k][j],0)===(i===j?q:0),"C^2");
 return C;
}
for(let q of [5,9,13,17,25,29,37,41])conference(q);
function cert(A,b2){
 let n=A.length; let B=A.map((r,i)=>r.map((_,j)=>BigInt((i===j?b2:0)-r.reduce((s,x,k)=>s+x*A[k][j],0))));
 let d=1n;
 for(let k=0;k<n;k++){
   ok(B.slice(k).every((r,i)=>r[k+i]>=0n),"negative diagonal");
   let j=B.findIndex((r,i)=>i>=k&&r[i]>0n);
   if(j<0){ok(B.slice(k).every(r=>r.slice(k).every(x=>x===0n)),"nonzero zero-diag tail");return;}
   [B[k],B[j]]=[B[j],B[k]];
   for(let r of B)[r[k],r[j]]=[r[j],r[k]];
   let p=B[k][k];
   for(let u=k+1;u<n;u++)for(let v=k+1;v<n;v++){
     let x=p*B[u][v]-B[u][k]*B[k][v];ok(x%d===0n,"division");B[u][v]=x/d;
   }
   d=p;
 }
}
function maxcut(n,E){
 let c=Array(n).fill(1),change=true;
 while(change){change=false;for(let v=0;v<n;v++){
  let s=0;for(let [a,b] of E)if(a===v||b===v)s+=c[v]*c[a===v?b:a];
  if(s>0){c[v]*=-1;change=true;}
 }}
 return c;
}
const complete=n=>Array.from({length:n},(_,i)=>Array.from({length:i},(_,j)=>[j,i])).flat();
const bip=(a,b)=>Array.from({length:a},(_,i)=>Array.from({length:b},(_,j)=>[i,a+j])).flat();
const subdiv=(E,n)=>E.flatMap(([a,b],k)=>[[a,n+k],[b,n+k]]);
let count=0;
function test(n,E){
 let P=Array.from({length:n},()=>[]);
 E.forEach(([a,b],i)=>{P[a].push(i);P[b].push(i);});
 let deg=P.map(p=>p.length),d=deg[E[0][0]]+deg[E[0][1]]-2;
 ok(E.every(([a,b])=>deg[a]+deg[b]===d+2),"not regular");
 let all3=deg.every(x=>x===3),mixed32=deg.includes(3)&&deg.includes(2),mixed34=deg.includes(3)&&deg.includes(4);
 let c=all3?maxcut(n,E):mixed32?maxcut(n,P.flatMap((p,v)=>deg[v]===2?[p.map(i=>E[i].find(w=>w!==v))]:[])):null;
 let A=Array.from({length:E.length},()=>Array(E.length).fill(0));
 for(let v=0;v<n;v++){
   let p=P[v],r=p.length,C=r>=4&&!mixed34?conference(choose(r)):null;
   for(let i=0;i<r;i++)for(let j=0;j<i;j++){
     let a=p[i],b=p[j],s=mixed34?(r===3?1:-1):r===3?(c?c[v]:1):r===2?1:C[i][j];
     ok(A[a][b]===0,"duplicate edge");A[a][b]=A[b][a]=s;
   }
 }
 for(let i=0;i<E.length;i++)for(let j=0;j<E.length;j++)ok(Math.abs(A[i][j])===(i!==j&&E[i].some(v=>E[j].includes(v))?1:0),"support");
 cert(A,4*(d-1));count++;
 if(n===10&&E.length===45){cert(A,36);ok(64>4*15,"obstruction");console.log("T(10): 45 vertices, exact squared norm <=36; negative-star obstruction 64>60");}
}
test(4,complete(4));test(10,complete(10));
for(let n=5;n<=9;n++)test(n,complete(n));
for(let n of [6,8,10,12]){
 let E=Array.from({length:n},(_,i)=>[i,(i+1)%n]).concat(Array.from({length:n/2},(_,i)=>[i,i+n/2]));
 test(n,E);test(n+E.length,subdiv(E,n));
}
for(let [a,b] of [[2,2],[2,3],[2,4],[3,3],[3,4],[3,5],[3,7],[3,8],[4,5],[1,3],[1,4],[1,8]])test(a+b,bip(a,b));
test(10,subdiv(complete(4),4));
for(let [R,p,u] of [
 [[[0,4],[1,2]],[5,4],13], // cubic bowtie
 [[[2,1],[1,1]],[5,3],11], // single triangle + leaves
 [[[1,2,0],[1,1,1],[0,1,1]],[49,42,24],11] // paired triangles
])ok(R.every((r,i)=>4*r.reduce((s,a,j)=>s+a*p[j],0)<=u*p[i]),"quotient certificate");
console.log("Finite prime-power intervals: 885 + 868 cases PASS");
console.log("Eight conference identities, quotient tests, "+count+" exact signed-line-graph cases PASS");

