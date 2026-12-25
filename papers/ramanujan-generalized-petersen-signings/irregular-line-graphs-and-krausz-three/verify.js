// Integer-only verification appendix; run with Node.js.
"use strict";
const ok=(x,m)=>{if(!x)throw Error(m);};
const L=2000, p=Array(L+1).fill(true); p[0]=p[1]=false;
for(let i=2;i*i<=L;i++)if(p[i])for(let j=i*i;j<=L;j+=i)p[j]=false;
const Q=[];
for(let i=2;i<=L;i++)if(p[i])for(let q=i;q<=L;q*=i)if(q%4===1)Q.push(q);
Q.sort((a,b)=>a-b);
function F(t){if(t<=1)return t;if(t===2)return 4;return Q.find(q=>q>=t);}
const scale=1000000n;
function ceilroot(n){let l=0n,h=1n;while(h*h<n)h*=2n;while(h-l>1n){const m=(l+h)/2n;if(m*m>=n)h=m;else l=m;}return n===0n?0n:h;}
function W(t){return ceilroot(BigInt(F(t))*scale*scale);}
let tight=[];
for(let t=0;t<=887;t++){ok(7*F(t)<=8*t+31,"affine prime power bound");if(7*F(t)===8*t+31)tight.push(t);}
ok(131n*7n<=125n*8n,"tail coefficient"); // 1.048 = 131/125
console.log("888 exact affine prime-power inequalities PASS; equality at t="+tight.join(","));
let count=[0,0],maximum=0n;
for(let t=0;t<=76;t++)for(let a=0;a<=t;a++)for(let b=a;b<=t;b++){
 const c=t-a-b;if(c<b)continue;
 const w=W(a)+W(b)+W(c);
 if(t<=57){ok(w<=15n*scale,"small load");maximum=w>maximum?w:maximum;count[0]++;}
 else{ok(w*w<=4n*BigInt(t-1)*scale*scale,"degree threshold");count[1]++;}
}
ok(maximum===15n*scale,"small max not sharp");
console.log(count[0]+" sorted triples, t<=57, load <=15; "+count[1]+" sorted triples, 58<=t<=76, Ramanujan load PASS");
const passing=[];
for(let r=3;r<=888;r++)if(9*F(r-1)<=12*r-16)passing.push(r);
ok(passing.filter(r=>r<21).join(",")==="6,9,10,12,13,14,15,16,17,18","uniform small pass");
ok(passing.filter(r=>r>=21).length===868,"uniform tail");
console.log("Uniform clique sizes 6,9,10,12..18 and 21..888 pass");
function PSD(B){
 let n=B.length, d=1n;
 for(let k=0;k<n;k++){
  if(B.slice(k).some((r,i)=>r[i+k]<0n))return false;
  let j=B.findIndex((r,i)=>i>=k&&r[i]>0n);
  if(j<0)return B.slice(k).every(r=>r.slice(k).every(x=>x===0n));
  [B[k],B[j]]=[B[j],B[k]];for(let r of B)[r[k],r[j]]=[r[j],r[k]];
  let p=B[k][k];for(let u=k+1;u<n;u++)for(let v=k+1;v<n;v++){
   let x=p*B[u][v]-B[u][k]*B[k][v];ok(x%d===0n,"Bareiss exact");B[u][v]=x/d;
  }d=p;
 }return true;
}
function sq(A){const n=A.length;return A.map((r,i)=>r.map((_,j)=>r.reduce((s,x,k)=>s+x*A[k][j],0)));}
function cert(A,q){return PSD(sq(A).map((r,i)=>r.map((x,j)=>BigInt((i===j?q:0)-x))));}
function matrix(r,m){let A=Array.from({length:r},(_,i)=>Array.from({length:r},(_,j)=>i===j?0:1));let k=0;for(let i=1;i<r;i++)for(let j=i+1;j<r;j++)A[i][j]=A[j][i]=(m>>k++&1)?1:-1;return A;}
let optimal=[0,0,0,2,6,12,12,840];
for(let r=3;r<=7;r++){
 const N=1<<((r-1)*(r-2)/2),q=r===3?4:r<=6?5:9;
 let c=0;for(let m=0;m<N;m++){
  let A=matrix(r,m), B=sq(A), delta=A.map(row=>row.filter(x=>x===-1).length);
  for(let i=0;i<r;i++)for(let j=i+1;j<r;j++)ok((B[i][j]-(r-2-2*(delta[i]+delta[j])))%4===0,"mod4 identity");
  if(cert(A,q))c++;
 }
 ok(c===optimal[r],"optimal count "+r+": "+c);
 console.log("K_"+r+" normalized signings="+N+"; squared norm <= "+q+": "+c+" exact PSD PASS");
}
// Exact Paley witnesses, q prime or odd prime square for cases used here.
function conference(q){
 let p0=Math.sqrt(q),sub,mul;
 if(Number.isInteger(p0)){
   let nr=2;while(Array.from({length:p0-1},(_,i)=>(i+1)**2%p0).includes(nr))nr++;
   sub=(a,b)=>((a%p0-b%p0+p0)%p0)+p0*((Math.floor(a/p0)-Math.floor(b/p0)+p0)%p0);
   mul=(a,b)=>((a%p0*(b%p0)+nr*Math.floor(a/p0)*Math.floor(b/p0))%p0)+p0*((a%p0*Math.floor(b/p0)+b%p0*Math.floor(a/p0))%p0);
 }else{sub=(a,b)=>(a-b+q)%q;mul=(a,b)=>a*b%q;}
 let sqr=new Set(Array.from({length:q-1},(_,i)=>mul(i+1,i+1)));
 let C=Array.from({length:q+1},(_,i)=>Array.from({length:q+1},(_,j)=>i===j?0:i===q||j===q?1:sqr.has(sub(i,j))?1:-1));
 let B=sq(C);for(let i=0;i<=q;i++)for(let j=0;j<=q;j++)ok(C[i][j]===C[j][i]&&B[i][j]===(i===j?q:0),"conference");
 return C;
}
for(let q of [5,9,13,17,25,29,37,41])conference(q);
for(let [r,q] of [[8,9],[9,9],[10,9],[11,13],[12,13],[13,13],[14,13],[15,17],[16,17],[17,17],[18,17]])ok(cert(conference(q).slice(0,r).map(x=>x.slice(0,r)),q),"clique witness");
console.log("8 conference identities; 11 exact additional clique witnesses PASS");
// Mixed clique partition examples: Cartesian products of complete graphs.
// Coordinate lines partition edges; orders can be unequal, or a trivial factor.
function cart(sizes){
 const n=sizes.reduce((p,x)=>p*x,1),vs=Array.from({length:n},(_,i)=>{let out=[];for(let x of sizes){out.push(i%x); i=Math.floor(i/x);}return out;});
 let qs=sizes.map(r=>r>=4?conference(F(r-1)):null),d=sizes.reduce((a,r)=>a+r-1,0);
 let A=vs.map((x,i)=>vs.map((y,j)=>{let dif=[];for(let k=0;k<sizes.length;k++)if(x[k]!==y[k])dif.push(k);if(dif.length!==1)return 0;let k=dif[0];return qs[k]?qs[k][x[k]][y[k]]:1;}));
 for(let r of A)ok(r.filter(x=>x!==0).length===d,"degree");
 // Large product examples checked through exact weighted local loads rather than huge dense elimination.
 let w=sizes.reduce((s,r)=>s+W(r-1),0n);ok(w*w<=4n*BigInt(d-1)*scale*scale,"Cartesian certificate");
 console.log("Cartesian K_"+sizes.join(" x K_")+": d="+d+", n="+n+", exact support and load PASS");
}
cart([1,2,58]);cart([2,2,57]);cart([3,3,55]);cart([4,5,52]);

let pairCount=0;
for(let t=0;t<=12;t++)for(let a=0;a<=t-a;a++){
 const f=F(a),g=F(t-a),R=4*(Math.max(t,6)-1)-f-g;
 ok(R>=0&&R*R>=4*f*g,"two clique small degree");
 pairCount++;
}
ok(16*13+124<=28*13-28,"two clique tail");
console.log(pairCount+" exact two-clique pair checks and affine tail PASS");
let d3=0,d4=0;
function ratRow(lambdaNum,lambdaDen,row,weights,i){ok(lambdaDen*row.reduce((s,a,j)=>s+a*weights[j],0)<=lambdaNum*weights[i],"low-degree weight");}
let w3=[110,100,71];
ratRow(141,50,[1,2,0],w3,0); // positive center, 2 outer and central mate
ratRow(141,50,[1,1,1],w3,1); // outer, center + other outer + external
ratRow(141,50,[0,2,1],w3,1); // singleton positive
ratRow(141,50,[0,2,0],w3,2); // ordinary degree-two external
ratRow(141,50,[0,1,1],w3,2); // negative triangle, diag and external
ok(141*141<8*50*50,"Delta3 strict");
let w4=[120,100];
ratRow(10,3,[0,4],w4,0); // bowtie center
ratRow(10,3,[1,2],w4,1); // outer, center + other outer + diag/external
ratRow(10,3,[0,3],w4,1); // singleton and diag/external
ok(5*9<=7*7&&3*(7+3)<=10*3,"sqrt5+1<=10/3");
ok(100<12*9,"Delta4 strict");
console.log("Low-degree row weights and exact comparisons PASS");
function graphSign(n,E){
 const P=Array.from({length:n},()=>[]);E.forEach(([a,b],i)=>{P[a].push(i);P[b].push(i);});
 const deg=P.map(x=>x.length),D=Math.max(...E.map(([a,b])=>deg[a]+deg[b]-2));
 const H=Array.from({length:n},()=>[]);
 if(D===3){
  for(let v=0;v<n;v++)if(deg[v]===2){let [a,b]=P[v].map(i=>E[i].find(x=>x!==v));if(deg[a]===3&&deg[b]===3){H[a].push(b);H[b].push(a);}}
 }else if(D===4){for(let [a,b] of E)if(deg[a]===3&&deg[b]===3){H[a].push(b);H[b].push(a);}}
 let c=Array(n).fill(1),change=true;
 while(change){change=false;for(let v=0;v<n;v++)if(H[v].reduce((s,u)=>s+c[v]*c[u],0)>0){c[v]*=-1;change=true;}}
 let A=Array.from({length:E.length},()=>Array(E.length).fill(0));
 for(let v=0;v<n;v++){
 const r=P[v].length;let C=(r>=4&&!(D===5&&r===4))?conference(F(r-1)):null;
 for(let i=0;i<r;i++)for(let j=0;j<i;j++){let a=P[v][i],b=P[v][j],s=r===3?c[v]:D===5&&r===4?-1:r===2?1:C[i][j];ok(!A[a][b],"duplicate");A[a][b]=A[b][a]=s;}
 }
 for(let i=0;i<E.length;i++)for(let j=0;j<E.length;j++)ok(Math.abs(A[i][j])===(i!==j&&E[i].some(x=>E[j].includes(x))?1:0),"line support");
 ok(cert(A,4*(D-1)),"line norm exact");
 return D;
}
let seed=9321;function rng(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;}
let num=Array(7).fill(0);
for(let D of [3,4,5,6])for(let k=0;k<50;k++){
 const n=13,edges=[],deg=Array(n).fill(0),all=Array.from({length:n},(_,i)=>Array.from({length:i},(_,j)=>[j,i])).flat();
 for(let i=all.length-1;i>0;i--){let j=Math.floor(rng()*(i+1));[all[i],all[j]]=[all[j],all[i]];}
 for(let [a,b] of all){
  deg[a]++;deg[b]++;if(deg[a]+deg[b]<=D+2&&edges.every(([u,v])=>deg[u]+deg[v]<=D+2)&&rng()<.8)edges.push([a,b]);else{deg[a]--;deg[b]--;}
 }
 let d=graphSign(n,edges);num[d]++;
}
console.log("200 deterministic irregular root graph exact PSD certificates; line maximum degrees 3,4,5,6 counts "+num.slice(3).join(","));

