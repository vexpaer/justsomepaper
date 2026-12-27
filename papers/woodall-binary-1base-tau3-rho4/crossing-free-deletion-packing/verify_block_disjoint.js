
let seed=392; function rnd(n){seed=(1664525*seed+1013904223)>>>0;return seed%n}
function maximal(H){let p=H.length,q=H[0].length, out=new Map;for(let i=0;i<p;i++){let N=[];for(let j=0;j<q;j++)if(H[i][j])N.push(j);for(let k=1;k<1<<N.length;k++){let J=N.filter((_,b)=>k>>b&1), I=Array.from({length:p},(_,x)=>x).filter(x=>J.every(j=>H[x][j]));J=Array.from({length:q},(_,j)=>j).filter(j=>I.every(i=>H[i][j]));out.set(I.join(',')+'|'+J.join(','),{I,J})}}return [...out.values()]}
function solve(n,edges){let a=Array.from({length:n+2},()=>[]),bal=Array(n).fill(0);function add(u,v,c){let x={v,c,r:a[v].length},y={v:u,c:0,r:a[u].length};a[u].push(x);a[v].push(y);return x}for(let e of edges){e.x=add(e.u,e.v,e.h-e.l);bal[e.u]-=e.l;bal[e.v]+=e.l}let s=n,t=n+1,need=0;for(let i=0;i<n;i++){if(bal[i]>0){add(s,i,bal[i]);need+=bal[i]}else if(bal[i]<0)add(i,t,-bal[i])}let got=0;while(1){let prev=Array(n+2).fill(null),Q=[s];prev[s]=[-1,-1];for(let k=0;k<Q.length&&!prev[t];k++){let u=Q[k];a[u].forEach((e,j)=>{if(e.c>0&&!prev[e.v]){prev[e.v]=[u,j];Q.push(e.v)}})}if(!prev[t])break;let f=1e20;for(let v=t;v!==s;){let[u,j]=prev[v];f=Math.min(f,a[u][j].c);v=u}for(let v=t;v!==s;){let[u,j]=prev[v],e=a[u][j];e.c-=f;a[v][e.r].c+=f;v=u}got+=f}if(got!==need)throw Error('infeasible');return edges.map(e=>e.h-e.x.c)}
function inc(A,B){return A.I.every(i=>B.I.includes(i))&&B.J.every(j=>A.J.includes(j))}
let total=0, lowCount=0, maxChain=0, pack=0,bcCount=0;
for(let trial=0;trial<120;trial++){
let d=2+rnd(3),p=8*d+3,q=p+(rnd(2)),H=Array.from({length:p},()=>Array(q).fill(false));
for(let k=0;k<4;k++){let a=2*k,b=2*k;for(let i=a;i<a+2;i++)for(let j=b;j<b+2;j++)H[i][j]=true}
for(let k=0;k<p*2;k++){let i=rnd(p),j=rnd(q);if(H[i].filter(Boolean).length<d&&H.filter(r=>r[j]).length<d){H[i][j]=true;let B=maximal(H),cnt=0;for(let x of B)if(x.I.length>1&&x.J.length>1&&x.I.includes(i)&&x.J.includes(j))cnt++;if(cnt>1||B.some((x,k)=>x.I.length>1&&x.J.length>1&&B.slice(k+1).some(y=>y.I.length>1&&y.J.length>1&&x.I.some(i=>y.I.includes(i))&&x.J.some(j=>y.J.includes(j)))))H[i][j]=false}}
let B=maximal(H),w=H.map((r,i)=>r.map((h,j)=>h?0:1+rnd(8)));
if(trial%3!==0){let F=B.find(b=>b.I.length>1&&b.J.length>1)||B[0]; if(trial%3===2)F=B.find(b=>b.I.length===1)||F; for(let i=0;i<p;i++)for(let j=0;j<q;j++)if(w[i][j])w[i][j]=(F.I.includes(i)||F.J.includes(j))?1000+rnd(20):1+rnd(2)}
function values(w){let O=w.map(r=>r.reduce((a,b)=>a+b,0)),T=Array.from({length:q},(_,j)=>w.reduce((a,r)=>a+r[j],0)),W=O.reduce((a,b)=>a+b,0),C=b=>W-b.I.reduce((a,i)=>a+O[i],0)-b.J.reduce((a,j)=>a+T[j],0);return{O,T,W,C,tau:Math.min(...O,...T,...B.map(C))}}
let init=values(w).tau;
for(let rep=0;rep<5;rep++){
let {O,T,W,C,tau}=values(w);if(tau<2)break;
let M=3*d+2,L=B.filter(b=>C(b)<M*tau).sort((a,b)=>a.I.length-b.I.length);
let chain=[];if(L.length){lowCount++;for(let k=1;k<L.length;k++)if(!inc(L[k-1],L[k]))throw Error('chain');let i=L[0].I[0],j=L.at(-1).J[0];chain=[{I:[i],J:Array.from({length:q},(_,j)=>j).filter(j=>H[i][j])},...L,{I:Array.from({length:p},(_,i)=>i).filter(i=>H[i][j]),J:[j]}].filter((b,k,A)=>!k||!inc(b,A[k-1])||!inc(A[k-1],b));if(chain.length>3)throw Error('too long');}
maxChain=Math.max(maxChain,chain.length);let n=p+q+chain.length+1,edges=[],idx=[];function arc(u,v,x){edges.push({u,v,l:Math.floor(x/tau),h:Math.ceil(x/tau)});}
for(let i=0;i<p;i++)for(let j=0;j<q;j++)if(w[i][j]){idx.push([i,j,edges.length]);arc(i,p+j,w[i][j])}
if(chain.length){for(let i=0;i<p;i++){let k=chain.findIndex(b=>b.I.includes(i));arc(p+q+(k<0?chain.length:k),i,O[i])}for(let j=0;j<q;j++){let k=chain.findIndex(b=>!b.J.includes(j));arc(p+j,p+q+(k<0?chain.length:k),T[j])}for(let k=0;k<chain.length;k++)arc(p+q+k,p+q+k+1,C(chain[k]));}
else {n=p+q+2;for(let i=0;i<p;i++)arc(p+q+1,i,O[i]);for(let j=0;j<q;j++)arc(p+j,p+q,T[j]);arc(p+q,p+q+1,W)}
let z=solve(n,edges),y=H.map(r=>r.map(()=>0));for(let[i,j,k]of idx)y[i][j]=z[k];let v=values(y);if(v.tau<1)throw Error('bad y');w=w.map((r,i)=>r.map((x,j)=>x-y[i][j]));if(values(w).tau<tau-1)throw Error('bad residual');bcCount+=B.length;pack++;
}total++;
}
console.log({total,pack,lowCount,maxChain,bcCount});

