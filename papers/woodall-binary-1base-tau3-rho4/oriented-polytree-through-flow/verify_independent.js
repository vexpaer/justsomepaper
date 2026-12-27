
let seed=123456789;function rnd(n){seed=(seed^(seed<<13))>>>0;seed=(seed^(seed>>>17))>>>0;seed=(seed^(seed<<5))>>>0;return seed%n}
function assert(x,msg){if(!x)throw Error(msg)}
function test(T,bl,reach){let n=bl.reduce((a,b)=>a+b,0),m=bl.length,nodes=bl.flatMap((b,i)=>Array(b).fill(i)),R=Array.from({length:m},()=>Array(m).fill(false));for(let [u,v] of T)R[u][v]=true;if(reach)for(let k=0;k<m;k++)for(let i=0;i<m;i++)for(let j=0;j<m;j++)if(R[i][k]&&R[k][j])R[i][j]=true;
let E=[];for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(R[nodes[i]][nodes[j]])E.push([i,j]);if(!E.length)return;
let full=(1<<n)-1;function cut(S){let O=0n;for(let i=0;i<E.length;i++){let [u,v]=E[i],a=(S>>u)&1,b=(S>>v)&1;if(!a&&b)return null;if(a&&!b)O|=1n<<BigInt(i)}return O}
let canonical=new Set();function add(S){let c=cut(S);assert(c!==null,'bad canonical shore');if(c)canonical.add(c)}
for(let i=0;i<n;i++){if(!E.some(e=>e[1]===i))add(1<<i);if(!E.some(e=>e[0]===i))add(full^(1<<i))}
function component(v,omit){let seen=new Set([v]),todo=[v];while(todo.length){let x=todo.pop();for(let [u,w]of T){if(u===omit||w===omit)continue;let y=u===x?w:w===x?u:-1;if(y>=0&&!seen.has(y)){seen.add(y);todo.push(y)}}}return seen}
function mask(S){return nodes.reduce((b,x,i)=>b|(S.has(x)?1<<i:0),0)}
for(let [u,v]of T)add(mask(component(u,v)));
for(let v=0;v<m;v++){let S=new Set();for(let [u,w]of T)if(w===v)for(let x of component(u,v))S.add(x);
let B=nodes.map((x,i)=>x===v?i:-1).filter(i=>i>=0);
for(let j=0;j<1<<B.length;j++){let M=mask(S);for(let k=0;k<B.length;k++)if(j>>k&1)M|=1<<B[k];add(M)}}
let all=[],chordal=0;let G=nodes.map((_,i)=>new Set());for(let [a,b] of E){G[a].add(b);G[b].add(a)}
for(let i=1;i<=full;i++){let c=i===full?0n:cut(i);if(c){all.push(c);assert([...canonical].some(x=>(x&c)===x),'missing canonical cut')}
let S=nodes.map((_,j)=>j).filter(j=>(i>>j)&1);if(S.length<5)continue;chordal++;
if(S.every(v=>[...G[v]].filter(j=>(i>>j)&1).length===2)){let reached=new Set([S[0]]),Q=[S[0]];for(let j=0;j<Q.length;j++)for(let v of G[Q[j]])if(((i>>v)&1)&&!reached.has(v)){reached.add(v);Q.push(v)}assert(reached.size!==S.length,'induced cycle >=5')}}
let peel=0;if(n<=8 && E.length<=25){for(let t=0;t<3;t++){let w=E.map(()=>t===0?1:t===1?rnd(4):1+rnd(4));peel+=verifyPacking(T,nodes,E,all,w,component)}}return {dicuts:all.length,canonical:canonical.size,arcs:E.length,peel,chordal}}

function verifyPacking(T,nodes,E,all,w,component){
 let m=T.length+1,n=nodes.length,ins=nodes.map((_,i)=>E.map((e,k)=>e[1]===i?k:-1).filter(k=>k>=0)),outs=nodes.map((_,i)=>E.map((e,k)=>e[0]===i?k:-1).filter(k=>k>=0)),internal=nodes.map((_,i)=>ins[i].length&&outs[i].length?i:-1).filter(i=>i>=0);
 let N=2*m,inLeaf=[],outLeaf=[];for(let i=0;i<n;i++){if(ins[i].length)inLeaf[i]=N++;if(outs[i].length)outLeaf[i]=N++}
 let bridge=T.map(([u,v])=>{let S=component(u,v);return E.map(([a,b],k)=>S.has(nodes[a])&&!S.has(nodes[b])?k:-1).filter(k=>k>=0)}),bypass=Array.from({length:m},(_,v)=>E.map(([a,b],k)=>{if(nodes[a]===v||nodes[b]===v)return -1;let S=component(nodes[a],v);return S.has(nodes[b])?-1:k}).filter(k=>k>=0)); // component traversal with v omitted
 let rounds=0,weight=(mask,W)=>W.reduce((s,x,i)=>s+((mask>>BigInt(i))&1n?x:0),0);
 while(true){
  let tau=Math.min(...all.map(mask=>weight(mask,w)));if(tau<=1)break;
  let sum=(ks)=>ks.reduce((s,k)=>s+w[k],0),c=nodes.map((_,i)=>Math.min(sum(ins[i]),sum(outs[i]))),A=[],arc=(u,v,l,h)=>{assert(l<=h,'invalid capacity');A.push([u,v,l,h]);return A.length-1},normal=(u,v,W,active)=>arc(u,v,active?1:0,active?W-(tau-1):0);
  for(let v=0;v<m;v++){let z=internal.filter(i=>nodes[i]===v);normal(2*v,2*v+1,sum(bypass[v])+z.reduce((s,i)=>s+c[i],0),bypass[v].length||z.length)}
  for(let k=0;k<T.length;k++)normal(2*T[k][0]+1,2*T[k][1],sum(bridge[k]),bridge[k].length)
  for(let i=0;i<n;i++){let u=nodes[i];if(ins[i].length){if(outs[i].length)arc(2*u,inLeaf[i],0,sum(ins[i])-c[i]);else normal(2*u,inLeaf[i],sum(ins[i]),true)}
   if(outs[i].length){if(ins[i].length)arc(outLeaf[i],2*u+1,0,sum(outs[i])-c[i]);else normal(outLeaf[i],2*u+1,sum(outs[i]),true)}}
  let map=E.map(([a,b],k)=>arc(inLeaf[b],outLeaf[a],0,w[k]));for(let i of internal)arc(outLeaf[i],inLeaf[i],0,c[i]);
  let F=circulation(N,A),x=map.map(k=>F[k]);assert(all.every(mask=>weight(mask,x)>=1),'peel not dijoin');w=w.map((z,i)=>z-x[i]);assert(all.every(mask=>weight(mask,w)>=tau-1),'residual tau');rounds++;
 }
 return rounds;
}
function circulation(n,A){
 let s=n,t=n+1,adj=Array.from({length:n+2},()=>[]),balance=Array(n).fill(0),refs=[];
 function edge(u,v,c){let f={v,c,rev:adj[v].length},b={v:u,c:0,rev:adj[u].length};adj[u].push(f);adj[v].push(b);return f}
 for(let [u,v,l,h]of A){balance[u]-=l;balance[v]+=l;refs.push(edge(u,v,h-l))}
 let need=0;for(let i=0;i<n;i++){if(balance[i]>0){edge(s,i,balance[i]);need+=balance[i]}if(balance[i]<0)edge(i,t,-balance[i])}
 let flow=0;while(true){let p=Array(n+2).fill(null),Q=[s];p[s]=[-1,-1];for(let i=0;i<Q.length&&!p[t];i++){let u=Q[i];for(let j=0;j<adj[u].length;j++){let e=adj[u][j];if(e.c>0&&!p[e.v]){p[e.v]=[u,j];Q.push(e.v)}}}if(!p[t])break;let f=Infinity;for(let v=t;v!==s;){let [u,j]=p[v];f=Math.min(f,adj[u][j].c);v=u}for(let v=t;v!==s;){let [u,j]=p[v],e=adj[u][j];e.c-=f;adj[v][e.rev].c+=f;v=u}flow+=f}
 assert(flow===need,'lower-bounded circulation infeasible');
 return A.map((a,i)=>a[3]-refs[i].c)
}

let totals={graphs:0,dicuts:0,canonical:0,arcs:0,peel:0,chordal:0};for(let t=0;t<4000;t++){let m=2+rnd(6),T=[];for(let i=1;i<m;i++){let j=rnd(i);T.push(rnd(2)?[i,j]:[j,i])}let b=Array.from({length:m},()=>rnd(3)),b2=b.map(x=>Math.max(1,x));for(let mode of [false,true]){let a=mode?b:b2;if(a.reduce((x,y)=>x+y,0)>12)continue;let out=test(T,a,mode);if(out){totals.graphs++;for(let k of ['dicuts','canonical','arcs','peel','chordal'])totals[k]+=out[k]}}}console.log(JSON.stringify(totals));

