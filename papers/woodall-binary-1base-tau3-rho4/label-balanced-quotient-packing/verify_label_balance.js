// Exact coset quotient construction and Robbins orientation audit.
function check(x){if(!x)throw Error("fail");++checks}
let checks=0,instances=0,connected=0,multi=0,nonNormal=0,seed=129301;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
function group(n){
 const perms=[];function gen(pre,rest){if(!rest.length){perms.push(pre);return}for(let i=0;i<rest.length;i++)gen([...pre,rest[i]],rest.filter((_,j)=>i!==j))}
 gen([],Array.from({length:n},(_,i)=>i));let ix=new Map(perms.map((p,i)=>[p.join(),i])),mul=perms.map(a=>perms.map(b=>ix.get(b.map(i=>a[i]).join()))),N=perms.length;
 function close(gens){let a=new Set([0]),q=[0];for(let i=0;i<q.length;i++)for(let g of gens){let z=mul[q[i]][g];if(!a.has(z)){a.add(z);q.push(z)}}return q.sort((x,y)=>x-y)}
 let sub=new Map();for(let i=0;i<N;i++)for(let j=0;j<N;j++){let a=close([i,j]);sub.set(a.join(),a)}
 function cosets(K){let m=Array(N).fill(-1),k=0;for(let i=0;i<N;i++)if(m[i]<0){for(let h of K)m[mul[i][h]]=k;k++}return [m,k]}
 return {N,mul,sub:[...sub.values()],cosets}
}
function strong(n,edges,allow){let adj=Array.from({length:n},()=>[]);for(let i=0;i<edges.length;i++){let [u,v]=edges[i];adj[u].push(v);if(allow(i))adj[v].push(u)}let reach=(a)=>{let q=[0],s=new Set(q);for(let i=0;i<q.length;i++)for(let v of a[q[i]])if(!s.has(v)){s.add(v);q.push(v)}return s.size===n};let rev=Array.from({length:n},()=>[]);for(let u=0;u<n;u++)for(let v of adj[u])rev[v].push(u);return reach(adj)&&reach(rev)}
function orient(n,edges){let adj=Array.from({length:n},()=>[]);for(let i=0;i<edges.length;i++){let [u,v]=edges[i];adj[u].push([v,i]);adj[v].push([u,i])}let d=Array(n).fill(-1),low=d.slice(),time=0,o=Array(edges.length).fill(-1);
 function dfs(u,par){d[u]=low[u]=time++;for(let[v,i]of adj[u])if(i!==par){if(d[v]<0){o[i]=u;dfs(v,i);low[u]=Math.min(low[u],low[v]);check(low[v]<=d[u])}else {low[u]=Math.min(low[u],d[v]);if(o[i]<0)o[i]=u}}}
 for(let u=0;u<n;u++)if(d[u]<0)dfs(u,-1);check(o.every(x=>x>=0));return o
}
for(let ns of [3,4,5]){const G=group(ns),N=G.N,sub=G.sub.filter(K=>K.length>=2);for(let z=0;z<240;z++){
 let B=z%3===0?3:1,k=2+rng(4),K=Array.from({length:2*B},()=>sub[rng(sub.length)]),parts=K.map(G.cosets),offset=[],V=0;for(let[,n]of parts){offset.push(V);V+=n}
 let edges=[],cls=[],deg=Array.from({length:k},()=>Array(V).fill(0));
 for(let j=0;j<k;j++){
  let perm=Array.from({length:B},(_,i)=>i);for(let i=B-1;i>0;i--){let t=rng(i+1);[perm[i],perm[t]]=[perm[t],perm[i]]}
  let es=[];for(let a=0;a<B;a++){let b=B+perm[a],g=rng(N);for(let p=0;p<N;p++){let u=offset[a]+parts[a][0][p],v=offset[b]+parts[b][0][G.mul[p][g]];es.push([u,v]);deg[j][u]++;deg[j][v]++}}
  let o=orient(V,es);for(let i=0;i<es.length;i++){cls.push(2*j+(o[i]===es[i][0]?0:1));edges.push(es[i])}
 }
 instances++;if(B>1)multi++;for(let j=1;j<k;j++)for(let v=0;v<V;v++)check(deg[j][v]===deg[0][v]);
 if(!strong(V,edges,()=>true))continue;connected++;for(let c=0;c<2*k;c++)check(strong(V,edges,i=>cls[i]===c));
 let sMin=Math.min(...deg[0]);if(V<=18){let tau=Infinity;for(let mask=1;mask<(1<<V)-1;mask++){let good=true,count=0,counts=Array(k).fill(0);for(let e=0;e<edges.length;e++){let[u,v]=edges[e],a=(mask>>u)&1,b=(mask>>v)&1;if(!a&&b){good=false;break}if(a&&!b){count++;counts[cls[e]>>1]++}}if(good){tau=Math.min(tau,count);check(counts.every(c=>c===counts[0]));check(count>=k*sMin)}}check(tau===k*sMin)}
 }}
console.log({checks,instances,connected,multi});
