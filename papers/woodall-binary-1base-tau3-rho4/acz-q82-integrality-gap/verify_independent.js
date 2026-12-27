#!/usr/bin/env node
"use strict";
// Independent integer audit: constructs the base block families from formulas,
// not from the primary Python verifier. Node.js standard library only.
const assert = require("node:assert/strict");
const lists = n => Array.from({length:n}, (_,i)=>i);
const tuples = n => lists(3**n).map(q=>lists(n).map(i=>Math.floor(q/3**i)%3));
const configs = [
 ["22",[1,-1,0]],["22",[-1,1,0]],["22",[0,0,0]],
 ["11",[1,-1,0]],["11",[-1,1,0]],["11",[0,0,0]],
 ["12",[0,0,1]],["21",[0,0,-1]]
];
let checks=0, solutions=0, branches=0;
for(const [kind,b] of configs){
 const N=kind==="12"?4:kind==="21"?5:3, e=kind==="21"?2:1;
 const os=kind[1]==="2"?[0,1]:[0], ins=kind[0]==="2"?[0,1]:[0];
 const Q=kind==="21"?[[0,2],[3,4],[1]]:kind==="12"?[[2],[3],[0,1]]:
   b[0]===1?[[0,1],[],[2]]:b[0]===-1?[[],[0,1],[2]]:[[0],[1],[2]];
 const A=[];
 for(let k=1;k<=2;k++){
   for(let s=0;s<N;s++)A.push([s,(s+k)%N]);
   const q=kind==="21"?(k===1?[0,2]:[3,4]):kind==="12"?[k+1]:[k];
   q.forEach((v,j)=>A.push([v,N+j]));
 }
 if(kind==="21"){
   for(let s=2;s<N;s++)A.push([s,s]);
   A.push([1,N],[1,N+1]);
 } else {
   A.push([0,N]);
   for(let s=kind==="22"?2:1;s<N;s++)A.push([s,s]);
 }
 assert.equal(new Set(A.map(String)).size,A.length);
 for(const out of tuples(os.length)) for(const inn of tuples(ins.length)){
   if(b.some((z,c)=>z!==out.filter(x=>x===c).length-inn.filter(x=>x===c).length))continue;
   checks++;
   const S=lists(N).map(s=>lists(3).map(c=>1+Number(Q[c].includes(s))));
   const T=lists(N+e).map(()=>[1,1,1]);
   os.forEach((s,i)=>S[s][out[i]]--); ins.forEach((t,i)=>T[t][inn[i]]--);
   const C=Array(A.length).fill(-1);
   function recurse(left){
     branches++;
     if(!left){assert(S.flat().every(x=>x===0));assert(T.flat().every(x=>x===0));return true;}
     let idx=-1, opts=null;
     for(let i=0;i<A.length;i++)if(C[i]<0){
       const [s,t]=A[i],x=lists(3).filter(c=>S[s][c]>0&&T[t][c]>0);
       if(opts===null||x.length<opts.length){idx=i;opts=x;if(!x.length)break;}
     }
     for(const c of opts){
       const [s,t]=A[idx]; C[idx]=c; S[s][c]--; T[t][c]--;
       if(recurse(left-1))return true;
       S[s][c]++; T[t][c]++; C[idx]=-1;
     }
     return false;
   }
   const i=A.findIndex(([s,t])=>s===N-1&&t===0);
   const j=A.findIndex(([s,t])=>s===N-1&&t===1);
   let found=false;
   for(let c=0;c<3&&!found;c++)for(let d=0;d<3&&!found;d++)if(
     c!==d&&S[N-1][c]>0&&S[N-1][d]>0&&T[0][c]>0&&T[1][d]>0
   ){
     C[i]=c; C[j]=d; S[N-1][c]--; S[N-1][d]--; T[0][c]--; T[1][d]--;
     found=recurse(A.length-2);
     if(!found){S[N-1][c]++;S[N-1][d]++;T[0][c]++;T[1][d]++;C[i]=C[j]=-1;}
   }
   assert(found,JSON.stringify({kind,b,out,inn}));
   solutions++;
 }
}
assert.equal(checks,46);assert.equal(solutions,46);assert.equal(branches,491);
console.log("Independent CSP: "+solutions+"/"+checks+" boundary assignments, "+branches+" search nodes PASS.");

// Skeleton, fixed cross sets, and exact directed reachability of reorientations.
const E=[[0,2],[0,8],[1,4],[1,6],[2,3],[3,0],[3,4],[4,5],
         [5,1],[5,8],[6,7],[7,1],[7,2],[8,9],[9,0],[9,6]];
const P0=[[0,2],[2,3],[3,4],[4,5],[5,1]];
const P0p=[[0,8],[8,9],[9,6],[6,7],[7,1]];
const P1=[[1,4],[4,5],[5,8],[8,9],[9,0]];
const P1p=[[1,6],[6,7],[7,2],[2,3],[3,0]];
const deleted=[[0,2],[2,3],[3,0],[1,4],[4,5],[5,1]];
const has=(set,e)=>set.some(f=>String(f)===String(e));
const C2=E.filter(e=>!has(deleted,e));
function reached(arcs){
 const vis=new Set([0]),queue=[0];
 for(let q=0;q<queue.length;q++)for(const [u,v] of arcs)
   if(u===queue[q]&&!vis.has(v)){vis.add(v);queue.push(v);}
 return vis;
}
function sc(arcs){
 return reached(arcs).size===10&&reached(arcs.map(([u,v])=>[v,u])).size===10;
}
assert(sc(E));
for(const C of [P0,P1,C2]){
 const reorient=E.map(e=>has(C,e)?[e[1],e[0]]:e);
 assert(sc(reorient));
}
console.log("Three prescribed skeleton reorientations: strongly connected PASS.");

function paths(s,t){
 const out=[];
 function dfs(u,visited,es){
   if(u===t){out.push(es);return;}
   for(const e of E)if(e[0]===u&&!visited.has(e[1]))
     dfs(e[1],new Set([...visited,e[1]]),[...es,e]);
 }
 dfs(s,new Set([s]),[]);
 return out;
}
const R0=paths(0,1),R1=paths(1,0);
assert.equal(R0.length,4);assert.equal(R1.length,4);
for(const A of R0)for(const B of R1)assert(A.some(e=>has(B,e)));
const flow=E.map(e=>{
 const a=Number(has(P0,e))+Number(has(P0p,e));
 const b=Number(has(P1,e))+Number(has(P1p,e));
 return [a,b,2-a-b];
});
const bal=[[1,-1,0],[-1,1,0],[0,0,-1],[0,0,1],[0,0,-1],[0,0,1],
           [0,0,-1],[0,0,1],[0,0,-1],[0,0,1]];
for(const v of lists(10))for(const c of lists(3)){
 let n=0;
 E.forEach(([a,b],i)=>{n+=(Number(a===v)-Number(b===v))*flow[i][c]});
 assert.equal(n,2*bal[v][c]);
}
assert(flow.every(x=>x.every(y=>[0,1,2].includes(y))&&x.reduce((a,b)=>a+b,0)===2));
console.log("4 x 4 path pairs intersect; exact twice-scaled fraction flow PASS.");

// Verify independent individual cross-set balances and local completion existence.
// The other colors may be chosen separately at each block.
for(const [c,C] of [[0,P0],[1,P1],[2,C2]]){
 for(const v of lists(10)){
  const o=E.filter(e=>e[0]===v),i=E.filter(e=>e[1]===v);
  let ok=false;
  for(const out of tuples(o.length))for(const inn of tuples(i.length)){
    if(out.some((z,j)=>(z===c)!==has(C,o[j])))continue;
    if(inn.some((z,j)=>(z===c)!==has(C,i[j])))continue;
    if(lists(3).every(k=>out.filter(x=>x===k).length-inn.filter(x=>x===k).length===bal[v][k]))ok=true;
  }
  assert(ok);
 }
}
console.log("30 independent cross-set/local-balance completions PASS.");

// Exhaustive control of the capacity-one splitting reduction on every loopless
// digraph with four vertices whose terminals 0 and 1 are in a common SCC.
function pathSets(arcs,s,t){
 const adj={}; for(let k=0;k<arcs.length;k++){let [a,b]=arcs[k];(adj[a]??=[]).push([b,k]);}
 const out=[];
 function rec(v,seen,path,es){
  if(v===t){out.push([path.slice(),es.slice()]);return;}
  for(const [w,k] of adj[v]??[])if(!seen.has(w)){
    seen.add(w);path.push(w);es.push(k);rec(w,seen,path,es);es.pop();path.pop();seen.delete(w);
  }
 }
 rec(s,new Set([s]),[s],[]);
 return out;
}
function simpleCycle(a,s,t){
 const p=pathSets(a,s,t),q=pathSets(a,t,s);
 return p.some(([p])=>q.some(([q])=>p.slice(1,-1).every(v=>!q.slice(1,-1).includes(v))));
}
function disjointEDP(a,s,t){
 const p=pathSets(a,s,t),q=pathSets(a,t,s);
 return p.some(([,e])=>q.some(([,f])=>e.every(k=>!f.includes(k))));
}
function split(a,n){
 let id=0;const A=[],incoming=Array.from({length:n},()=>[]),outgoing=Array.from({length:n},()=>[]);
 for(let k=0;k<a.length;k++){const [u,v]=a[k];outgoing[u].push(k);incoming[v].push(k);}
 const il=new Map(),ol=new Map(),term=[];
 function fan(keys,leaves,inward){
  let cur=keys.map(k=>{const leaf=id++;leaves.set(k,leaf);return leaf;});
  while(cur.length>1){
   const nxt=[];
   for(let i=0;i<cur.length;i+=2){
    if(i+1===cur.length){nxt.push(cur[i]);continue;}
    const p=id++;
    A.push(inward?[cur[i],p]:[p,cur[i]],inward?[cur[i+1],p]:[p,cur[i+1]]);
    nxt.push(p);
   }
   cur=nxt;
  }
  return cur[0];
 }
 for(let v=0;v<n;v++){
  const a=fan(incoming[v],il,true),b=fan(outgoing[v],ol,false);
  if(v<2){term[v]=id++;A.push([a,term[v]],[term[v],b]);}
  else A.push([a,b]);
 }
 for(let i=0;i<a.length;i++)A.push([ol.get(i),il.get(i)]);
 return [A,term,id];
}
function vis(arcs,s){
 let q=[s],seen=new Set(q);
 for(let k=0;k<q.length;k++)for(const [u,v] of arcs)if(u===q[k]&&!seen.has(v)){seen.add(v);q.push(v)}
 return seen;
}
let controls=0,positive=0,negative=0;
const complete=[];
for(let u=0;u<4;u++)for(let v=0;v<4;v++)if(u!==v)complete.push([u,v]);
for(let mask=0;mask<2**complete.length;mask++){
 let E=complete.filter((_,k)=>mask&(1<<k));
 const from=vis(E,0),to=vis(E.map(([u,v])=>[v,u]),0);
 if(!from.has(1)||!to.has(1))continue;
 const scc=[...from].filter(v=>to.has(v)).sort((a,b)=>a-b);
 E=E.filter(([u,v])=>scc.includes(u)&&scc.includes(v)).map(([u,v])=>[scc.indexOf(u),scc.indexOf(v)]);
 const want=simpleCycle(E,0,1);
 const [A,[a,b],N]=split(E,scc.length);
 assert.equal(vis(A,a).size,N); assert.equal(vis(A.map(([u,v])=>[v,u]),a).size,N);
 for(let v=0;v<N;v++){
  const d=A.filter(e=>e[1]===v).length,k=A.filter(e=>e[0]===v).length;
  assert(d>=1&&d<=2&&k>=1&&k<=2);
 }
 assert.equal(A.filter(e=>e[0]===a).length,1);assert.equal(A.filter(e=>e[1]===a).length,1);
 assert.equal(A.filter(e=>e[0]===b).length,1);assert.equal(A.filter(e=>e[1]===b).length,1);
 assert.equal(disjointEDP(A,a,b),want);
 controls++;if(want)positive++;else negative++;
}
console.log("Exhaustive four-vertex input digraph splitting: "+controls+" SCC-eligible graphs, "+positive+" YES, "+negative+" NO, all equivalent PASS.");

