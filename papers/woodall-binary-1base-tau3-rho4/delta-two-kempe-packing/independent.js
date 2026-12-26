const test=()=>{
let seed=20261226; const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}; const rand=(arr)=>arr[rnd(arr.length)];
function maximal(H,p,q) {
  let b=new Map;
  for(let i=0;i<p;i++){let B=[];for(let j=0;j<q;j++)if(H[i][j])B.push(j);
    if(!B.length)continue;
    let A=[];for(let k=0;k<p;k++)if(B.every(j=>H[k][j]))A.push(k);
    let BB=[];for(let j=0;j<q;j++)if(A.every(i=>H[i][j]))BB.push(j);
    b.set(A.join(",")+"|"+BB.join(","),[new Set(A),new Set(BB)]);
  }
  for(let j=0;j<q;j++){let A=[];for(let i=0;i<p;i++)if(H[i][j])A.push(i);
    if(!A.length)continue;
    let B=[];for(let k=0;k<q;k++)if(A.every(i=>H[i][k]))B.push(k);
    let AA=[];for(let i=0;i<p;i++)if(B.every(j=>H[i][j]))AA.push(i);
    b.set(AA.join(",")+"|"+B.join(","),[new Set(AA),new Set(B)]);
  }
  return [...b.values()];
}
function generate(p,q,d,c4) {
 const H=Array.from({length:p},()=>Array(q).fill(false));let rs=Array(p).fill(0),cs=Array(q).fill(0);let E=[];
 for(let i=0;i<p;i++)for(let j=0;j<q;j++)E.push([i,j]);
 for(let k=E.length-1;k>0;k--){let t=rnd(k+1);[E[k],E[t]]=[E[t],E[k]]}
 for(let [i,j] of E){
    if(rs[i]>=d||cs[j]>=d||rnd(11)<2)continue;
    if(c4&&H.some((r,k)=>k!==i&&r[j]&&r.some((val,t)=>t!==j&&val&&H[i][t])))continue;
    H[i][j]=true;rs[i]++;cs[j]++;
 } return H;
}
function audit(p,q,d,c4, n){
let stats={generated:0,flips:0,badCuts:0,pathChecks:0,pairs:0,tight:0,fullColorings:0,failed:0}; 
for(let t=0;t<n;t++) {
 let H=generate(p,q,d,c4),M=maximal(H,p,q);if(!M.length)continue;
 let [A0,B0]=rand(M);let ss=[],ts=[];
 for(let i=0;i<p;i++){let k=1+rnd(3);while(k--)ss.push(i)}
 for(let j=0;j<q;j++){let k=1+rnd(3);while(k--)ts.push(j)}
 let S=ss.length,T=ts.length, all=[],cross=[],allS=Array.from({length:S},()=>[]),allT=Array.from({length:T},()=>[]),crS=Array.from({length:S},()=>[]),crT=Array.from({length:T},()=>[]);
 for(let u=0;u<S;u++)for(let v=0;v<T;v++)if(!H[ss[u]][ts[v]]){let E=[u,v];all.push(E); allS[u].push(E);allT[v].push(E);if(A0.has(ss[u])!==B0.has(ts[v])){cross.push(E);crS[u].push(E);crT[v].push(E)}}
 if(crS.some(x=>!x.length)||crT.some(x=>!x.length))continue;
 let E=[]; let seen=new Set;function add([u,v],c){let key=[u,v,c].join(",");if(!seen.has(key)||rnd(3)===0){seen.add(key);E.push([u,v,c])}}
 for(let u=0;u<S;u++)add(rand(crS[u]),0);for(let v=0;v<T;v++)add(rand(crT[v]),0);
 // choose blue ensuring vertices and dense enough support. target exact cap often choose blue cross for uncovered
 let in0=([u,v])=>!A0.has(ss[u])&&!B0.has(ts[v]);let available=all.filter(in0);
 if(available.length<2)continue;
 let e1=rand(available),e2=rand(available);add(e1,1);add(e2,1);
 for(let u=0;u<S;u++)if(!E.some(e=>e[0]===u&&e[2]===1))add(rand(crS[u]),1);
 for(let v=0;v<T;v++)if(!E.some(e=>e[1]===v&&e[2]===1))add(rand(crT[v]),1);
 if(t%2)for(let k=0;k<rnd(15);k++) add(rand(all),1);
 let ca=E.map((e,i)=>in0(e)?i:-1).filter(i=>i>=0);
 if(ca.length<2)continue;
 stats.generated++; if(ca.length===2)stats.tight++;
 let es=Array.from({length:S},()=>[]),et=Array.from({length:T},()=>[]);E.forEach(([u,v,c],i)=>{es[u].push(i);et[v].push(i)});
 const edgesFor=M.map(([A,B])=>E.map(([u,v,c],i)=>!A.has(ss[u])&&!B.has(ts[v])?i:-1).filter(i=>i>=0)).filter(a=>a.length>=2);
 function bad(color){let a=0;for(let C of edgesFor){let mask=0;for(let i of C)mask|=1<<color[i];if(mask!==3)a++}return a}
 let color=E.map(e=>e[2]), init=bad(color);stats.badCuts+=init;
 function path(start,side){let v=start,rm=1,F=[],V=new Set;while(true){let idx=side?et[v]:es[v], removed=idx.filter(i=>color[i]===rm);if(removed.length>=2)return F;if(removed.length!==1)throw Error("removed degree");let kk=idx.find(i=>color[i]!==rm);if(kk==null)throw Error("other degree");let key=side+":"+v;if(V.has(key))throw Error("cycle");V.add(key);F.push(kk);v=E[kk][side?0:1];side^=1;rm^=1}}
 let used=new Set;let hasImprove=false;
 for(let ei of ca){let [u,v]=E[ei],F=[ei,...path(u,0),...path(v,1)];if(new Set(F).size!==F.length)throw Error("same path repeat");for(let f of F){if(used.has(f))throw Error("flip overlap");used.add(f)}
    let c=[...color];for(let f of F)c[f]^=1;stats.flips++;stats.pathChecks+=F.length;
    for(let I of [...es,...et])if(!I.some(i=>c[i]===0)||!I.some(i=>c[i]===1))throw Error("vertex lost");
    for(let C of edgesFor)if(C.some(i=>color[i]===0)&&!C.some(i=>c[i]===0))throw Error("new red bad");
    if(bad(c)<init)hasImprove=true;
 }
 stats.pairs+=ca.length*(ca.length-1)/2;
 if(!hasImprove){stats.failed++;throw Error("no progress p="+p+" q="+q+" d="+d+" c4="+c4)}
}
return stats;
}
let res=[];for(let d=2;d<=7;d++)res.push({d,c4:true,...audit(2*d+2,2*d+2,d,true,1000)});
res.push({d:2,c4:false,...audit(7,7,2,false,4000)});return res;
};
console.log(JSON.stringify(test(),null,2));
