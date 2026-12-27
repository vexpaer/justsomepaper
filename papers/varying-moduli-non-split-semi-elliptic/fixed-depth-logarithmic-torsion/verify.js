
function run(){
const assert=(x)=>{if(!x)throw Error("assert")};const prime=n=>{for(let d=2;d*d<=n;d++)if(n%d===0)return false;return n>=2};const next=n=>{while(!prime(n))n++;return n};
function chain(k){let values=[0n,1n],steps=[];for(let bit of k.toString(2).slice(1)){let a=values.length-1;values.push(2n*values[a]);steps.push([a,values.length-1,a]);if(bit==="1"){a=values.length-1;values.push(values[a]+1n);steps.push([a,values.length-1,1])}}assert(values.at(-1)===k);return [values.length-1,steps]}
function leaf(block,idx,p){return [Math.floor(block/p)+p*Math.floor(idx/p),block%p+p*(idx%p)]}
function crt(a,b,A,B){for(let v=a;v<A*B;v+=A)if(v%B===b)return v;throw Error("CRT")}
function build(ks){let plans=ks.map(chain),p=next(Math.ceil(Math.sqrt(Math.max(2*ks.length,...plans.map(([v])=>v+1))))),q=next(Math.max(p+1,Math.ceil(Math.sqrt(plans.reduce((s,[v])=>s+2*v,0))))),A=p*p,B=q*q,n=A*B,rows=[],cols=[],blocks=[],offset=0;
for(let t=0;t<plans.length;t++){let [v,steps]=plans[t],r0=rows.length,c0=cols.length,X=Array.from({length:v+1},(_,i)=>leaf(2*t,i,p)),W=Array.from({length:v+1},(_,i)=>leaf(2*t+1,i,p)),z0=[0,0];cols.push(...X.slice(1).map(x=>[x,z0,1,B]),...W.slice(1).map(u=>[u,z0,1,B]));
for(let [a,b,d] of [...Array.from({length:v},(_,i)=>[0,i+1,i+1]),...steps]){let y0=leaf(offset,0,q),y1=leaf(offset++,1,q);rows.push([X[a],y1],[X[b],y0],[W[0],y1],[W[d],y0]);cols.push([z0,y1,A,1],[X[0],y0,p,q],[W[0],y0,p,q])}let z=leaf(offset++,0,q);rows.push([X[0],z],[X[v],z]);cols.push([X[0],z,p,q]);assert(rows.length-r0===cols.length-c0);blocks.push([r0,rows.length,c0,cols.length])}
assert(new Set(rows.map(x=>JSON.stringify(x))).size===rows.length&&new Set(cols.map(x=>JSON.stringify(x))).size===cols.length&&rows.length===cols.length);
let rc=rows.map(([x,y])=>x.map((v,i)=>crt(v,y[i],A,B))),cc=cols.map(([x,y,d,e])=>[x.map((v,i)=>crt(v,y[i],A,B)),d*e]);let M=rows.map(([x,y],i)=>cols.map(([u,v,d,e],j)=>{let a= Number(x.every((a,b)=>(a-u[b])%(A/d)===0)&&y.every((a,b)=>(a-v[b])%(B/e)===0));let [z,m]=cc[j];assert(a===Number(rc[i].every((a,b)=>(a-z[b])%(n/m)===0)));return BigInt(a)}));
for(let t=0;t<blocks.length;t++){let [a,b,c,d]=blocks[t];for(let i=a;i<b;i++)for(let j=0;j<M.length;j++)if(j<c||j>=d)assert(M[i][j]===0n);let N=M.slice(a,b).map(r=>r.slice(c,d));while(N.length>1){let ij;for(let i=0;i<N.length&&!ij;i++)for(let j=0;j<N.length;j++)if(N[i][j]===1n||N[i][j]===-1n){ij=[i,j];break}assert(ij);let [i,j]=ij,pivot=N[i][j];for(let s=0;s<N.length;s++)if(s!==i){let f=N[s][j]*pivot;for(let u=0;u<N.length;u++)N[s][u]-=f*N[i][u]}N.splice(i,1);for(let r of N)r.splice(j,1)}assert(N[0][0]===ks[t]||N[0][0]===-ks[t])}
return {p,q,rows:rows.length,comparisons:rows.length**2}}
let checks=0,entries=0,all=[];for(let ks of [...Array.from({length:63},(_,i)=>[BigInt(i+2)]),...[ [2,3],[4,6],[2,2,5],[8,12,18],[37,101],[256],[1009],[65535],[123456789]].map(a=>a.map(BigInt))]){let a=build(ks);checks++;entries+=a.comparisons;all.push({ks:ks.map(String),...a})}return {checks,entries,last:all.slice(-10)}
}
console.log(JSON.stringify(run()))

