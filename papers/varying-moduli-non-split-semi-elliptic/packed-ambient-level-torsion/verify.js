
function binary(k){k=BigInt(k);let s=k.toString(2),v=[1n],adds=[];for(let c of s.slice(1)){let a=v.length-1;adds.push([a,a,v.length]);v.push(v[a]*2n);if(c==='1'){a=v.length-1;adds.push([a,0,v.length]);v.push(v[a]+1n)}}if(v.at(-1)!==k)throw Error("chain");return {v,adds}}
function build(ks,p,q){let P=p*p,Q=q*q,cap=Math.min(P-1,Math.floor(Q/3)),xb=[],ub=[],parts=[],rels=[],terms=[],strips=[],rows=[],boxes=[],serial=0;
function xblock(count){let b=xb.at(-1);if(!b||b.next+count>cap+1){b={id:xb.length,next:1};xb.push(b)}return b}
function X(b,part){let v={b:b.id,l:b.next++,part,id:serial++};strips.push({type:"X",v,part});return v}
for(let t=0;t<ks.length;t++){let {v,adds}=binary(ks[t]),o=v.map(()=>[]),addData=[];for(let [a,d,b] of adds){let block=xblock(3),x=X(block,t),y=X(block,t),z=X(block,t);o[a].push(x);o[d].push(y);o[b].push(z);addData.push({x,y,z})}let k=X(xblock(1),t);o.at(-1).push(k);terms.push({x:k,part:t});parts.push({o,addData,L:v.length,part:t})}
function U(part){let b=ub.at(-1);if(!b||b.next===cap+1){b={id:ub.length,next:1};ub.push(b)}let v={b:b.id,l:b.next++,part,id:serial++};strips.push({type:"U",v,part});return v}
function copy(x,u){rels.push({a:{b:x.b,l:0},b:x,u,part:x.part})}
for(let {o,addData,part} of parts){for(let {x,y,z} of addData){let u=U(part);copy(y,u);rels.push({a:x,b:z,u,part})}for(let list of o)for(let i=1;i<list.length;i++){let u=U(part);copy(list[i-1],u);copy(list[i],u)}}
let Xn=xb.length,Un=ub.length;if(Xn+Un>P)return null;
for(let r of rels)r.u.b+=0; // U block label transformed at coordinate conversion, avoid modifying repeated variables

let used=Array.from({length:Xn+Un+terms.length},()=>new Map),next=[];
function put(e,c){for(let x of e.ends){if(used[x].has(c))throw Error("color collision");used[x].set(c,e)}e.c=c}
function paint(e,ends){e.ends=ends;let [u,v]=ends,a=0,b=0;while(used[u].has(a))a++;while(used[v].has(b))b++;if(a>=Q||b>=Q)return false;if(a===b){put(e,a);return true}
let path=[],x=u,z=b;while(used[x].has(z)){let f=used[x].get(z);path.push(f);x=f.ends[0]===x?f.ends[1]:f.ends[0];z=z===a?b:a}
if(x===v||path.some(f=>f.ends.includes(v)))throw Error("alternating path parity");let old=path.map(f=>f.c);for(let i=0;i<path.length;i++)for(let x of path[i].ends)used[x].delete(old[i]);for(let i=0;i<path.length;i++)put(path[i],old[i]===a?b:a);put(e,b);return true}
for(let r of rels)if(!paint(r,[r.a.b,Xn+r.u.b]))return null;
for(let i=0;i<terms.length;i++)if(!paint(terms[i],[terms[i].x.b,Xn+Un+i]))return null;
for(let r of rels){next[r.c]??=1;r.y=next[r.c]++}
let colors=used.flatMap(s=>[...s.keys()]);let number=1+Math.max(...colors);if(number>Q||next.some(n=>n>Q))return null;
let coords=(b,l,r)=>[b%r+r*(l%r),Math.floor(b/r)+r*Math.floor(l/r)];
let A=(x,u=false)=>coords(x.b+(u?Xn:0),x.l,p),B=(c,y)=>coords(c,y,q);
let crt=(a,b)=>{let x=a;while(x%Q!==b)x+=P;return x};
let pt=(a,b)=>[crt(a[0],b[0]),crt(a[1],b[1])],zero=[0,0],n=P*Q;
function col(a,b,m,part){boxes.push({pt:pt(a,b),m,part})}
function row(a,b,part){rows.push({pt:pt(a,b),part})}
for(let {type,v,part} of strips)col(A(v,type==="U"),zero,Q,part)
for(let r of rels){let a=A(r.a),b=A(r.b),u=A(r.u,true),u0=A({b:r.u.b,l:0},true),y0=B(r.c,0),y1=B(r.c,r.y);col(zero,y1,P,r.part);col(a,y0,p*q,r.part);col(u,y0,p*q,r.part);row(a,y1,r.part);row(b,y0,r.part);row(u0,y1,r.part);row(u,y0,r.part)}
for(let t of terms){let a=A(t.x),a0=A({b:t.x.b,l:0}),y0=B(t.c,0);col(a,y0,p*q,t.part);row(a0,y0,t.part);row(a,y0,t.part)}
if(rows.length!==boxes.length||rows.length!==24*parts.reduce((z,p)=>z+p.L,0)-22*ks.length)throw Error("size");
let rowKey=new Set,boxKey=new Set;for(let r of rows){let k=r.pt.join();if(rowKey.has(k))throw Error("duplicate row");rowKey.add(k)}for(let c of boxes){let k=[c.m,...c.pt.map(a=>a%(n/c.m))].join();if(boxKey.has(k))throw Error("duplicate column");boxKey.add(k)}
let M=rows.map(r=>new Map);let entries=0;for(let i=0;i<rows.length;i++)for(let j=0;j<boxes.length;j++){let r=rows[i],b=boxes[j],d=n/b.m;entries++;if((r.pt[0]-b.pt[0])%d===0&&(r.pt[1]-b.pt[1])%d===0){if(r.part!==b.part)throw Error("cross part");M[i].set(j,1n)}}
let active=M.map((_,i)=>i),pivots=0;
while(true){let ri=-1,cj=-1,s=0n;for(let i of active){for(let [j,v] of M[i])if(v===1n||v===-1n){ri=i;cj=j;s=v;break}if(ri!==-1)break}if(ri===-1)break;active=active.filter(i=>i!==ri);for(let i of active){let v=M[i].get(cj);if(v===undefined)continue;for(let [j,z] of M[ri]){let w=(M[i].get(j)??0n)-v*s*z;if(w===0n)M[i].delete(j);else M[i].set(j,w)}}pivots++}
let rem=active.map(i=>{if(M[i].size!==1)throw Error("not diagonal");return [...M[i].values()][0]});rem=rem.map(v=>v<0?-v:v).sort((a,b)=>a<b?-1:a>b?1:0);let expected=ks.map(BigInt).sort((a,b)=>a<b?-1:a>b?1:0);if(rem.join()!=expected.join())throw Error("bad cokernel");return {ks:ks.map(String),L:parts.reduce((z,p)=>z+p.L,0),p,q,n,h:rows.length,Xn,Un,colors:number,maxLeaves:Math.max(...next.filter(Boolean)),pivots,entries,rem:rem.map(String)}
}


let checks=[];for(let k=2;k<=35;k++)checks.push(build([k],5,7));for(let ks of [[2,3],[4,8,12],[7,11,13],[2,2,2,2,2],[6,10,15,21],[123,456,789],[123456789],[2,3,123456789]])checks.push(build(ks,5,7)??build(ks,7,11));checks.push(build([123456789012345678901234567890123456789n],7,13)??build([123456789012345678901234567890123456789n],11,17));if(checks.some(x=>!x))throw Error("packing failed");console.log(JSON.stringify({tests:checks.length,entries:checks.reduce((a,b)=>a+b.entries,0),checks},null,2));
