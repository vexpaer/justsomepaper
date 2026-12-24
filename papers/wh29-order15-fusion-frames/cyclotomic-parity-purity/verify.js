// Independent exact ordered-pair orbit classification.
function audit(p,gens){
 const mod=x=>(x%p+p)%p,act=(g,u)=>[mod(g[0]*u[0]+g[1]*u[1]),mod(g[2]*u[0]+g[3]*u[1])],id=u=>u[0]*p+u[1];
 let seen=new Set([0]),orbs=[];
 for(let i=1;i<p*p;i++){if(seen.has(i))continue;let orb=[[Math.floor(i/p),i%p]];seen.add(i);for(let j=0;j<orb.length;j++)for(let g of gens){let v=act(g,orb[j]);if(!seen.has(id(v)))seen.add(id(v)),orb.push(v)}orbs.push(orb)}
 let n=orbs.length,q=1+(p-1)/2,C=Array.from({length:q},()=>Array.from({length:n},()=>new Int32Array(n)));
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)for(let u of orbs[i])for(let v of orbs[j]){let r=mod(u[0]*v[1]-u[1]*v[0]);if(r>=q)continue;C[r][i][j]++}
 let x=new Int32Array(n).fill(1),Y=C.map(m=>m.map(row=>row.reduce((a,b)=>a+b,0))),z=Y.map(y=>y.reduce((a,b)=>a+b,0));
 let hist={},num=0,k=n;
 for(let mask=0;mask<2**(n-1);mask++){if(mask){let i=31-Math.clz32(mask&(-mask)),a=x[i],delta=-2*a;for(let r=0;r<q;r++){z[r]+=2*delta*Y[r][i]+4*C[r][i][i];for(let j=0;j<n;j++)Y[r][j]+=delta*C[r][j][i]}x[i]=-a;k-=a}if(z.slice(2).every(v=>v===z[1])){num+=2;for(let w of [k,n-k]){let key=w+","+ (z[0]-z[1]);hist[key]=(hist[key]||0)+1}}}
 return {p,n,num,hist,compatible:Object.entries(hist).filter(([key])=>{let k=+key.split(",")[0],s=orbs[0].length*(2*k-n);return mod(s)==1||mod(s)==p-1})}
}
let out=[audit(7,[[0,6,1,0]]),audit(11,[[0,10,1,0],[1,3,3,10]]),audit(13,[[5,0,0,8],[0,1,12,0]]),audit(17,[[9,0,0,2],[0,1,16,0]]),audit(17,[[9,0,0,2],[0,3,11,0]])];
if(out.map(x=>x.num).join(",")!=="112,8,1448,24,24")throw Error("count mismatch");
console.log(JSON.stringify(out));
