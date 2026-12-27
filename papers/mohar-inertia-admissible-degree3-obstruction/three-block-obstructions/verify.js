function run(q,s,sizes,pairs=0){
const pop=x=>{let k=0;for(;x;x&=x-1)k++;return k};
let starts=[0];for(let d of sizes)starts.push(starts.at(-1)+d);
function key(x){let a=sizes.map((d,i)=>pop((x>>starts[i])&((1<<d)-1)));if(pairs){let ps=Array.from({length:pairs},(_,i)=>[a[i],a[pairs+i]]).sort((u,v)=>u[0]-v[0]||u[1]-v[1]);a=ps.flat().concat(a.slice(2*pairs));}return a.join(",")}
let idx=new Map,rep=[],mask=(1<<q)-1,ks=Array.from({length:1<<q},(_,x)=>key(x));
for(let t=0;t<mask;t++)if(!idx.has(ks[t]))idx.set(ks[t],idx.size);
let n=idx.size,rows=[],seen=new Set();
for(let t=0;t<=mask;t++){if(pop(t)<=s||seen.has(ks[t]))continue;seen.add(ks[t]);let a=Array(n).fill(0);for(let u=t;;u=(u-1)&t){let i=idx.get(ks[u]);if(i!==undefined)a[i]+=(pop(t)-pop(u))%2?-1:1;if(!u)break}rows.push([a,t===mask?1:0]);}
let m=rows.length,occ=Array.from({length:n},()=>[]),rhs=[],mx=[],lits=[];
for(let i=0;i<m;i++){let [a,b]=rows[i];let ls=[];let z=0;for(let j=0;j<n;j++){let w=a[j];if(w){let v=+(w>0);z+=Math.abs(w);if(w<0)b-=w;let l=[j,Math.abs(w),v];ls.push(l);occ[j].push([i,Math.abs(w),v]);}}lits.push(ls.sort((u,v)=>v[1]-u[1]));rhs.push(b);mx.push(z)}
let as=Array(n).fill(-1),trail=[],nodes=0,prop=0,leaves=0,lim=4000000;
function set(j,v,Q){if(as[j]>=0)return as[j]===v;as[j]=v;trail.push(j);for(let [r,w,y] of occ[j])if(v!==y){mx[r]-=w;Q.push(r)}return true}
function rewind(t){while(trail.length>t){let j=trail.pop(),v=as[j];for(let [r,w,y] of occ[j])if(v!==y)mx[r]+=w;as[j]=-1}}
function propagate(Q){for(let k=0;k<Q.length;k++){let r=Q[k],sl=mx[r]-rhs[r];if(sl<0){leaves++;return false}for(let [j,w,v] of lits[r]){if(w<=sl)break;if(as[j]<0){set(j,v,Q);prop++;}}}return true}
function dfs(){if(++nodes>lim)return 2;let score=Array(n).fill(0),direction=Array(n).fill(0),sat=true;for(let i=0;i<m;i++){let lo=0;for(let [j,w,v] of lits[i])if(as[j]===v)lo+=w;if(lo>=rhs[i])continue;sat=false;let den=1+mx[i]-rhs[i];for(let [j,w,v] of lits[i])if(as[j]===-1){let z=w/den;score[j]+=z*z;direction[j]+=v?z:-z}}if(sat){return 1}let j=score.indexOf(Math.max(...score)),v=+(direction[j]>0),t=trail.length;for(let k=0;k<2;k++){let Q=[];set(j,v^k,Q);if(propagate(Q)){let r=dfs();if(r!==0)return r}rewind(t)}return 0}
let status=propagate([...Array(m).keys()])?dfs():0;
return {q,s,sizes,pairs,n,m,nodes,prop,leaves,status:['UNSAT','SAT','LIMIT'][status]}
}
const cases=[[9,3,[7,1,1],0],[9,3,[6,2,1],0],[9,3,[5,3,1],0],[9,3,[5,2,2],0],[9,3,[4,4,1],0],[9,3,[4,3,2],0],[9,3,[3,3,3],0],[7,2,[1,1,1,1,1,1,1],3],[8,3,[1,1,1,1,1,1,1,1],4],[8,3,[1,1,1,1,1,1,2],3],[8,3,[2,2,1,1,2],2],[9,3,[2,2,2,1,1,1],3],[9,3,[1,1,1,1,1,1,1,1,1],4],[9,3,[3,3,1,1,1],2],[9,3,[1,1,1,1,1,1,3],3],[10,3,[1,1,1,1,1,1,1,1,1,1],5],[11,4,[9,1,1],0],[11,4,[8,2,1],0],[11,4,[7,3,1],0],[11,4,[7,2,2],0],[11,4,[6,4,1],0],[11,4,[6,3,2],0],[11,4,[5,4,2],0],[11,4,[4,4,3],0],[11,4,[5,5,1],0],[11,4,[5,3,3],0]];
for(const c of cases){const r=run(...c);if(r.status!=="UNSAT")throw Error(JSON.stringify(r));console.log(JSON.stringify(r));}

