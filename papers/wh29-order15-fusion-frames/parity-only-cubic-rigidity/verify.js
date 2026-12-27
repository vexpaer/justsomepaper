
function check(p){
 let pts=[];for(let x=0;x<p;x++)for(let y=0;y<p;y++)if(x||y)pts.push([x,y]);
 const mod=x=>(x%p+p)%p, idx=new Map(pts.map((a,i)=>[a.join(),i]));
 let pairs=[],pid=[];for(let i=0;i<pts.length;i++){let neg=idx.get(pts[i].map(a=>mod(-a)).join());if(i<neg){pid[i]=pid[neg]=pairs.length;pairs.push([i,neg])}}
 let sym=(a,b)=>mod(a[0]*b[1]-a[1]*b[0]), phase=pts.map(a=>pts.map(b=>sym(a,b)));
 const rational=(a)=>a.slice(2).every(v=>v===a[1])?a[0]-a[1]:null;
 const cand={1:[], "-1":[]}, counts={all:1<<pairs.length,rational2:0,first:{1:0,"-1":0},second:{1:0,"-1":0},third:{1:0,"-1":0},identity:0};
 for(let mask=0;mask<1<<pairs.length;mask++){
  let s=pid.map(i=>mask>>i&1?1:-1),sum=s.reduce((a,b)=>a+b,0),T2a=Array(p).fill(0);
  for(let i=0;i<pts.length;i++)for(let j=0;j<pts.length;j++)T2a[phase[i][j]]+=s[i]*s[j];
  let T2=rational(T2a); if(T2!==null) counts.rational2++;
  for(let r0 of [-1,1]){if((r0+sum)%p)continue;counts.first[r0]++;if(T2===null||(1+2*r0*sum+T2)%(p*p))continue;counts.second[r0]++;
   let T3a=Array(p).fill(0);for(let i=0;i<pts.length;i++)for(let j=0;j<pts.length;j++)for(let k=0;k<pts.length;k++)T3a[mod(phase[i][j]+phase[i][k]+phase[j][k])]+=s[i]*s[j]*s[k];
   let T3=rational(T3a);if(T3===null||(r0+3*sum+3*r0*T2+T3)%(p*p*p))continue;counts.third[r0]++;cand[r0].push(mask);
   for(let w=0;w<pts.length;w++){let c=Array(p).fill(0);for(let i=0;i<pts.length;i++){if(i===w)continue;let j=idx.get(pts[w].map((v,l)=>mod(v-pts[i][l])).join());c[phase[i][w]]+=s[i]*s[j]}let cv=rational(c);if(cv!==-2*r0*s[w])throw Error("bad identity");counts.identity++;}
  }
 }
 let mats=[];for(let a=0;a<p;a++)for(let b=0;b<p;b++)for(let c=0;c<p;c++)for(let d=0;d<p;d++)if(mod(a*d-b*c)===1)mats.push([a,b,c,d]);
 let orbits={};for(let r0 of [-1,1]){let set=new Set(cand[r0]),o=[];while(set.size){let x=set.values().next().value,orb=new Set();for(let [a,b,c,d] of mats){let out=0;for(let i=0;i<pairs.length;i++){let [u,v]=pts[pairs[i][0]],j=idx.get([mod(a*u+b*v),mod(c*u+d*v)].join());if(x>>i&1)out|=1<<pid[j]}orb.add(out)}for(let v of orb){if(!set.has(v))throw Error("orbit mismatch");set.delete(v)}o.push(orb.size)}orbits[r0]=o.sort((a,b)=>a-b)}
 return {p,counts,orbits};
}
console.log([check(3),check(5)]);
