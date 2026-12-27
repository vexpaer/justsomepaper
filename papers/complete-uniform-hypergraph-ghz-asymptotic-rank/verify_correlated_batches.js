'use strict';
const check=(ok,m)=>{if(!ok)throw Error(m)};
const I=BigInt;
const choose=(n,k)=>{
  if(k<0||n<k)return 0n;
  k=Math.min(k,n-k);let z=1n;
  for(let j=1;j<=k;j++)z=z*I(n-j+1)/I(j);
  return z;
};
check(99n**4n*10n**10n>40n**4n*4n**7n*3n**3n*7n**7n,'small-class Stirling rate');
check(49n**7n>20n**7n*8n**3n,'correlated batch rate');
check(49n**7n*100n**7n*5n**4n*40n**3n>
      20n**7n*249n**7n*2n**4n*99n**3n,'special tail rate');
check(9*16*5>2*10*35,'even induction');
for(let t=2;t<=250;t++)
  check(4n*5n**I(t-1)>I(4*t+1)*2n**I(t-1),'fixed layer limiting ratio');
let shapes=0, moment=0, matchings=0;
for(let r=3;r<=100;r++)for(const n of [2*r-1,2*r]){
  const h=n-r,B=choose(n,r);
  check(2n*I(2*r+1)*B>=4n**I(r),'central binomial lower bound');
  for(let a=Math.floor(4*r/7)+1;a<=h;a++)for(let b=Math.floor(4*r/7)+1;b<=h;b++){
    const p=r-b,q=h-a;
    check(choose(p+q,p)>=2n**I(Math.min(p,q)),'eligible sets');
    check(7*(2*Math.max(p,q)+Math.min(p,q))<=9*r,'balanced coverage rate');
    shapes++;
  }
}
for(let r=2;r<=6;r++){
  const n=2*r-1, mask=(1<<n)-1;
  const pop=x=>{let c=0;while(x){x&=x-1;c++}return c};
  const sets=Array.from({length:1<<n},(_,i)=>i).filter(x=>pop(x)===r);
  const ix=new Map(sets.map((x,i)=>[x,i]));
  const graph=sets.map(x=>Array.from({length:n},(_,i)=>1<<i)
    .filter(b=>x&b).map(b=>ix.get((mask^x)|b)));
  for(let col=0;col<r;col++){
    const m=new Int32Array(sets.length).fill(-1);
    for(let i=0;i<sets.length;i++){
      const seen=new Uint8Array(sets.length);
      const aug=j=>{for(const v of graph[j]){
        if(seen[v])continue;seen[v]=1;
        if(m[v]<0||aug(m[v])){m[v]=j;return true}
      }return false};
      check(aug(i),'augmenting matching');
    }
    for(let v=0;v<sets.length;v++){
      const j=m[v];check(pop(sets[j]&sets[v])===1,'one shared point');
      graph[j].splice(graph[j].indexOf(v),1);moment++;
    }matchings++;
  }
  check(graph.every(g=>!g.length),'perfect matching decomposition');
}
let priceChecks=0, sharpeningChecks=0;
for(let r=2;r<=120;r++)for(const n of [2*r-1,2*r]){
  const h=n-r,B=choose(n,r);
  for(let b=0;b<=h;b++){
    let p=r-b, den=I(p), num=I(p+r);
    if(p===0||num>4n*den){num=4n;den=1n}
    check(num**I(p)<=2n**I(r)*den**I(p),'uniform complementary price');
    for(let u=0;u<=b;u++){
      check(choose(n-u,r)*num**I(u)>=B*den**I(u),'exact inverse ratio');
      priceChecks++;
    }
  }
}
for(let r=2;r<=100;r++)for(let p=0;p<=r;p++)for(let q=0;q<=p;q++){
  check(I(2*q+1)*choose(p+q,q)>=4n**I(q),'strong eligible-set count');
  sharpeningChecks++;
}
process.stdout.write(JSON.stringify({shapes,matchingEdges:moment,matchings,priceChecks,sharpeningChecks})+'\n');
