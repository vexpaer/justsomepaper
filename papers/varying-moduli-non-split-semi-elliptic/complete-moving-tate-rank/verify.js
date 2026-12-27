#!/usr/bin/env node
"use strict";
const assert=(b,msg)=>{if(!b)throw Error(msg||"assert")};
const gcd=(a,b)=>b?gcd(b,a%b):a;
const lcm=(a,b)=>a/gcd(a,b)*b;
const prod=a=>a.reduce((x,y)=>x*y,1n);
function primes(n){let r=[];for(let p=2;p*p<=n;p++)if(n%p===0){r.push(p);while(n%p===0)n/=p}if(n>1)r.push(n);return r}
function vp(n,p){let e=0;while(n%p===0){e++;n/=p}return e}
function allprimes(n,ms){return primes(ms.reduce(lcm,n))}
function rankFormula(n,ms){
  let P=allprimes(n,ms),ans=0n;
  for(let mask=1;mask<(1<<ms.length);mask++){
    let S=ms.filter((_,i)=>mask>>i&1),f=1n;
    for(let p of P){
      let ts=S.map(m=>vp(m,p)),k=vp(n,p)-(Math.max(...ts)-Math.min(...ts));
      if(k<0){f=0n;break} f*=BigInt(p)**BigInt(2*k);
    }
    ans+=(S.length%2?f:-f);
  }return ans;
}
function coordFormula(n,ms){
  let P=allprimes(n,ms),vals=P.map(p=>{let e=vp(n,p),T=Math.max(...ms.map(m=>vp(m,p))),q=BigInt(p*p),cs=[];
    for(let i=0;i<=e+T;i++)for(let j=0;j<=i;j++){
      let r=i-j,d=r===0?1n:r===1?q-2n:(q-1n)**2n*q**BigInt(r-2);
      cs.push([i,j,d]);
    }return cs;});
  let ans=0n;
  function walk(k,c,f){
    if(k===P.length){
      if(ms.some(m=>c.every(([i,j],s)=>{let t=vp(m,P[s]);return t<=j&&i<=t+vp(n,P[s])})))ans+=f;
      return;
    }
    for(let [i,j,d] of vals[k])walk(k+1,[...c,[i,j]],f*d);
  }walk(0,[],1n);return ans;
}
function labels(n,ms,omit=false,h=1){
  return ms.flatMap(m=>Array.from({length:n*n},(_,i)=>[m,Math.floor(i/n),i%n]))
    .filter(([m,a,b])=>!(omit&&m===1&&a===h&&b===0));
}
function gram(n,cs){
  let L=n*cs.map(c=>c[0]).reduce(lcm,1),cols=cs.map(([m,a,b])=>[L/m,-L/(n*m)*a,-L/(n*m)*b]);
  return cols.map(([r,a,b])=>cols.map(([s,c,d])=>{
    let g=gcd(r,s);
    return (a-c)%g===0&&(b-d)%g===0?BigInt(L/lcm(r,s))**2n:0n;
  }))
}
function rankPSD(A){
  let r=0,prev=1n,N=A.length;
  for(let k=0;k<N;k++){
    let z=k;while(z<N&&A[z][z]===0n)z++;
    if(z===N){for(let i=k;i<N;i++)for(let j=k;j<N;j++)assert(A[i][j]===0n,"zero PSD remainder");break}
    if(z!==k){[A[k],A[z]]=[A[z],A[k]];for(let row of A)[row[k],row[z]]=[row[z],row[k]]}
    let p=A[k][k];assert(p>0n);
    for(let i=k+1;i<N;i++)for(let j=i;j<N;j++){
      let x=p*A[i][j]-A[i][k]*A[k][j];assert(x%prev===0n,"nonexact elimination");
      A[i][j]=A[j][i]=x/prev;
    }
    for(let i=k+1;i<N;i++)A[i][k]=A[k][i]=0n;
    prev=p;r++;
  }
  return BigInt(r);
}
function laminarRank(n,cs){
  let L=n*cs.map(c=>c[0]).reduce(lcm,1),v=cs.map(([m,a,b])=>[m,-L/(n*m)*a,-L/(n*m)*b]);
  let u=[...new Map(v.map(([m,a,b])=>{let d=L/m,r=((a%d)+d)%d,s=((b%d)+d)%d;return [[m,r,s].join(","),[m,r,s]]})).values()];
  let contains=([m,a,b],[k,c,d])=>m%k===0&&(a-c)%(L/m)===0&&(b-d)%(L/m)===0;
  let rank=0n;
  for(let i=0;i<u.length;i++){
    let children=u.filter((c,j)=>i!==j&&contains(u[i],c)&&!u.some((d,k)=>k!==i&&k!==j&&contains(u[i],d)&&contains(d,c)));
    if(BigInt(u[i][0])**2n>children.reduce((s,[m])=>s+BigInt(m)**2n,0n))rank++;
  }return rank;
}
let seed=123456789;
function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
let complete=0,omits=0,lam=0;
for(let n=3;n<=5;n++){
  for(let z=0;z<28;z++){
    let ms=[...new Set(Array.from({length:1+rnd(5)},()=>1+rnd(12)))].sort((a,b)=>a-b);
    let f=rankFormula(n,ms);
    assert(f===coordFormula(n,ms),"coordinate formula "+[n,ms]);
    assert(f===rankPSD(gram(n,labels(n,ms))),"gram "+[n,ms]);complete++;
    if(ms.includes(1)){
      let drop=ms.some(m=>m>1&&n%m===0)?0n:1n;
      assert(f-drop===rankPSD(gram(n,labels(n,ms,true,1))),"omission "+[n,ms]);omits++;
    }
  }
}
for(let n=3;n<=6;n++)for(let z=0;z<30;z++){
  let chain=[1,2,6,12];if(z%2)chain=[1,3,9,27];if(z%3===0)chain=[2,4,20];
  let cs=labels(n,chain).filter(()=>rnd(4)===0);
  if(!cs.length)continue;
  assert(laminarRank(n,cs)===rankPSD(gram(n,cs)),"laminar");lam++;
}
for(let p of [2,3,5])for(let e=1;e<=3;e++){
  let n=p**e,q=BigInt(p*p),ts=[0,1,3,6],ms=ts.map(t=>p**t);
  let f=q**BigInt(e);
  for(let i=1;i<ts.length;i++){let g=ts[i]-ts[i-1];f+=q**BigInt(e)-(g<=e?q**BigInt(e-g):0n)}
  assert(f===rankFormula(n,ms));
}
let ex=rankFormula(6,[1,2,3,6]);assert(ex===BigInt(2*4-1)*BigInt(2*9-1)); // local 7*17
assert(rankFormula(6,[1,2,3,6])===119n);
console.log("PASS: "+complete+" complete-grid inclusion-exclusion / exact rational Gram ranks; "+omits+" forbidden-column deletions; "+lam+" incomplete laminar ranks; 9 single-prime telescopes and Cartesian example rank 119");

function pairRelations(n,ms){
  let cs=labels(n,ms),L=n*ms.reduce(lcm,1),rows=[];
  for(let i=0;i<ms.length;i++)for(let j=i+1;j<ms.length;j++){
    let m=ms[i],k=ms[j],g=gcd(m,k),ell=lcm(m,k),D=n*g;
    if(D%ell!==0)continue;
    for(let a=0;a<D/ell;a++)for(let b=0;b<D/ell;b++){
      let x=L/D*a,y=L/D*b,R=L/ell;
      rows.push(cs.map(([s,u,v])=>{
        if(s!==m&&s!==k)return 0n;
        if((-L/(n*s)*u-x)%R!==0||(-L/(n*s)*v-y)%R!==0)return 0n;
        return s===m?1n:-1n;
      }))
    }
  }
  return rows;
}
let relationChecks=0;
for(let n=3;n<=4;n++)for(let z=0;z<18;z++){
  let ms=[...new Set(Array.from({length:2+rnd(4)},()=>1+rnd(9)))].sort((a,b)=>a-b),cs=labels(n,ms);
  let R=pairRelations(n,ms),G=gram(n,cs);
  for(let row of R)for(let gr of G)assert(gr.reduce((a,b,i)=>a+b*row[i],0n)===0n,"relation identity");
  let RG=R.map(a=>R.map(b=>a.reduce((s,x,i)=>s+x*b[i],0n)));
  assert(rankPSD(RG)===BigInt(cs.length)-rankFormula(n,ms),"pair relations span kernel");
  relationChecks++;
}
console.log("PASS: "+relationChecks+" complete-grid pairwise distribution kernel spans");

let deletionChecks=0;
for(let n=3;n<=4;n++)for(let z=0;z<18;z++){
  let ms=[...new Set(Array.from({length:2+rnd(4)},()=>1+rnd(9)))].sort((a,b)=>a-b),cs=labels(n,ms);
  let D=cs.map((_,j)=>j).filter(()=>rnd(4)===0),set=new Set(D);
  let R=pairRelations(n,ms).map(row=>D.map(j=>row[j]));
  let RG=R.map(a=>R.map(b=>a.reduce((s,x,i)=>s+x*b[i],0n)));
  let want=rankFormula(n,ms)-BigInt(D.length)+rankPSD(RG);
  assert(rankPSD(gram(n,cs.filter((_,j)=>!set.has(j))))===want,"arbitrary deletion dual formula");
  deletionChecks++;
}
console.log("PASS: "+deletionChecks+" arbitrary mixed-prime incomplete grids by relation projection");

