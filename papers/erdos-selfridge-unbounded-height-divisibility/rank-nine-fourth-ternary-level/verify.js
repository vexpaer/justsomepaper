#!/usr/bin/env node
'use strict';
// Exact integer rational verifier. Never uses floating point in a certificate comparison.

const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a};
const r=(a,b=1n)=>{let g=gcd(a,b);return [a/g,b/g]};
const add=([a,b],[c,d])=>{let g=gcd(b,d);return r(a*(d/g)+c*(b/g),b*(d/g))};
const mul=([a,b],[c,d])=>{let g=gcd(a,d),h=gcd(c,b);return r(a/g*(c/h),b/h*(d/g))};
const neg=([a,b])=>[-a,b],sub=(a,b)=>add(a,neg(b)),lc=(a,b)=>a/gcd(a,b)*b;
const max=(a,b)=>a[0]*b[1]>=b[0]*a[1]?a:b;
const pr=s=>{let[a,b='1']=s.split('/');return r(BigInt(a),BigInt(b))};
const q=n=>[BigInt(n),1n],one=q(1),zero=q(0);
const sigma=(p,a)=>a===Infinity?r(1n,p-1n):r(p**BigInt(a)-1n,(p-1n)*p**BigInt(a));
const capstr=["11/8","3/2","13/8","3/2","13/8","29/16","35/16","37/16","35/16"];
function calc(uStr,heights,P=[5,7,11,13,17,19,23,29,31],cs=capstr,check=false){
 const u=uStr.map(a=>a.map(pr)),cap=cs.map(pr),D=u.flat().map(x=>x[1]).reduce(lc,1n),U=u.map(a=>a.map(([n,d])=>n*(D/d))),len=U.map(a=>[a[0]-a[1],a[1]-a[2],a[2]]);
 const B=64, E=B-1;
 let w=Array(B).fill(0n),W=1n,mean=one,L=zero,st=[],comparisons=0,tailChecks=0;w[1]=1n;
 for(let i=0;i<P.length;i++){
   let p=BigInt(P[i]),a=heights[i]??Infinity,[c,cd]=cap[i],[s,sd]=sigma(p,a),fd=cd*sd;
   const f=z=>{let t=(cd-c)*sd+c*s*z;return t>0n?t:0n};
   const direct=(A,V,j)=>{
      let ans=0n;for(let b=0;b<2;b++){let z=BigInt(j);for(let d=0;d<3;d++){z+=BigInt((((A>>d)&1)===b)?1:0)+BigInt((((V>>d)&1)===b)?j-1:0);ans+=len[b][d]*f(z)}}return ans;
   };
   const pop=(N,d)=>{let t=0;for(let e=0;e<=d;e++)t+=(N>>e)&1;return t};
   const fast=(A,V,j)=>{
      let ans=0n;for(let d=0;d<3;d++){let aa=pop(A,d),vv=pop(V,d);ans+=len[0][d]*f(BigInt(j+d+1-aa+(j-1)*(d+1-vv)))+len[1][d]*f(BigInt(j+aa+(j-1)*vv))}return ans;
   };
   let wc=w.reduce((a,b)=>a+b,0n),mc=w.reduce((a,b,j)=>a+BigInt(j)*b,0n),pt=r(W-wc,W),mt=sub(mean,r(mc,W)),slo=D+U[0].reduce((t,x,d)=>t+(x>=U[1][d]?x:U[1][d]),0n);
   let stage=zero;
   for(let A=0;A<8;A++){
     let inter=U[0].reduce((t,x,d)=>t+U[(A>>d)&1][d]-(x>=U[1][d]?x:U[1][d]),0n);
     let sum=0n;
     for(let j=1;j<B;j++)if(w[j]){let best=0n;for(let V=0;V<8;V++){let t=fast(A,V,j);if(check){if(t!==direct(A,V,j))throw Error('mismatch');comparisons++}if(t>best)best=t}sum+=w[j]*best}
     if(check)for(let j of [64,65,127]){let best=0n;for(let V=0;V<8;V++){let t=direct(A,V,j);if(t>best)best=t;tailChecks++}if(best!==(cd-c)*sd*D+c*s*(slo*BigInt(j)+inter))throw Error('tail')}
     let tail=add(mul(r(cd-c,cd),pt),mul(r(c*s,fd*D),add(mul([slo,1n],mt),mul([inter,1n],pt))));
     stage=max(stage,add(r(sum,W*D*fd),tail))
   }
   L=add(L,stage);st.push(stage);
   if(i===P.length-1)break;
   let emax=Math.min(a,E),den=cd*p**BigInt(emax),arr=Array(B).fill(0n);
   const mass=Array.from({length:emax+1},(_,e)=>e===0?den-c*p**BigInt(emax-1):e===emax?c:c*(p-1n)*p**BigInt(emax-e-1));
   for(let j=1;j<B;j++)if(w[j])for(let e=0;e<=emax&&j*(1+e)<B;e++)arr[j*(1+e)]+=w[j]*mass[e];
   w=arr;W*=den;mean=mul(mean,add(one,mul(cap[i],sigma(p,a))));
 }
 return {L,st,comparisons,tailChecks}
}
const trees=[ [["2/5","6/25","2/25"],["3/5","1/5","1/15"]],[["3/7","3/14","1/14"],["4/7","3/14","1/14"]] ];

const treesNew=[[["33/80","33/160","33/320"],["47/80","47/240","47/720"]],[["9/20","9/40","3/40"],["11/20","33/160","11/160"]]];
const cases=[
{label:"9p",tree:0,h:[],P:[5,7,11,13,17,19,23,29],caps:["1380/1000","3/2","5/3","3/2","194/100","9/5","11/5","7/3"]},
{label:"9p",tree:1,h:[],P:[5,7,11,13,17,19,23,29],caps:["1393/1000","3/2","5/3","1557/1000","1820/1000","9/5","11/5","7/3"]},
{label:"v13",tree:0,h:[3,2,Infinity,1],caps:["1375/1000","1485/1000","5/3","1515/1000","8/5","9/5","2053/1000","7/3","15/7"]},
{label:"v13",tree:1,h:[3,2,Infinity,1],caps:["1386/1000","1485/1000","5/3","1507/1000","8/5","9/5","11/5","7/3","15/7"]}
];

cases.unshift(
 {label:"v11",tree:0,h:[3,2,1],caps:capstr,old:true},
 {label:"v11",tree:1,h:[3,2,1],caps:capstr,old:true}
);
const expected=[999779132n,972448323n,999180646n,966625288n,995400345n,962205570n];
let cnt=0,tails=0;
for(let i=0;i<cases.length;i++){
 let z=cases[i],P=z.P??[5,7,11,13,17,19,23,29,31];
 for(let j=0;j<P.length;j++){let [a,b]=pr(z.caps[j]);if(a<b||a>b*BigInt(P[j]))throw Error('invalid cap')}
 let ans=calc((z.old?trees:treesNew)[z.tree],z.h,P,z.caps,true), [n,d]=ans.L;
 let upper=(n*1000000000n+d-1n)/d;
 if(n>=d||upper!==expected[i])throw Error('certificate failed');
 cnt+=ans.comparisons;tails+=ans.tailChecks;
 console.log(z.label,'tree',z.tree,'upper',upper.toString()+'/10^9','numerator',n.toString(),'denominator',d.toString(),'checks',ans.comparisons,'tail',ans.tailChecks)
}
console.log('ALL PASS',cnt,'finite comparisons;',tails,'tail checks.');

