"use strict";
const assert=require("node:assert/strict");
const physical=(T,d)=>{const M=new Map();function g(mask,r){if(!mask)return-r;let k=mask+','+r;if(M.has(k))return M.get(k);let v=-Infinity;for(let i=0;i<T.length;i++)if(mask>>i&1){let s=g(mask^(1<<i),Math.abs(T[i]-r));if(T[i]>=r)s=-s;v=Math.max(v,s)}M.set(k,v);return v};return g((1<<T.length)-1,d)};
const policyTest=function policy_test(m,r,a,D0=-r,startA=true,c=m-r){
 const vals=Array.from({length:2*m},(_,k)=>a+k),B=2*m+1;let calls=0,branches=0,scans=0,phase2=0;const memo=new Map();
 function geometry(mask){let L=vals.filter((v,i)=>mask>>i&1);let E=0,H=0,P=0,q=L.length/2;for(let i=1;i<L.length;i++){let d=L[i]-L[i-1];if(i%2)E+=d;else H+=d-1}let h=L.at(-1);for(let z=a;z<h;z++)if(!L.includes(z))P+=h-z;return{L,E,H,P,q}}
 function scan(L,y,direction,t){let k=L.indexOf(y),g=0,red=0;while(k+direction>=0&&k+direction<L.length){let j=k+direction,gap=Math.abs(L[j]-L[k]);if(Math.max(k,j)%2)g+=gap;else red+=gap;k=j;if(g>=t)return[L[k],true,red]}return[L[k],false,red]}
 function V(mask,D,firstA){if(!mask){if(D<c)throw Error('terminal '+[m,r,a,D,c]);return D}const key=mask+','+D+','+Number(firstA);if(memo.has(key))return memo.get(key);calls++;const{L,E,H,P,q}=geometry(mask);let mode=D<E?1:D+E>B?2:3;
 if(D<[c-q+P, E,E][mode-1])throw Error('lower invariant');if((mode<3&&E+H>m)||Math.abs(D)>L[0]||D!==0&&(firstA!==(D<0)))throw Error('state invariant '+[m,r,a,mask,D,firstA,mode,E,H,P,q]);
 let ys=firstA?L.filter(v=>v!==L.at(-1)):L,best=Infinity;
 function transition(x,y){
  branches++;const i=x-a,j=y-a,xmask=mask^(1<<i)^(1<<j),D2=D+x-y;let next=D2===0?firstA:D2<0;
  if(mode===1&&D2>=geometry(xmask).E&&xmask&&D2>geometry(xmask).L[0])throw Error('entry margin');
  let v=V(xmask,D2,next);best=Math.min(best,v)
 }
 for(let y of ys){
  let x;
  if(firstA){if(mode!==1)throw Error('A first phase>1');x=L.at(-1)}
  else if(mode===1){if(y===L.at(-1))x=L.at(-2);else{let t=Math.ceil((E-D)/2),res=scan(L,y,1,t);x=res[0];scans++;if(res[2]>t+H)throw Error("scan bound");}}
  else if(mode===2){phase2++;if(y===L[0])x=L[1];else{let t=Math.ceil((D+E-B)/2),res=scan(L,y,-1,t);x=res[0];if(res[2]>t+H)throw Error("down scan bound");}}
  else{let j=L.indexOf(y);x=L[j%2?j-1:j+1]}
  if(!L.includes(x)||x===y)throw Error("bad move");
  transition(x,y)
 }
 memo.set(key,best);return best
 }
 let result=V((1<<(2*m))-1,D0,startA);return {result,calls,branches,scans,phase2}
};
function upperTest(m,r,a){
 const memo=new Map(),c=m-r;
 let branches=0,calls=0;
 function V(mask,d){
  if(!mask){assert(-d<=c);return -d}
  const k=mask+","+d;if(memo.has(k))return memo.get(k);
  calls++;let q=0;for(let i=0;i<m;i++)q+=mask>>i&1;
  assert(d>=q&&d<=r+m-q);
  let v=-Infinity;
  for(let i=0;i<m;i++)if(mask>>i&1)for(let b=0;b<=1;b++){
   branches++;const x=a+2*i+b,y=a+2*i+1-b;
   assert(x>=d);assert(y>=x-d);
   v=Math.max(v,V(mask^(1<<i),d+y-x));
  }
  memo.set(k,v);return v;
 }
 const v=V((1<<m)-1,r);assert(v===c);return{calls,branches}
}
let total={calls:0,branches:0,scans:0,phase2:0}, upper={calls:0,branches:0}, n=0,N=0;
for(let m=1;m<=8;m++){
 let nm=0;
 for(let r=m+1;r<=3*m+1;r++)for(let a of [r+m-1,r+m,r+2*m+3]){
  const z=policyTest(m,r,a);assert(z.result>=m-r);for(const k of Object.keys(total))total[k]+=z[k];
  const u=upperTest(m,r,a);upper.calls+=u.calls;upper.branches+=u.branches;
  if(m<=6){let v=physical(Array.from({length:2*m},(_,i)=>i+a),r);assert(v===m-r);N++}
  n++;nm++;
 }
 console.log(JSON.stringify({m,cases:nm,lower:total,upper}));
}
for(let r=3;r<=100;r++)assert(physical([r,r+1,r+2,r+3],r)>=4-r);
console.log(JSON.stringify({n,N,total,upper,boundary:98,status:"ALL PASS"}));

let middle=0,middleDirect=0,midStats={calls:0,branches:0,scans:0,phase2:0},boundaryLine=0;
for(let m=1;m<=8;m++)for(let r=0;r<=m;r++)if((m-r)%2===1)for(let a of [2*m,2*m+1,3*m+2]){
  for(let [D,first] of [[-r,true],[r,false]]){
    const z=policyTest(m,r,a,D,first,-1);assert(z.result>=-1);
    for(const k of Object.keys(midStats))midStats[k]+=z[k];middle++;
  }
  if(m<=6){let v=physical(Array.from({length:2*m},(_,i)=>i+a),r);assert(Math.abs(v)===1);middleDirect++;if(r===m-1){assert(v===(m===1?1:-1));boundaryLine++;}}
}
console.log(JSON.stringify({middle,middleDirect,midStats,boundaryLine,status:"ALL PASS"}));

