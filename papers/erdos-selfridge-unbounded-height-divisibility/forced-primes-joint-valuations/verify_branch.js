#!/usr/bin/env node
'use strict';
const assert=require('node:assert/strict');
// Exact common-denominator evaluator of Fang's joint branch formula, with
// a direct (non-popcount) integral checker for every finite-state candidate,
// and direct tail checks at 32, 33 and 127.
function pg(n,om){let ps=[];for(let p=3;ps.length<n;p+=2)if(p!==om&&Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).every(q=>p%q))ps.push(p);return ps}
const gcd=(x,y)=>{if(x<0n)x=-x;while(y){[x,y]=[y,x%y]}return x};
function rat(x,y=1n){if(y<0n){x=-x;y=-y}let g=gcd(x,y);return [x/g,y/g]}
function plus([a,b],[c,d]){let g=gcd(b,d);return rat(a*(d/g)+c*(b/g),b*(d/g))}
function times([a,b],[c,d]){let g=gcd(a,d),h=gcd(c,b);return rat((a/g)*(c/h),(b/h)*(d/g))}
function ceil(x,y){return (x+y-1n)/y}
function sig(p,a){p=BigInt(p);if(a<0)return [1n,p-1n];let d=p**BigInt(a);return rat(d-1n,(p-1n)*d)}
const sub=(a,b)=>plus(a,[-b[0],b[1]]),mx=(a,b)=>a[0]*b[1]>=b[0]*a[1]?a:b,ge=(a,b)=>a[0]*b[1]>=b[0]*a[1],
    quot=(a,b)=>times(a,[b[1],b[0]]),mul=(a,n)=>times(a,[BigInt(n),1n]),lc=(a,b)=>a/gcd(a,b)*b;
const one=[1n,1n],zero=[0n,1n],pop=Array.from({length:8},(_,a)=>Array.from({length:3},(_,d)=>{let z=a&((1<<(d+1))-1),c=0;while(z){c+=z&1;z>>=1}return c}));
function rparse(s){let [a,b='1']=s.split('/');return rat(BigInt(a),BigInt(b))}
function exactBranch(ts,btag,theta,m0,wsmall,cs){
const m=[m0,sub(one,m0)],N=19n,Nc=14n,rho=[rat(1n,N),rat(1n,N)];rho[btag]=plus(times(sub(one,theta),rat(1n,N)),times(theta,rat(1n,Nc)));
const om=sub(one,wsmall),u=ts===0?[[m[0],times(m[0],mx(wsmall,om)),times(m[0],mx(times(wsmall,rat(1n,2n)),times(om,rat(1n,3n))))],[m[1],mul(quot(m[1],[3n,1n]),1),quot(m[1],[9n,1n])]]:[[m[0],quot(m[0],[2n,1n]),quot(m[0],[6n,1n])],[m[1],times(m[1],mx(wsmall,quot(om,[2n,1n]))),times(m[1],mx(quot(wsmall,[2n,1n]),quot(om,[6n,1n])))]];
let L35=times(times(sub(one,theta),m[btag]),rat(5n,19n));
L35=plus(L35,mx(times(rho[0],u[0][0]),times(rho[1],u[1][0])));
for(let d=1;d<3;d++)L35=plus(L35,mul(mx(times(rho[0],u[0][d]),times(rho[1],u[1][d])),6));
let Du=u.flat().map(x=>x[1]).reduce(lc,1n),uI=u.map(a=>a.map(([n,d])=>n*(Du/d))),ln=uI.map(a=>[a[0]-a[1],a[1]-a[2],a[2]]);
let thr=rho.map(x=>[mul(x,5),x]),pts=[zero,one,...thr[0],...thr[1]].sort((a,b)=>ge(a,b)?1:-1).filter((x,i,a)=>!i||!ge(a[i-1],x));
let T5=pts.slice(1).map((hi,i)=>{let mid=quot(plus(hi,pts[i]),[2n,1n]);return [thr[0].filter(q=>ge(q,mid)).length+1,thr[1].filter(q=>ge(q,mid)).length+1,sub(hi,pts[i])]});
let Dt=T5.map(x=>x[2][1]).reduce(lc,1n);T5=T5.map(([f0,f1,[n,d]])=>[f0,f1,n*(Dt/d)]);
if(T5.reduce((n,t)=>n+t[2],0n)!==Dt)throw Error("coupled probability mismatch");
let P=[7,11,13,17,19,23,29,31],B=32,w=Array(B).fill(0n),Dw=1n,M=one,L=L35,st=[],checks=0,tailChecks=0;w[1]=1n;
for(let i=0;i<P.length;i++){
 let [c,cd]=cs[i],p=BigInt(P[i]),FD=cd*(p-1n),Wcut=w.reduce((a,b)=>a+b,0n),Mcut=w.reduce((a,b,j)=>a+BigInt(j)*b,0n);
 let ptail=rat(Dw-Wcut,Dw),mtail=sub(M,rat(Mcut,Dw)),F=Array.from({length:801},(_,j)=>{let n=(cd-c)*(p-1n)+c*BigInt(j);return n>0n?n:0n});
 let vals=Array.from({length:8},()=>zero);
 function direct(A,V,g0,g1,j){
   let gs=[g0,g1],mn=Math.min(...gs),ff=0n;
   for(let b=0;b<2;b++)for(let d=0;d<3;d++){
     let Z=gs[b]*j;
     for(let e=0;e<=d;e++)Z+=(gs[b]-mn)*j+(((A>>e)&1)===b?1:0)+(((V>>e)&1)===b?mn*j-1:0);
     let f=(cd-c)*(p-1n)+c*BigInt(Z);if(f>0n)ff+=ln[b][d]*f;
   }
   return ff;
 }
 for(let A=0;A<8;A++){
   let num=0n,tail=zero;
   for(const [g0,g1,tp] of T5){
     let mn=Math.min(g0,g1),bestU=uI[0].map((q,d)=>q>=uI[1][d]?q:uI[1][d]);
     let slope=BigInt(g0)*uI[0][0]+BigInt(g1)*uI[1][0],inter=0n;
     for(let d=0;d<3;d++){slope+=BigInt(g0-mn)*uI[0][d]+BigInt(g1-mn)*uI[1][d]+BigInt(mn)*bestU[d];inter+=uI[(A>>d)&1][d]-bestU[d]}
     const tval=plus(times(rat(cd-c,cd),ptail),times(rat(c,FD*Du),plus(times([slope,1n],mtail),times([inter,1n],ptail))));
     tail=plus(tail,times(rat(tp,Dt),tval));
 for(const j of [32,33,127]){let best=0n;for(let V=0;V<8;V++){let x=direct(A,V,g0,g1,j);if(x>best)best=x;tailChecks++}if(best!==(cd-c)*(p-1n)*Du+c*(slope*BigInt(j)+inter))throw Error("tail formula mismatch")}
     for(let j=1;j<B;j++)if(w[j]){
       let h=mn*j-1,a0=g0*j+(g0-mn)*j,a1=a0+(g0-mn)*j,a2=a1+(g0-mn)*j,b0=g1*j+(g1-mn)*j,b1=b0+(g1-mn)*j,b2=b1+(g1-mn)*j;
       let pa=pop[A],p0=pa[0],p1=pa[1],p2=pa[2],best=0n;
       for(let V=0;V<8;V++){let pv=pop[V],v0=pv[0],v1=pv[1],v2=pv[2];let ff=ln[0][0]*F[a0+1-p0+h*(1-v0)]+ln[0][1]*F[a1+2-p1+h*(2-v1)]+ln[0][2]*F[a2+3-p2+h*(3-v2)]+ln[1][0]*F[b0+p0+h*v0]+ln[1][1]*F[b1+p1+h*v1]+ln[1][2]*F[b2+p2+h*v2];if(ff!==direct(A,V,g0,g1,j))throw Error("independent integral mismatch");if(ff>best)best=ff;checks++}
       num+=tp*w[j]*best;
     }
   }vals[A]=plus(rat(num,Dw*Dt*Du*FD),tail);
 }
 let ell=vals.reduce(mx,zero);L=plus(L,ell);st.push(ell);
 if(i===P.length-1)break;
 let E=B-1,den=cd*p**BigInt(E),v=Array(B).fill(0n),mass=Array.from({length:B-1},(_,e)=>e===0?(cd*p-c)*p**BigInt(E-1):c*(p-1n)*p**BigInt(E-e-1));
 for(let j=1;j<B;j++)if(w[j])for(let e=0;j*(1+e)<B;e++)v[j*(1+e)]+=w[j]*mass[e];w=v;Dw*=den;M=times(M,rat(FD+c,FD));
}
return {L,L35,st,u,checks,tailChecks}
}

const cases=[
  {
    "tree": 0,
    "tag": 0,
    "theta": "0",
    "m": "5/14",
    "w": "2/5",
    "caps": [
      "3/2",
      "13/8",
      "3/2",
      "13/8",
      "29/16",
      "35/16",
      "37/16",
      "35/16"
    ]
  },
  {
    "tree": 0,
    "tag": 1,
    "theta": "3/5",
    "m": "43/100",
    "w": "1/2",
    "caps": [
      "3/2",
      "5/3",
      "3/2",
      "8/5",
      "9/5",
      "13/7",
      "7/3",
      "15/7"
    ]
  },
  {
    "tree": 1,
    "tag": 0,
    "theta": "0",
    "m": "3/7",
    "w": "1/4",
    "caps": [
      "3/2",
      "13/8",
      "3/2",
      "13/8",
      "29/16",
      "35/16",
      "37/16",
      "35/16"
    ]
  },
  {
    "tree": 1,
    "tag": 1,
    "theta": "0",
    "m": "3/7",
    "w": "1/4",
    "caps": [
      "3/2",
      "13/8",
      "3/2",
      "13/8",
      "29/16",
      "35/16",
      "37/16",
      "35/16"
    ]
  }
];
const reported=["974069970","997035522","950752121","988346106"];
let checks=0,tc=0;
for(let i=0;i<cases.length;i++){const z=cases[i],cs=z.caps.map(rparse),P=[7,11,13,17,19,23,29,31];assert(cs.every(([n,d],j)=>n>=d&&n<=BigInt(P[j])*d));
const ex=exactBranch(z.tree,z.tag,rparse(z.theta),rparse(z.m),rparse(z.w),cs),[n,d]=ex.L;assert(n<d);let upper=ceil(n*1000000000n,d).toString();assert.equal(upper,reported[i]);checks+=ex.checks;tc+=ex.tailChecks;console.log('tree=',z.tree,'tag=',z.tag,'upper=',upper+'/10^9','integral checks=',ex.checks,'tail checks=',ex.tailChecks);}
console.log('ALL PASS',checks,'direct finite-state integral checks;',tc,'tail evaluations.');

