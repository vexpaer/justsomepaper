#!/usr/bin/env node
'use strict';
// Exact finite correction for the scalar distortion comparison.
// All substantive arithmetic is BigInt; the only Number operations enumerate
// small primes, exponents and bounded integer states.
const assert=require('node:assert/strict');
function pg(n,om){let ps=[];for(let p=3;ps.length<n;p+=2)if(p!==om&&Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).every(q=>p%q))ps.push(p);return ps}
const gcd=(x,y)=>{if(x<0n)x=-x;while(y){[x,y]=[y,x%y]}return x};
function rat(x,y=1n){if(y<0n){x=-x;y=-y}let g=gcd(x,y);return [x/g,y/g]}
function plus([a,b],[c,d]){let g=gcd(b,d);return rat(a*(d/g)+c*(b/g),b*(d/g))}
function times([a,b],[c,d]){let g=gcd(a,d),h=gcd(c,b);return rat((a/g)*(c/h),(b/h)*(d/g))}
function ceil(x,y){return (x+y-1n)/y}
function sig(p,a){p=BigInt(p);if(a<0)return [1n,p-1n];let d=p**BigInt(a);return rat(d-1n,(p-1n)*d)}
function setup(z){let P=pg(z.r,z.om),A=P.map(q=>q==3?z.cap3:q==5?z.cap5:q==7?z.cap7:-1),C=z.cs.map(BigInt),S=P.map((p,i)=>sig(p,A[i]));let B=1+Math.max(...S.map(([n,d])=>Number(ceil(d,n))));return [P,A,C,S,B]}
function getmass(p,a,c,e){p=BigInt(p);if(a>=0&&e>a)return[0n,1n];if(e===0)return [1000n*p-c,1000n*p];if(a>=0&&e===a)return[c,1000n*p**BigInt(e)];return[c*(p-1n),1000n*p**BigInt(e+1)]}
function interval(z,R){let [P,A,C,S,B]=setup(z),w=Array(B).fill(0n),m=R,L=0n;w[1]=R;let trans=0;for(let i=0;i<P.length;i++){let [sn,sd]=S[i],cn=C[i],an=cn*sn,ad=1000n*sd;let ell=ceil(an*m,ad) -(cn-1000n)*(R/1000n);for(let u=1;u<B;u++){let d=(cn-1000n)*sd-an*BigInt(u);if(d>0n)ell+=ceil(w[u]*d,ad)}L+=ell;if(i==P.length-1)break;let v=Array(B).fill(0n);for(let u=1;u<B;u++)if(w[u]>0n){for(let e=0;u*(e+1)<B;e++){let [n,d]=getmass(P[i],A[i],cn,e);if(!n)continue;v[u*(e+1)]+=ceil(w[u]*n,d);trans++}}w=v;m=ceil(m*(ad+an),ad)}return {L,B,trans}}
function exactDP(z){let [P,A,C,S,B]=setup(z),w=Array(B).fill(0n),W=1n,m=[1n,1n],L=[0n,1n],trans=0;w[1]=1n;for(let i=0;i<P.length;i++){let [sn,sd]=S[i],cn=C[i],an=cn*sn,ad=1000n*sd,k=(cn-1000n)*sd;let s=0n;for(let u=1;u<B;u++){let d=k-an*BigInt(u);if(d>0n)s+=w[u]*d}let ell=plus(rat(an*m[0]-k*m[1],ad*m[1]),rat(s,ad*W));L=plus(L,ell);
if(i==P.length-1)break;let p=BigInt(P[i]),a=A[i],E=a<0?B-1:Math.min(a,B-1),den=1000n*p**BigInt(E),v=Array(B).fill(0n);let mass=Array.from({length:B-1},(_,e)=>{let [n,d]=getmass(P[i],a,cn,e);return n===0n?0n:(den/d)*n});for(let u=1;u<B;u++)if(w[u]>0n)for(let e=0;u*(e+1)<B;e++)if(mass[e]>0n){v[u*(e+1)]+=w[u]*mass[e];trans++}W*=den;w=v;m=times(m,[ad+an,ad]);}
return {L,B,trans}}

const cases=[
  {
    "r": 49,
    "om": 7,
    "cap3": -1,
    "cap5": -1,
    "cap7": -1,
    "cs": [
      2000,
      1333,
      1429,
      1500,
      1333,
      1500,
      1571,
      1400,
      1500,
      1500,
      1538,
      1615,
      1533,
      1529,
      1706,
      1667,
      1571,
      1522,
      1800,
      1696,
      1640,
      1571,
      1600,
      1667,
      1889,
      1828,
      1800,
      1750,
      1909,
      1970,
      1889,
      1865,
      1762,
      1744,
      1857,
      1800,
      1930,
      2263,
      2171,
      2143,
      2021,
      2000,
      1960,
      1941,
      2561,
      2362,
      2306,
      2280,
      2231
    ],
    "label": "7 absent, r<=49"
  },
  {
    "r": 12,
    "om": 11,
    "cap3": -1,
    "cap5": -1,
    "cap7": -1,
    "cs": [
      2000,
      1333,
      1500,
      1500,
      1600,
      1800,
      1692,
      1750,
      2143,
      2000,
      2500,
      2333
    ],
    "label": "11 absent, r<=12"
  },
  {
    "r": 10,
    "om": 13,
    "cap3": -1,
    "cap5": -1,
    "cap7": -1,
    "cs": [
      2000,
      1333,
      1500,
      1667,
      1600,
      1800,
      1833,
      2000,
      2143,
      3000
    ],
    "label": "13 absent, r<=10"
  },
  {
    "r": 10,
    "om": 0,
    "cap3": 3,
    "cap5": -1,
    "cap7": 1,
    "cs": [
      1929,
      1333,
      1400,
      1667,
      1500,
      2000,
      1800,
      2200,
      2333,
      2143
    ],
    "label": "r<=10,v3<=3,v7=1"
  },
  {
    "r": 9,
    "om": 0,
    "cap3": 3,
    "cap5": 2,
    "cap7": -1,
    "cs": [
      1929,
      1316,
      1500,
      1667,
      1500,
      2000,
      1800,
      2200,
      2333
    ],
    "label": "r<=9,v3<=3,v5<=2"
  },
  {
    "r": 10,
    "om": 0,
    "cap3": 4,
    "cap5": 2,
    "cap7": 1,
    "cs": [
      1976,
      1316,
      1400,
      1667,
      1500,
      1600,
      1800,
      2200,
      2333,
      2143
    ],
    "label": "r<=10,v3<=4,v5<=2,v7=1"
  },
  {
    "r": 9,
    "om": 0,
    "cap3": 4,
    "cap5": -1,
    "cap7": 1,
    "cs": [
      1976,
      1333,
      1400,
      1667,
      1500,
      2000,
      1800,
      2200,
      2333
    ],
    "label": "r<=9,v3<=4,v7=1"
  }
];
const reported=[
  "999279191",
  "980127814",
  "986757662",
  "976754295",
  "991395531",
  "991167911",
  "989355457"
];
let transitions=0;
for(let i=0;i<cases.length;i++){
 const z=cases[i], [P,A,C,S,B]=setup(z);
 assert.equal(P.length,C.length);
 assert(P.every((p,j)=>1000n<=C[j]&&C[j]<=1000n*BigInt(p)));
 assert(S.every(([n,d])=>n>0n&&BigInt(B)*n>=d));
 const u=interval(z,10n**30n),v=interval(z,10n**40n),ex=exactDP(z);
 const [n,d]=ex.L;
 assert(n<d);
 assert(n*10n**30n<=u.L*d);
 assert(n*10n**40n<=v.L*d);
 const upper=ceil(1000000000n*n,d);
 assert.equal(upper.toString(),reported[i]);
 assert.equal(ex.trans,u.trans);assert.equal(ex.trans,v.trans);
 transitions+=ex.trans;
 console.log(z.label,'upper=',upper.toString()+'/10^9','B=',B,'transitions=',ex.trans,'denominator digits=',d.toString().length);
}
console.log('ALL PASS',transitions,'product-state transitions; exact rational plus two independent directed grids.');

