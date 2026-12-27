"use strict";
// Exact interval coverage of the unit-atom transverse cone proof.

const B=10n**12n;
const fl=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b);
const ce=(a,b)=>-fl(-a,b);
const m=(a,b)=>{const z=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]].sort((u,v)=>u<v?-1:u>v?1:0);return [fl(z[0],B),ce(z[3],B)];};
const d=(a,b)=>{if(b[0]<=0n)throw Error("denominator");return m(a,[fl(B*B,b[1]),ce(B*B,b[0])]);};
const plus=(a,b)=>[a[0]+b[0],a[1]+b[1]], neg=([a,b])=>[-b,-a], sub=(a,b)=>plus(a,neg(b));
const sq=a=>a[0]>=0n?m(a,a):a[1]<=0n?sq(neg(a)):[0n,ce(((-a[0]>a[1]?-a[0]:a[1])**2n),B)];
function isqrt(n){if(n<0n)throw Error("sqrt");if(n<2n)return n;let r=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let s=(r+n/r)>>1n;if(s>=r)return r;r=s;}}
const root=([a,b])=>[isqrt((a>0n?a:0n)*B),isqrt((b>0n?b:0n)*B)+1n];
const c=x=>[BigInt(x)*B,BigInt(x)*B], Q=(a,b)=>[fl(BigInt(a)*B,BigInt(b)),ce(BigInt(a)*B,BigInt(b))];
const one=c(1), two=c(2), four=c(4), half=Q(1,2);
function second(r,k){
 let q=m(k,r),x=m(half,plus(one,r)),h=root(sub(one,sq(q))),s=root(sub(one,sq(x)));
 let hp=neg(d(m(sq(k),r),h)),hpp=neg(d(sq(k),m(sq(h),h))),sp=neg(d(x,m(two,s))),spp=neg(d(one,m(four,m(sq(s),s))));
 let u=plus(one,m(two,m(r,s))),up=m(two,plus(s,m(r,sp))),upp=plus(m(four,sp),m(two,m(r,spp)));
 return plus(plus(m(hpp,u),m(two,m(hp,up))),plus(m(h,upp),m(k,plus(two,m(c(6),r)))));
}
function G(r,k){let x=m(half,plus(one,r)),q=m(k,r),h=root(sub(one,sq(q))),s=root(sub(one,sq(x)));return plus(m(h,plus(one,m(two,m(r,s)))),m(two,m(r,m(x,q))));}
let gpp=-B*999n,count=0, minimum=B*99n;
for(const [kn,kd,rn,rd] of [[2,3,3,5],[4,3,3,5],[1,2,1,3],[3,2,1,3]]){
 const k=Q(kn,kd),r=Q(rn,rd);
 for(let i=0;i<1000;i++){
  let box=[fl(r[0]*BigInt(i),1000n),ce(r[1]*BigInt(i+1),1000n)], hi=second(box,k)[1];
  if(hi>=0n)throw Error("concavity "+[kn,kd,i,hi]);if(hi>gpp)gpp=hi;count++;
 }
 // (4/3,3/5) equality is exact at q=x=4/5, evaluated in proof.
 if(kn!==4){
  let target=plus(one,m(Q(rd===5?4:3,rd===5?3:2),r));
  if(sub(G(r,k),target)[0]<=0n)throw Error("endpoint");
 }
}
for(const [L,a] of [...[3,5,7,9,11,13,15,17,19].map(v=>[v,1]),[4,2],[3,3],[4,4]]){
 const N=L+a, T=sub(plus(m(half,root(c(N*N-1))),m(half,root(c(3)))),one);
 const x=d(T,c(L)),s=root(sub(one,sq(x)));
 const lo=a===L?Q(1,2):c(-1),hi=c(1);
 for(let i=0;i<400;i++){
  let y=[lo[0]+fl((hi[0]-lo[0])*BigInt(i),400n),lo[1]+ce((hi[1]-lo[1])*BigInt(i+1),400n)];
  let q=d(a===L?sub(c(a),y):plus(c(a),y),c(L)),h=root(sub(one,sq(q))),r=root(sub(one,sq(y)));
  let jlow=m(half,sub(m(c(L),h),r))[0];if(jlow<0n)jlow=0n;
  let margin=jlow+sub(m(c(a),plus(m(x,q),m(s,h))),T)[0];
  if(margin<=0n)throw Error("finite "+[L,a,i,margin]);if(margin<minimum)minimum=margin;count++;
 }
}
console.log({count, gpp:gpp.toString(), minFinite:minimum.toString(),denom:B.toString()});
