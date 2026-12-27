"use strict";
// Exact outward-rounded rational box verification for the angular dual.

const B=10n**12n;
const fl=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b);
const ce=(a,b)=>-fl(-a,b);
const m=(a,b)=>{let z=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]].sort((a,b)=>a<b?-1:a>b?1:0);return [fl(z[0],B),ce(z[3],B)];};
const d=(a,b)=>{if(b[0]<=0n)throw Error("denom");return m(a,[fl(B*B,b[1]),ce(B*B,b[0])]);};
const plus=(a,b)=>[a[0]+b[0],a[1]+b[1]],minus=(a,b)=>[a[0]-b[1],a[1]-b[0]];
const sq=(a)=>a[0]>=0n?m(a,a):a[1]<=0n?sq([-a[1],-a[0]]):[0n,ce(((-a[0]>a[1]?-a[0]:a[1])**2n),B)];
function isqrt(n){if(n<0n)throw Error("sqrt");if(n<2n)return n;let r=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let s=(r+n/r)>>1n;if(s>=r)return r;r=s;}}
const root=a=>[isqrt(a[0]*B),isqrt(a[1]*B)+1n];
const c=n=>[n*B,n*B],v=x=>[x,x],clip=x=>x<-B?-B:x>B?B:x;
const one=c(1n),two=c(2n);
function F(t,p){if(t>=p)return B;return plus(m(v(t),v(p)),m(root(minus(one,sq(v(t)))),root(minus(one,sq(v(p))))))[0];}
let margin=B, count=0;
for(let i=1732n;i<1880n;i+=2n)for(let j=360n;j<840n;j+=2n){
 const M=[i*B/1000n,(i+2n)*B/1000n],q=[j*B/1000n,(j+2n)*B/1000n];
 const h=root(minus(one,sq(q))), p=minus(one,d(h,M))[1];
 const raw=d(minus(plus(sq(M),m(two,sq(q))),two),m(two,m(M,q)));
 const z=raw.map(clip),w=root(minus(one,sq(z))), L=m(q,z), T=m(h,w);
 const lo=F(clip(plus(L,T)[0]),p)+F(clip(minus(L,T)[0]),p)-M[1];
 if(lo<=0n)throw Error([i,j,lo].join(" "));
 if(lo<margin)margin=lo;
 count++;
}
if(count!==17760 || margin!==94409359370n)throw Error("unexpected certificate");
console.log(`${count} exact closed boxes; certified margin ${margin}/${B}`);
