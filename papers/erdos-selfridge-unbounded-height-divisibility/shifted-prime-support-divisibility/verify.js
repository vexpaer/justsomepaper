const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a};const r=(a,b=1n)=>{let g=gcd(a,b);return[a/g,b/g]};const q=n=>[BigInt(n),1n],one=q(1),zero=q(0);const add=([a,b],[c,d])=>{let g=gcd(b,d);return r(a*(d/g)+c*(b/g),b*(d/g))};const mul=([a,b],[c,d])=>{let g=gcd(a,d),h=gcd(c,b);return r(a/g*(c/h),b/h*(d/g))};const neg=([a,b])=>[-a,b],sub=(a,b)=>add(a,neg(b)),lc=(a,b)=>a/gcd(a,b)*b;const max=(a,b)=>a[0]*b[1]>=b[0]*a[1]?a:b,min=(a,b)=>a[0]*b[1]<=b[0]*a[1]?a:b;const pr=s=>{let[a,b='1']=s.split('/');return r(BigInt(a),BigInt(b))};const sigma=(p,a)=>a===Infinity?r(1n,p-1n):r(p**BigInt(a)-1n,(p-1n)*p**BigInt(a));
function calc(P,h,ls,mstr,cs,heights){
 const m=[pr(mstr),sub(one,pr(mstr))],u=ls.map((l,b)=>Array.from({length:h},(_,i)=>min(m[b],mul(m[b],r(3n**BigInt(h-i-1),BigInt(l)))))),cap=cs.map(pr),D=u.flat().map(x=>x[1]).reduce(lc,1n),U=u.map(a=>a.map(([n,d])=>n*(D/d))),len=U.map(a=>a.map((x,i)=>x-(a[i+1]??0n)));
 const B=64, NB=2**h; let w=Array(B).fill(0n),W=1n,mean=one,L=zero;w[1]=1n;
 const pref=Array.from({length:NB},(_,mask)=>Array.from({length:h},(_,i)=>{let n=0;for(let d=0;d<=i;d++)n+=(mask>>d)&1;return n}));
 const M=U[0].map((x,d)=>x>=U[1][d]?x:U[1][d]),slo=D+M.reduce((a,b)=>a+b,0n);
 for(let i=0;i<P.length;i++){
   let p=BigInt(P[i]),a=heights[i]??Infinity,[c,cd]=cap[i],[s,sd]=sigma(p,a),fd=cd*sd;
   if(c<cd||c>p*cd||64n*c*s<(c-cd)*sd)throw Error('cap or tail');
   const f=z=>{let t=(cd-c)*sd+c*s*z;return t>0n?t:0n};
   let wc=w.reduce((a,b)=>a+b,0n),mc=w.reduce((a,b,j)=>a+BigInt(j)*b,0n),pt=r(W-wc,W),mt=sub(mean,r(mc,W));let stage=zero;
   for(let A=0;A<NB;A++){
     let inter=U[0].reduce((t,x,d)=>t+U[(A>>d)&1][d]-M[d],0n),sum=0n;
     for(let j=1;j<B;j++)if(w[j]){let best=0n;for(let V=0;V<NB;V++){let val=0n;for(let d=0;d<h;d++){let k=pref[A][d]+(j-1)*pref[V][d];val+=len[0][d]*f(BigInt(j+(d+1)*j-k))+len[1][d]*f(BigInt(j+k))}if(val>best)best=val}sum+=w[j]*best}
     let tail=add(mul(r(cd-c,cd),pt),mul(r(c*s,fd*D),add(mul([slo,1n],mt),mul([inter,1n],pt))));
     stage=max(stage,add(r(sum,W*D*fd),tail))
   }
   L=add(L,stage);if(i===P.length-1)break;
   let emax=Math.min(a,B-1),den=cd*p**BigInt(emax),arr=Array(B).fill(0n);
   const mass=Array.from({length:emax+1},(_,e)=>e===0?den-c*p**BigInt(emax-1):e===emax?c:c*(p-1n)*p**BigInt(emax-e-1));
   for(let j=1;j<B;j++)if(w[j])for(let e=0;e<=emax&&j*(1+e)<B;e++)arr[j*(1+e)]+=w[j]*mass[e];
   w=arr;W*=den;mean=mul(mean,add(one,mul(cap[i],sigma(p,a))));
 }return L
}

const P17=[5,7,11,13,19,23,29,31], P19=[5,7,11,13,17,23,29,31], P23=[5,7,11,13,17,19,29,31], P29=[5,7,11,13,17,19,23,31], P=[5,7,11,13,17,19,23,29];
const C=['11/8','3/2','13/8','3/2','13/8','29/16','35/16','37/16'], C17=['23/16','49/32','13/8','53/32','59/32','17/8','35/16','73/32'];
const T4=[[[14,27],'3/8'],[[15,26],'41/100'],[[17,24],'9/20'],[[18,23],'9/20']],T5=[[[41,81],'3/8'],[[42,80],'3/8'],[[44,78],'3/8'],[[45,77],'3/8'],[[50,72],'50/122'],[[51,71],'51/122'],[[53,69],'53/122'],[[54,68],'54/122']];
const cases=[];
for(const [ls,m] of T4){cases.push(['h4-no17', P17,4,ls,m,C,[]],['h4-v5=2-no19',P19,4,ls,m,C,[2]],['h4-v5=2-no23',P23,4,ls,m,C,[2]]);}
for(const [ls,m] of T5){cases.push(['h5-v5=2-no17',P17,5,ls,m,C17,[2]],['h5-v5=2-no19',P19,5,ls,m,C17,[2]]);}
for(const [label,ps,h,ls,m,cs,hs] of cases){const [n,d]=calc(ps,h,ls,m,cs,hs),upper=(n*1000000000n+d-1n)/d;if(n>=d)throw Error(label+' '+ls+' fails');console.log(label,ls.join('+'),upper.toString()+'/10^9', n.toString()+'/'+d.toString())}

console.log('ALL PASS '+cases.length);
