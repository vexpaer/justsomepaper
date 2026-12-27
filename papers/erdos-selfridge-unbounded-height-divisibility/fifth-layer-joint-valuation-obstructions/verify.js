const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a};const r=(a,b=1n)=>{let g=gcd(a,b);return[a/g,b/g]};const q=n=>[BigInt(n),1n],one=q(1),zero=q(0);const add=([a,b],[c,d])=>{let g=gcd(b,d);return r(a*(d/g)+c*(b/g),b*(d/g))};const mul=([a,b],[c,d])=>{let g=gcd(a,d),h=gcd(c,b);return r(a/g*(c/h),b/h*(d/g))};const neg=([a,b])=>[-a,b],sub=(a,b)=>add(a,neg(b)),lc=(a,b)=>a/gcd(a,b)*b;const max=(a,b)=>a[0]*b[1]>=b[0]*a[1]?a:b,min=(a,b)=>a[0]*b[1]<=b[0]*a[1]?a:b;const pr=s=>{let[a,b='1']=s.split('/');return r(BigInt(a),BigInt(b))};const sigma=(p,a)=>a===Infinity?r(1n,p-1n):r(p**BigInt(a)-1n,(p-1n)*p**BigInt(a));

function calc(ls,mstr,bStar,cs,heights,P=[7,11,13,17,19,23,29]) {
 const h=5,m=[pr(mstr),sub(one,pr(mstr))],u=ls.map((l,b)=>Array.from({length:h},(_,i)=>min(m[b],mul(m[b],r(3n**BigInt(h-i-1),BigInt(l)))))),rho=[r(1n,19n),r(1n,19n)];
 if(bStar===1)rho[1]=r(1n,14n);
 let L=bStar===0?mul(m[0],r(5n,19n)):zero;
 L=add(L,max(mul(rho[0],u[0][0]),mul(rho[1],u[1][0])));
 for(let i=1;i<h;i++)L=add(L,mul(q(6),max(mul(rho[0],u[0][i]),mul(rho[1],u[1][i]))));
 const caps5=rho.map(x=>[mul(q(5),x),x]),cut=[zero,one,...caps5.flat()].sort((x,y)=>x[0]*y[1]<y[0]*x[1]?-1:x[0]*y[1]>y[0]*x[1]?1:0).filter((x,i,a)=>i===0||x[0]*a[i-1][1]!==a[i-1][0]*x[1]);
 const t5=[];for(let i=0;i<cut.length-1;i++){let lo=cut[i],hi=cut[i+1],mid=mul(add(lo,hi),r(1n,2n));let k=caps5.map(xs=>1+xs.reduce((t,x)=>t+(x[0]*mid[1]>=mid[0]*x[1]?1:0),0));t5.push({k:k.map(BigInt),pt:sub(hi,lo)})}
 if(t5.reduce((acc,x)=>add(acc,x.pt),zero)[0]!==1n)throw Error('5 measure');
 const cap=cs.map(pr),D=u.flat().concat(m).map(x=>x[1]).reduce(lc,1n),U=u.map(a=>a.map(([n,d])=>n*(D/d))),mD=m.map(([n,d])=>n*(D/d)),len=U.map(a=>a.map((x,i)=>x-(a[i+1]??0n)));
 const B=64,NB=2**h;let w=Array(B).fill(0n),W=1n,mean=one;w[1]=1n;
 const pref=Array.from({length:NB},(_,mask)=>Array.from({length:h},(_,i)=>{let n=0;for(let d=0;d<=i;d++)n+=(mask>>d)&1;return n}));
 const M=U[0].map((x,d)=>x>=U[1][d]?x:U[1][d]),S=M.reduce((a,b)=>a+b,0n),sumU=U.map(a=>a.reduce((x,y)=>x+y,0n));
 for(let i=0;i<P.length;i++){
  let p=BigInt(P[i]),a=heights[i]??Infinity,[c,cd]=cap[i],[s,sd]=sigma(p,a),fd=cd*sd;
  if(c<cd||c>p*cd||BigInt(B)*c*s<(c-cd)*sd)throw Error('cap/tail');
  const f=z=>{let t=(cd-c)*sd+c*s*z;return t>0n?t:0n};
  let wc=w.reduce((a,b)=>a+b,0n),mc=w.reduce((a,b,j)=>a+BigInt(j)*b,0n),pt=r(W-wc,W),mt=sub(mean,r(mc,W));let stage=zero;
  for(let A=0;A<NB;A++){
   let inter=U[0].reduce((t,x,d)=>t+U[(A>>d)&1][d]-M[d],0n),valA=zero;
   for(const {k,pt:p5} of t5){
    let kmin=k[0]<k[1]?k[0]:k[1],sum=0n, slope=mD[0]*k[0]+mD[1]*k[1]+(k[0]-kmin)*sumU[0]+(k[1]-kmin)*sumU[1]+kmin*S;
    for(let j=1;j<B;j++)if(w[j]){
      let jn=BigInt(j),Ub=k.map(t=>t*jn),uc=kmin*jn,best=0n;
      // For fixed A, optimize D by dynamic programming over the cumulative
      // count of depths assigned to branch 1, not by enumerating masks.
      let dp=[0n];
      for(let d=0;d<h;d++){
        const next=[];
        for(let t=0;t<=d+1;t++){
          const k1=BigInt(pref[A][d])+(uc-1n)*BigInt(t), k0=BigInt(d+1)*uc-k1;
          const z=len[0][d]*f(Ub[0]+(Ub[0]-uc)*BigInt(d+1)+k0)+len[1][d]*f(Ub[1]+(Ub[1]-uc)*BigInt(d+1)+k1);
          const prev=t===0?dp[0]:t===d+1?dp[d]:(dp[t]>=dp[t-1]?dp[t]:dp[t-1]);
          next.push(prev+z);
        }
        dp=next;
      }
      best=dp.reduce((a,b)=>a>=b?a:b,0n);
      sum+=w[j]*best;
    }
    let tail=add(mul(r(cd-c,cd),pt),mul(r(c*s,fd*D),add(mul([slope,1n],mt),mul([inter,1n],pt))));
    valA=add(valA,mul(p5,add(r(sum,W*D*fd),tail)));
   }stage=max(stage,valA);
  }
  L=add(L,stage);if(i===P.length-1)break;
  let emax=Math.min(a,B-1),den=cd*p**BigInt(emax),arr=Array(B).fill(0n);
  const mass=Array.from({length:emax+1},(_,e)=>e===0?den-c*p**BigInt(emax-1):e===emax?c:c*(p-1n)*p**BigInt(emax-e-1));
  for(let j=1;j<B;j++)if(w[j])for(let e=0;e<=emax&&j*(1+e)<B;e++)arr[j*(1+e)]+=w[j]*mass[e];
  w=arr;W*=den;mean=mul(mean,add(one,mul(cap[i],sigma(p,a))));
 }return L;
}
const caps=['3/2','53/32','3/2','7/4','15/8','35/16','37/16'];
const P=[7,11,13,17,19,23,29];
function bounded(pairs) {
 let a=Array(7).fill(Infinity);
 for(const [p,e] of pairs)a[P.indexOf(p)]=e;
 return a
}
const cases=[
 ['v11=1',P,bounded([[11,1]])],
 ['no23',[7,11,13,17,19,29,31],[]],
];
const patterns=[
 [[7,2],[13,1]], [[13,1],[17,1]], [[13,1],[19,1]],
 [[7,2],[17,1],[19,1]], [[7,2],[17,1],[23,1]],
 [[13,1],[23,1],[29,1]], [[7,2],[19,1],[23,1],[29,1]],
 [[17,1],[19,1],[23,1],[29,1]],
];
const absent29=[
 [[7,2],[17,1]], [[13,1],[23,1]],
 [[7,2],[19,1],[23,1]], [[17,1],[19,1],[23,1]],
];
for(const s of patterns)cases.push([s.map(x=>x.join('^')).join('+'),P,bounded(s)]);
for(const s of absent29)cases.push(['no29+'+s.map(x=>x.join('^')).join('+'),[7,11,13,17,19,23,31],bounded(s)]);
let count=0;
for(const [label,p,hs] of cases){
 let worst=zero, worstloc='';
 for(let mask=0;mask<8;mask++){
  const ls=[54,81];for(let j=0;j<3;j++)ls[(mask>>j)&1]-=3**(2-j);
  for(const b of [0,1]){
   const m=b===0?ls[0]+'/122':(19*ls[0])+'/'+(19*ls[0]+14*ls[1]);
   const v=calc(ls,m,b,caps,hs,p),[n,d]=v,upper=(n*1000000000n+d-1n)/d;
   console.log(label,ls.join('+'),'branch='+b,upper.toString()+'/10^9',n.toString()+'/'+d.toString(),n<d?'PASS':'FAIL');
   if(n>=d)throw Error('failed');if(max(worst,v)===v){worst=v;worstloc=ls.join('+')+' case '+b}
   count++;
  }
 }
 const [n,d]=worst;
 console.log('SUMMARY',label,((n*1000000000n+d-1n)/d).toString()+'/10^9',worstloc);
}
console.log('ALL PASS '+count);
// Independent finite corollary: enumerate surviving low-prime masks.
{
 const D=3n**5n*5n**2n*7n**2n*11n**2n*13n*17n*19n*23n;
 if(D!==3478575575475n)throw Error('mandatory product');
 const patterns=[[7,13],[13,17],[13,19],[7,17,19],[7,17,23],[13,23,29],[7,19,23,29],[17,19,23,29]];
 const extra=[[7,17],[13,23],[7,19,23],[17,19,23]];
 for(const present of [true,false]){
  const primes=present?[7,13,17,19,23,29]:[7,13,17,19,23],forbidden=patterns.concat(present?[]:extra);
  let smallest=null,count=0,minimumMask=0;
  for(let mask=0;mask<(1<<primes.length);mask++){
   const low=new Set(primes.filter((_,i)=>!(mask&(1<<i))));
   if(forbidden.some(s=>s.every(p=>low.has(p))))continue;
   let L=D*(present?29n:31n);
   for(let i=0;i<primes.length;i++)if(mask&(1<<i))L*=BigInt(primes[i]);
   count++;if(smallest===null||L<smallest){smallest=L;minimumMask=mask;}
  }
  if(count!==(present?27:11)||smallest!==(present?156059336042534925n:166822048873054575n))throw Error('mask certificate');
  console.log('conditional finite minimum',present?'29 present':'29 absent',smallest.toString(),count+' surviving masks','higher exponents',primes.filter((_,i)=>minimumMask&(1<<i)).join(','),'PASS');
 }
}
