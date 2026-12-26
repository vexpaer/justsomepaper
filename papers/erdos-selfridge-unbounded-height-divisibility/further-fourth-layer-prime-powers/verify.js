const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a};const r=(a,b=1n)=>{let g=gcd(a,b);return[a/g,b/g]};const q=n=>[BigInt(n),1n],one=q(1),zero=q(0);const add=([a,b],[c,d])=>{let g=gcd(b,d);return r(a*(d/g)+c*(b/g),b*(d/g))};const mul=([a,b],[c,d])=>{let g=gcd(a,d),h=gcd(c,b);return r(a/g*(c/h),b/h*(d/g))};const neg=([a,b])=>[-a,b],sub=(a,b)=>add(a,neg(b)),lc=(a,b)=>a/gcd(a,b)*b;const max=(a,b)=>a[0]*b[1]>=b[0]*a[1]?a:b,min=(a,b)=>a[0]*b[1]<=b[0]*a[1]?a:b;const pr=s=>{let[a,b='1']=s.split('/');return r(BigInt(a),BigInt(b))};const sigma=(p,a)=>a===Infinity?r(1n,p-1n):r(p**BigInt(a)-1n,(p-1n)*p**BigInt(a));

function calc(ls,mstr,bStar,cs,heights) {
 const h=4,P=[7,11,13,17,19,23,29],m=[pr(mstr),sub(one,pr(mstr))],u=ls.map((l,b)=>Array.from({length:h},(_,i)=>min(m[b],mul(m[b],r(3n**BigInt(h-i-1),BigInt(l)))))),rho=[r(1n,19n),r(1n,19n)];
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
      for(let V=0;V<NB;V++){
       let val=0n;for(let d=0;d<h;d++){
        let k1=BigInt(pref[A][d])+(uc-1n)*BigInt(pref[V][d]), k0=BigInt(d+1)*uc-k1;
        val+=len[0][d]*f(Ub[0]+(Ub[0]-uc)*BigInt(d+1)+k0)+len[1][d]*f(Ub[1]+(Ub[1]-uc)*BigInt(d+1)+k1)}
       if(val>best)best=val;
      }sum+=w[j]*best;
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
const C7=['95/64','53/32','3/2','103/64','115/64','35/16','149/64'], C17=['3/2','53/32','3/2','115/64','115/64','35/16','149/64'];
const T4=[[[14,27],'19/46'],[[15,26],'11/25'],[[17,24],'23/50'],[[18,23],'23/50']];
let count=0;for(const [ls,m] of T4)for(const b of [0,1])for(const [label,cs,hs] of [['v7=2',C7,[2]],['v17=1',C17,[Infinity,Infinity,Infinity,1]]]){
 const [n,d]=calc(ls,b===0?ls[0]+'/41':m,b,cs,hs),upper=(n*1000000000n+d-1n)/d;
 console.log(label,ls.join('+'),'branch='+b,upper.toString()+'/10^9',n.toString()+'/'+d.toString(),n<d?'PASS':'FAIL');if(n>=d)throw Error('failed');count++;
}
console.log('ALL PASS '+count)
