const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a};const r=(a,b=1n)=>{let g=gcd(a,b);return[a/g,b/g]};const q=n=>[BigInt(n),1n],one=q(1),zero=q(0);const add=([a,b],[c,d])=>{let g=gcd(b,d);return r(a*(d/g)+c*(b/g),b*(d/g))};const mul=([a,b],[c,d])=>{let g=gcd(a,d),h=gcd(c,b);return r(a/g*(c/h),b/h*(d/g))};const neg=([a,b])=>[-a,b],sub=(a,b)=>add(a,neg(b)),lc=(a,b)=>a/gcd(a,b)*b;const max=(a,b)=>a[0]*b[1]>=b[0]*a[1]?a:b,min=(a,b)=>a[0]*b[1]<=b[0]*a[1]?a:b;const pr=s=>{let[a,b='1']=s.split('/');return r(BigInt(a),BigInt(b))};const sigma=(p,a)=>a===Infinity?r(1n,p-1n):r(p**BigInt(a)-1n,(p-1n)*p**BigInt(a));

function calc(ls,mstr,bStar,cs,heights,P,h,K5=4) {
 const m=[pr(mstr),sub(one,pr(mstr))],u=ls.map((l,b)=>Array.from({length:h},(_,i)=>min(m[b],mul(m[b],r(3n**BigInt(h-i-1),BigInt(l)))))),rho=[r(4n,3n),r(4n,3n)];
 if(bStar===1)rho[1]=r(20n,11n);
 let L=bStar===0?mul(m[0],r(4n,15n)):zero;
 L=add(L,max(mul(r(1n,15n),u[0][0]),mul(bStar===1?r(1n,11n):r(1n,15n),u[1][0])));
 for(let i=1;i<h;i++)L=add(L,max(mul(r(1n,3n),u[0][i]),mul(bStar===1?r(5n,11n):r(1n,3n),u[1][i])));
 const caps5=rho.map(x=>Array.from({length:K5},(_,i)=>mul(x,r(1n,5n**BigInt(i+1))))),cut=[zero,one,...caps5.flat()].sort((x,y)=>x[0]*y[1]<y[0]*x[1]?-1:x[0]*y[1]>y[0]*x[1]?1:0).filter((x,i,a)=>i===0||x[0]*a[i-1][1]!==a[i-1][0]*x[1]);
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
  const tc=mul(mul(mul(cap[i],sigma(p,a)),mean),mul(q(h+1),add(mul(m[0],r(1n,3n*5n**BigInt(K5))),mul(m[1],bStar===1?r(5n,11n*5n**BigInt(K5)):r(1n,3n*5n**BigInt(K5)))))); L=add(L,add(stage,tc));if(i===P.length-1)break;
  let emax=Math.min(a,B-1),den=cd*p**BigInt(emax),arr=Array(B).fill(0n);
  const mass=Array.from({length:emax+1},(_,e)=>e===0?den-c*p**BigInt(emax-1):e===emax?c:c*(p-1n)*p**BigInt(emax-e-1));
  for(let j=1;j<B;j++)if(w[j])for(let e=0;e<=emax&&j*(1+e)<B;e++)arr[j*(1+e)]+=w[j]*mass[e];
  w=arr;W*=den;mean=mul(mean,add(one,mul(cap[i],sigma(p,a))));
 }return L;
}

const caps=['3/2','53/32','3/2','7/4','15/8','35/16','37/16'];
for (const [name,h,P,heights,K5] of [
['22a',4,[7,11,13,17,19,23,29],[2,1,Infinity,1],6],
['22b',4,[7,11,13,17,19,29,31],[2,Infinity,Infinity,1],6],
['22c',5,[7,11,13,17,23,29,31],[2],6],
['22d',5,[7,11,13,17,23,29,31],[Infinity,Infinity,Infinity,1],6],
['22e',6,[7,11,13,17,23,29,31],[Infinity,Infinity,1],5]]) {
 let worst=zero,count=0;
 for(let mask=0;mask<2**(h-2);mask++){
  const ls=[2*3**(h-2),3**(h-1)];
  for(let j=0;j<h-2;j++)ls[(mask>>j)&1]-=3**(h-3-j);
  for(let b=0;b<2;b++){
   let m=b===0?ls[0]+'/'+(ls[0]+ls[1]):(15*ls[0])+'/'+(15*ls[0]+11*ls[1]);
   let cs=caps;
   const special=h===5 && ls[0]===41 && ls[1]===81 && b===1;
   if(special&&name==='22c'){m='51501/125500';cs=['95/64',...caps.slice(1)]}
   if(special&&name==='22d'){cs=['3/2','53/32','49/32','29/16','31/16','69/32','9/4']}
   if(process.argv.includes('--repair-only')&&!special)continue;
   const [n,d]=calc(ls,m,b,cs,heights,P,h,K5),upper=(n*1000000000n+d-1n)/d;
   console.log(name,h,ls.join('+'),b,upper.toString()+'/10^9',n.toString()+'/'+d.toString(),n<d?'PASS':'FAIL');
   
   if(n>=d)throw Error('failed');
   worst=max(worst,[n,d]);count++;
  }
 }
 console.log(name,'checks',count,'max',((worst[0]*1000000000n+worst[1]-1n)/worst[1]).toString()+'/10^9');
}
