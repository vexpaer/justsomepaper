function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
function F(a,b=1){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}if(!b)throw Error("division zero");let g=gcd(a,b);return[a/g,b/g]}
const A=(x,y)=>F(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),N=x=>[-x[0],x[1]],S=(x,y)=>A(x,N(y)),M=(x,y)=>F(x[0]*y[0],x[1]*y[1]),D=(x,y)=>F(x[0]*y[1],x[1]*y[0]),Q=x=>M(x,x),lt=(x,y)=>x[0]*y[1]<y[0]*x[1],min=(x,y)=>lt(x,y)?x:y,max=(x,y)=>lt(x,y)?y:x,num=x=>Number(x[0])/Number(x[1]);
const z=F(0),one=F(1),two=F(2),pow=(x,k)=>k?M(x,pow(x,k-1)):one,sum=(...x)=>x.reduce(A,z);function isqrt(x){if(x<2n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let v=(y+x/y)/2n;if(v>=y)return y;y=v}}
const scale=1000000n;function sqrtUp(x){let t=isqrt(x[0]*scale*scale/x[1]);return F(t+1n,scale)}
function audit(n,P,R,T){
let nn=F(n),ns=F(n*n),nc=F(n**3),L=F(n-2,2),S2=M(nn,L),rmin=F(n*n,3),step=D(S(ns,rmin),F(P)),base=M(nn,pow(L,3)),b=F(n-4,4);
let target=D(Array.from({length:6},(_,i)=>F(n-i)).reduce(M,one),F(32)),worst=z,where,fail=0,checks=0;
const q2=x=>S(D(A(ns,x),F(4)),nn),q3=(x,y)=>S(D(sum(ns,M(F(3),x),y),F(8)),nn),f3lo=x=>D(Q(x),nn),f3hi=x=>min(M(nn,x),A(D(nc,F(9)),M(F(5*n,3),S(x,rmin)))),s3=x=>S(M(nn,Q(L)),q2(x));
const s4=(q2v,q3v,t3)=>sum(base,M(S(F(3),M(two,L)),q2v),q3v,N(D(A(nc,t3),F(8))),nn);
const tri=(q,f)=>S(S(D(A(nc,f),F(8)),nn),M(F(3),q));
const par=(cap,prev,den)=>{let w=min(cap,D(M(L,M(F(den),prev)),two));return S(M(L,w),D(Q(w),M(F(den),prev)))};
for(let i=0;i<P;i++){
 let lo=A(rmin,M(F(i),step)),hi=A(lo,step),ql=q2(lo),qh=q2(hi),s3l=s3(hi),s3h=s3(lo);
 let flo=f3lo(lo),fhi=f3hi(hi),df=D(S(fhi,flo),F(R)),mhi= min(F(n*n,4),S(hi,D(Q(lo),ns))),dm=D(mhi,F(T));
 let lam=min(nn,A(F(n,3),sqrtUp(M(F(2,3),S(hi,rmin)))));
 for(let j=0;j<R;j++)for(let k=0;k<T;k++){
  let fl=A(flo,M(F(j),df)),fh=A(fl,df),ml=M(F(k),dm),mh=A(ml,dm),cl=max(q3(lo,ml),D(Q(ql),S2)),ch=q3(hi,mh);
  let tl=max(z,tri(qh,fl)),th=tri(ql,fh),T4lo=sum(pow(L,4),D(max(D(Q(lo),F(3)),D(Q(fl),hi)),F(16)),N(D(fh,two)),M(F(3,2),lo),F(-n-1));
  let qsqhi=sum(M(nn,Q(b)),D(M(b,hi),two),D(fh,F(16)));
  let T2hi=min(th,sum(D(sum(nc,M(nn,hi),M(two,fh),M(lam,mh)),F(16)),N(D(A(ns,lo),F(4))),N(M(two,cl))));
  let Q4lo=D(Q(cl),qh);
  let s5hi=max(z,sum(M(nn,pow(L,4)),N(M(M(F(3),Q(L)),ql)),N(M(M(two,L),tl)),N(T4lo),M(M(two,L),ch),M(F(3),qsqhi),M(F(3),T2hi),N(M(two,Q4lo))));
  let s4l=max(z,s4(qh,cl,fh)),s4h=s4(ql,ch,fl);
  let loss=max(z,S(D(Q(s3l),M(two,S2)),S(M(L,qh),cl)));
  s5hi=min(s5hi,max(z,S(par(s4h,s3h,n-3),loss)));
  let Z5hi=sum(M(Q(L),qh),N(D(Q(ql),nn)),N(M(S(L,one),cl)),N(D(Q(tl),s3h)));
  let v=max(z,S(par(s5hi,s4h,n-4),max(z,S(D(Q(s4l),M(two,s3h)),Z5hi))));
  if(lt(worst,v)){worst=v;where=[i,j,k]}if(!lt(v,target))fail++;checks++;
 }
}
if(!lt(worst,F(145)))throw Error('145 bound failed');if(fail)throw Error('continuous enclosure failed: '+fail);return {n,P,R,T,checks,fail,worst:num(worst),worstExact:worst.map(String),target:num(target),where};
}
console.log(audit(7,128,16,16));