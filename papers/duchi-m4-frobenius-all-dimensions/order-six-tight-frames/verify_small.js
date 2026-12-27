
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
function F(a,b=1){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}if(!b)throw Error('division by zero');let g=gcd(a,b);return[a/g,b/g]}
const A=(x,y)=>F(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),N=x=>[-x[0],x[1]],S=(x,y)=>A(x,N(y)),M=(x,y)=>F(x[0]*y[0],x[1]*y[1]),D=(x,y)=>F(x[0]*y[1],x[1]*y[0]),Q=x=>M(x,x),lt=(x,y)=>x[0]*y[1]<y[0]*x[1],min=(x,y)=>lt(x,y)?x:y,max=(x,y)=>lt(x,y)?y:x,num=x=>Number(x[0])/Number(x[1]);
const z=F(0),one=F(1),two=F(2);
function audit(n,parts){
 let nn=F(n),ns=F(n*n),L=F(n-2,2),S2=M(nn,L),C=S(F(3),M(two,L)),rmin=F(n*n,3),step=D(S(ns,rmin),F(parts));
 const q2=x=>S(D(A(ns,x),F(4)),nn);
 const q3hi=x=>S(D(S(A(ns,M(F(4),x)),D(Q(x),ns)),F(8)),nn);
 const q3lo=x=>max(S(D(A(ns,M(F(3),x)),F(8)),nn),D(Q(q2(x)),S2));
 const f3lo=x=>D(Q(x),nn),f3hi=x=>min(M(nn,x),A(F(n*n*n,9),M(F(5*n,3),S(x,rmin))));
 const s3=x=>S(M(nn,Q(L)),q2(x));
 const base=M(nn,M(L,Q(L))); 
 const s4=(q2v,q3v,t3)=>A(S(A(A(base,M(C,q2v)),q3v),D(A(F(n*n*n),t3),F(8))),nn);
 const par=(cap,prev,den)=>{let w=min(cap,D(M(L,M(F(den),prev)),two));return S(M(L,w),D(Q(w),M(F(den),prev)))};
 let worst=z,where=0;
 let target=F(1);for(let i=0;i<6;i++)target=M(target,F(n-i));target=D(target,F(32));
 for(let i=0;i<parts;i++){
  let lo=A(rmin,M(F(i),step)),hi=A(lo,step),qlo=q2(lo),qhi=q2(hi),c3lo=q3lo(lo),c3hi=q3hi(hi),s3lo=s3(hi),s3hi=s3(lo);if(!lt(z,s3lo))throw Error('s3 positivity');
  let s4lo=max(z,s4(qhi,c3lo,f3hi(hi))),s4hi=s4(qlo,c3hi,f3lo(lo));if(!lt(z,s4hi))throw Error('s4 positivity');
  let loss=max(z,A(S(D(Q(s3lo),M(two,S2)),M(L,qhi)),c3lo)),s5hi=max(z,S(par(s4hi,s3hi,n-3),loss));
  let tri=max(z,S(S(D(A(F(n*n*n),f3lo(lo)),F(8)),nn),M(F(3),qhi)));
  let upperZ=S(S(S(M(Q(L),qhi),D(Q(qlo),nn)),M(S(L,one),c3lo)),D(Q(tri),s3hi));
  let loss2=max(z,S(D(Q(s4lo),M(two,s3hi)),upperZ));
  let s6hi=max(z,S(par(s5hi,s4hi,n-4),loss2));
  if(!lt(s6hi,target))throw Error('interval failure n='+n+' i='+i+' ratio='+num(D(s6hi,target)));
  if(lt(worst,s6hi)){worst=s6hi;where=i;}
 }
 return {n,parts,worst:num(worst),target:num(target),ratio:num(D(worst,target)),where}
}
const ans=[];for(let n=8;n<=14;n++)ans.push(audit(n,1024));console.log(ans);
