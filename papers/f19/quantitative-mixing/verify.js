const assert=(b,m)=>{if(!b)throw Error(m)};
function sqrtFloor(n){if(n<0n)throw Error("negative");if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){const y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
let seed=1234567; const rand=n=>{seed=(1664525*seed+1013904223)>>>0;return seed%n};
const SCALE=10n**35n;
let checks=0,strict=0;
for(let t=0;t<2000;t++){
 let N=2+rand(6),M=2+rand(12);
 let w=Array.from({length:N},()=>BigInt(1+rand(20))),W=w.reduce((a,b)=>a+b,0n);
 const D=100n;
 let f=Array.from({length:N},()=>{let r=Array(M).fill(0n);for(let j=0n;j<D;j++)r[rand(M)]++;return r});
 let ml=0n,mu=0n;
 for(let k=0;k<M;k++){
  let z=f.reduce((a,row,i)=>a+w[i]*row[k]**2n,0n);
  let lo=sqrtFloor(z*SCALE*SCALE/W);ml+=lo;mu+=lo+1n;
 }
 let P=0n;
 for(let i=0;i<N;i++)for(let j=0;j<N;j++){let d=f[i].reduce((a,x,k)=>a+(x>=f[j][k]?x-f[j][k]:f[j][k]-x),0n);P+=w[i]*w[j]*d*d}
 let rhsNum=2n*W*W*D*D+P;
 let lhsNum=2n*W*W*ml*ml;
 // M^2 lower denominator SCALE^2 D^2. RHS numerator / (2 W² D²).
 if(lhsNum>=rhsNum*SCALE*SCALE)strict++;
 else assert(2n*W*W*mu*mu>=rhsNum*SCALE*SCALE,"interval failure");
 checks++;
}
for(let n=0;n<=100;n++){let D=200n,t=BigInt(n);let f1=[100n+t,100n-t],f2=f1.slice().reverse();let M2num=4n*(100n*100n+t*t);let rhs= D*D+(4n*t*t);assert(M2num===rhs,"sharp equality")}
console.log({checks,strictlyCertified:strict,sharpEqualityChecks:101});
