
function add(a,b){let c=Array(Math.max(a.length,b.length)).fill(0n);for(let i=0;i<c.length;i++)c[i]=(a[i]??0n)+(b[i]??0n);return c}
function neg(a){return a.map(x=>-x)}
function mul(a,b){let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c}
function pow(a,k){let c=[1n];for(let i=0;i<k;i++)c=mul(c,a);return c}
function scale(a,s){return a.map(x=>x*s)}
function weights(m){let es=[];for(let i=0;i<m;i++)for(let j=i+2;j<m;j++)es.push([i,j]);let cnt=new Map(es.map(v=>[v.join(),0]));for(let a=0;a<es.length;a++)for(let b=0;b<a;b++){let [i,j]=es[a],[k,l]=es[b];if((i===k&&Math.abs(j-l)===1)||(i===l&&Math.abs(j-k)===1)||(j===k&&Math.abs(i-l)===1)||(j===l&&Math.abs(i-k)===1))continue;let p=j<l?[i,j]:l<j?[k,l]:[Math.min(i,k),Math.max(i,k)];cnt.set(p.join(),cnt.get(p.join())+1)}let C=Array(m).fill(0);for(let [v,n] of cnt){let [i,j]=v.split(",").map(Number);C[j-i]+=n}return C}
const C=weights(6);if(C.join()!=="0,0,20,10,3,0")throw Error("incidence allocation");
let n=[0n,1n],N=[-2n,1n],a=[-6n,1n],D=3n**5n,upper=scale(mul(n,pow(N,5)),D);
for(let l=2;l<6;l++){let base=add(add(scale(pow(N,l),D),scale(pow(a,l),3n**BigInt(6-l))),scale([-4n,1n],D*(-2n)**BigInt(l)));upper=add(upper,scale(mul(base,pow(N,5-l)),-BigInt(6-l)));if(C[l])upper=add(upper,scale(mul(base,pow(N,4-l)),BigInt(2*C[l])))}
let iid=scale(n,D);for(let i=1;i<6;i++)iid=mul(iid,[-BigInt(i),1n]);let dif=add(iid,neg(upper));let shift=[0n];for(let i=0;i<dif.length;i++)shift=add(shift,scale(pow([15n,1n],i),dif[i]));if(shift[0]<=0n||shift.some(x=>x<0n))throw Error("nonpositive proof");
console.log({C,polynomial:dif.map(String),shift:shift.map(String),note:"All shifted coefficients nonnegative and constant positive."});
