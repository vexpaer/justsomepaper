
function assert(v,m){if(!v)throw Error(m)}
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a<0n?-a:a}
function F(a,b=1n){a=BigInt(a);b=BigInt(b);let g=gcd(a,b);return [a/g,b/g]}
function add(x,y){return F(x[0]*y[1]+x[1]*y[0],x[1]*y[1])}
function sub(x,y){return add(x,[-y[0],y[1]])}
function mul(x,k){return F(x[0]*BigInt(k),x[1])}
function lt(x,y){return x[0]*y[1]<y[0]*x[1]}
function eq(x,y){return x[0]*y[1]===y[0]*x[1]}
function D(m,r){let k=m.map(()=>0),a=m.reduce((s,i)=>s+i,0),v=F(0);
for(let i=0;i<r;i++){let j=0;for(let z=1;z<m.length;z++)if((2*k[z]+1)*m[j]<(2*k[j]+1)*m[z])j=z;v=add(v,F(2*k[j]+1,m[j]));k[j]++}
return sub(mul(v,a),F(BigInt(r)**2n))}
function brute(m,r){let a=m.reduce((x,y)=>x+y,0),best=null;function rec(i,k,val){if(i===m.length-1){let v=add(val,F(k*k,m[i]));if(best===null||lt(v,best))best=v;return}for(let j=0;j<=k;j++)rec(i+1,k-j,add(val,F(j*j,m[i])))}rec(0,r,F(0));return sub(mul(best,a),F(BigInt(r)**2n))}
function rhs(a,b,r){let d=BigInt(a)*BigInt(b);return F((BigInt(a)**2n-1n)*BigInt(r)*(d-BigInt(r)),d*d-1n)}
let counts={greedy:0,pinRank2:0,rank2NoGo:0,qubit:0,threshold:0,parity:0,rank2Strong:0,allRankQubit:0};
for(let s=2;s<=5;s++)for(let seed=0;seed<100;seed++){let m=Array.from({length:s},(_,i)=>1+((seed*47+i*19+i*i*seed)%6));for(let r=0;r<=12;r++){assert(eq(D(m,r),brute(m,r)),'greedy');counts.greedy++}}
for(let q of [3,5,7,11,13,17,19,23,29,31])for(let u=1;u<=50;u++)for(let e of [-1,1]){let a=u*q+e;if(a<4)continue;
let m=[u+e,...Array(q-1).fill(u)].filter(i=>i>0);
let z=D(m,2),expected=e===1?F((2*q-4)*u*u+(q-2)*u+1,u*(u+1)):F((2*q-4)*u-2,u);
assert(eq(z,expected),'rank2 formula');assert(!lt(z,F(1)),'rank2 lower');counts.pinRank2++;
for(let b of [2*a,2*a+1,3*a]){assert(lt(rhs(a,b,2),z),'rank2 no go');counts.rank2NoGo++}
if(q>=5){assert(!lt(z,F(4)),'large prime D>=4');for(let b of [Math.ceil(a/2),Math.ceil(a/2)+1,a]){assert(lt(rhs(a,b,2),z),'strong prime region');counts.rank2Strong++}}
}
for(let b=3;b<=501;b+=2)for(let r=1;r<2*b;r+=2){assert(eq(D([1,1],r),F(1)),'qubit rank residue');assert(lt(rhs(2,b,r),F(1)),'qubit obstruction');counts.qubit++}
for(let b=3;b<=501;b+=2)for(let r=1;r<2*b;r++){let R=rhs(2,b,r);assert(lt(F(0),R)&&lt(R,F(1)),'all rank integer gap');counts.allRankQubit++}
for(let e=2;e<=7;e++){let a=3**e,m=3**(e-1)+1;for(let b=2;b<Math.min(a,100);b++)if(b%3!==0){let d=BigInt(a*b),A=BigInt(a),M=BigInt(m);
let thr=F(d*(A*A-1n)*M,(d*d-1n)*(A-M)+(A*A-1n)*M);
let k=Number(thr[0]/thr[1]);for(let r of [Math.max(1,k),k+1,k+2])if(r<Number(d)){
let purity=F(BigInt(r)*(d*d-1n)+(A*A-1n)*(d-BigInt(r)),A*BigInt(r)*(d*d-1n));
assert(lt(purity,F(1,m))===lt(thr,F(r)),'isotypic exact threshold');counts.threshold++}}
}
for(let a=3;a<=21;a+=2)for(let b=3;b<=21;b+=2)if(gcd(BigInt(a),BigInt(b))===1n){let d=a*b,r=(d-1)/2,m=[(a+1)/2,(a-1)/2],p=[m[0]*(b-1)/2,m[1]*(b+1)/2],z=sub(mul(add(F(p[0]*p[0],m[0]),F(p[1]*p[1],m[1])),a),F(r*r));assert(eq(z,rhs(a,b,r)),'parity equality');counts.parity++}
console.log(JSON.stringify(counts))

