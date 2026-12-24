// Exact finite checks of binomial integral tails and rational interval avoidance.
// Does not test the infinite family of transcendence relations.
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}
class R{
 constructor(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d}let g=gcd(n,d);this.n=n/g;this.d=d/g}
 add(b){return new R(this.n*b.d+b.n*this.d,this.d*b.d)}
 sub(b){return this.add(new R(-b.n,b.d))}
 mul(b){return new R(this.n*b.n,this.d*b.d)}
 div(b){return new R(this.n*b.d,this.d*b.n)}
 pow(k){return new R(this.n**BigInt(k),this.d**BigInt(k))}
 cmp(b){let x=this.n*b.d-b.n*this.d;return x<0n?-1:x>0n?1:0}
 toString(){return this.n+"/"+this.d}
}
const Z=new R(0),O=new R(1);
function ok(c,m){if(!c)throw Error(m)}
function min(a,b){return a.cmp(b)<=0?a:b}function max(a,b){return a.cmp(b)>=0?a:b}
const a=[O];for(let n=1;n<=80;n++)a.push(a[n-1].mul(new R(2*n-1,2*n)))
for(let n=0;n<=80;n++){
 let v=Z;for(let k=0;k<=n;k++)v=v.add(a[k].mul(a[n-k]));ok(v.cmp(O)===0,"binomial convolution")
}
function KS(m,N){let s=Z;for(let n=0;n<N;n++)s=s.add(a[n].pow(2).mul(m.pow(n)));return s}
function IS(m,N){let b=m.pow(2),s=Z;for(let n=0;n<N;n++){let c=Z;for(let k=0;k<=n;k++)c=c.add(a[k].mul(a[n-k]).mul(m.pow(k)));s=s.add(c.mul(b.pow(2*n+1)).div(new R(2*n+1)))}return s}
function atanInv(q,N){let s=Z,qR=new R(1,q);for(let k=0;k<N;k++)s=s.add(qR.pow(2*k+1).mul(new R(k%2?-1:1,2*k+1)));let nxt=qR.pow(2*N+1).mul(new R(N%2?-1:1,2*N+1));return [min(s,s.add(nxt)),max(s,s.add(nxt))]}
let [l5,u5]=atanInv(5,32),[l239,u239]=atanInv(239,10)
let loPi=l5.mul(new R(16)).sub(u239.mul(new R(4))),hiPi=u5.mul(new R(16)).sub(l239.mul(new R(4)))
let checks=0;
for(let m0 of [2,3,4,5,8,16,32,64]){let m=new R(1,m0),b=m.pow(2)
 for(let N of [1,2,4,8,16]){
 let k=KS(m,N),k2=KS(m,N+8),kt=m.pow(N).div(O.sub(m))
 let i=IS(m,N),i2=IS(m,N+8),it=b.pow(2*N+1).div(new R(2*N+1).mul(O.sub(b.pow(2))))
 ok(k.cmp(k2)<0&&k2.cmp(k.add(kt))<0,"K tail")
 ok(i.cmp(i2)<0&&i2.cmp(i.add(it))<0,"F tail")
 let zl=i.div(hiPi.mul(k.add(kt))),zu=i.add(it).div(loPi.mul(k))
 ok(zl.cmp(Z)>0&&zu.cmp(new R(1,2))<0,"branch interval")
 ok(zl.cmp(i2.div(hiPi.mul(k2)))<0&&zu.cmp(i2.div(loPi.mul(k2)))>0,"nested partial approximant")
 checks+=4
 }
}
function intervalMul([a,b],[c,d]){let x=[a.mul(c),a.mul(d),b.mul(c),b.mul(d)];return [x.reduce(min),x.reduce(max)]}
function evalInterval(P,I){let x=[Z,Z];for(let c of P.slice().reverse()){x=intervalMul(x,I).map(y=>y.add(new R(c)))}return x}
function nonzero(P,I){let [l,h]=evalInterval(P,I);return l.cmp(Z)>0||h.cmp(Z)<0}
function point(P,x){return evalInterval(P,[x,x])[0]}
function subints([l,h]){let t=h.sub(l).div(new R(4));return [1,2].map(j=>[l.add(t.mul(new R(j))),l.add(t.mul(new R(j+1)))]).concat([[l.add(t.div(new R(2))),l.add(t)] ,[h.sub(t),h.sub(t.div(new R(2)))]])}
function certify(Ps,I){let queue=[I];while(queue.length){let J=queue.shift();if(Ps.every(P=>nonzero(P,J)))return J;queue.push(...subints(J))}throw Error("unreachable")}
let cases=[[[0],[1]],[[1,-8],[1,2]],[[0,0],[1]],[[1,-10,23],[1,-9]],[[3,0,-60],[1]],[[2,-2,-2],[1,-6]]]
let I=[new R(1,8),new R(1,4)],certs=[],stage=0,centers=[];
for(let idx=0;idx<cases.length;idx++){
 let [P,D]=cases[idx];if(![0,1,2,3,4].some(k=>point(P,new R(1,k+8)).cmp(Z)!==0))continue;
 I=certify([P,D],I);stage++;certs.push(P,D)
 let r=I[0].add(I[1]).div(new R(2)),room=I[1].sub(r);
 let delta=min(room.div(new R(4)),min(new R(1,r.d**BigInt(stage)).div(new R(4)),new R(1,2n**BigInt(stage+2))));
 let J=[r.add(delta),r.add(delta.mul(new R(2)))];ok(J[0].cmp(I[0])>0&&J[1].cmp(I[1])<0,"nested")
 ok(J[1].sub(r).cmp(new R(1,r.d**BigInt(stage)))<0,"Liouville inequality")
 ok(J[1].sub(J[0]).cmp(new R(1,2n**BigInt(stage)))<=0,"diameter")
 I=J;centers.push([r,stage]);ok(certs.every(P=>nonzero(P,I)),"preserve certificates")
}
ok(stage===4,"skip zero identities");for(let [r,s] of centers)ok(I[0].cmp(r)>0&&I[1].sub(r).cmp(new R(1,r.d**BigInt(s)))<0,"persist Liouville")
console.log("PASS: 81 convolution identities, "+checks+" exact integral bounds, "+stage+" rational interval stages, zero identities skipped; all retained certificates persist.")
