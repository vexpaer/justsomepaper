// Ximing Wang, December 24, 2026.
// Integer-only certificate for the recursive same-side mixed-trace lift.
// Run with node verify_same_side_mixed.js; no dependencies.
function verify() {
const M=400n,S=1000000n;
const BP={"4":[2,2,11,12],"5":[2,3,5,20],"6":[3,3,11,12],"7":[3,4,6,18],"8":[4,4,11,12],"9":[4,5,6,18],"10":[5,5,11,12],"11":[5,6,9,14],"12":[6,6,12,11],"13":[7,6,14,9],"14":[7,7,11,12],"15":[7,8,9,14],"16":[8,8,11,12],"17":[8,9,9,14],"18":[9,9,11,12],"19":[9,10,9,14],"20":[10,10,11,12],"21":[10,11,9,14],"22":[11,11,11,12],"23":[11,12,9,14],"24":[12,12,11,12],"25":[12,13,9,14],"26":[12,14,9,14],"27":[13,14,9,14],"28":[13,15,9,14],"29":[15,14,14,9],"30":[14,16,9,14],"31":[15,16,9,14],"32":[15,17,9,14],"33":[16,17,9,14],"34":[16,18,9,14],"35":[17,18,9,14],"36":[17,19,9,14],"37":[18,19,9,14]};
const OP={"4":["zero",2,2,39,39],"5":["zero",2,3,25,48],"6":["zero",3,3,40,41],"7":["same",2,5,41,22],"8":["same",2,6,42,22],"9":["same",2,7,49,24],"10":["same",2,8,58,22],"11":["same",2,9,58,22],"12":["same",2,10,59,22],"13":["same",2,11,66,20],"14":["same",2,12,66,20],"15":["same",2,13,67,20],"16":["same",2,14,72,18],"17":["same",3,14,59,22],"18":["same",3,15,59,22],"19":["same",3,16,66,20],"20":["same",3,17,66,20],"21":["same",3,18,66,20],"22":["same",4,18,58,22],"23":["same",4,19,59,22],"24":["same",4,20,59,22],"25":["same",4,21,59,22],"26":["same",4,22,66,20],"27":["same",4,23,66,20],"28":["same",4,24,66,20],"29":["same",5,24,59,22],"30":["same",5,25,59,22],"31":["same",5,26,59,22],"32":["same",5,27,66,20],"33":["same",5,28,66,20],"34":["same",5,29,66,20],"35":["same",6,29,59,22],"36":["same",6,30,59,22],"37":["same",5,32,67,20],"38":["same",7,31,58,22],"39":["same",6,33,66,20],"40":["same",6,34,66,20],"41":["same",7,34,59,22],"42":["same",7,35,59,22],"43":["same",8,35,58,22],"44":["same",8,36,58,22],"45":["same",8,37,59,22]};
const B={},U={};let floors=0;
function check(b,msg){if(!b)throw Error(msg)}
function hd(xs){check(xs.every(x=>x>=0n)&&xs.reduce((a,b)=>a+b,0n)===M,"entropy counts");return xs.reduce((a,x)=>a*(x?x**x:1n),1n)}
function max(a,b){return a>b?a:b}
function floorpow(N,D,p,cap){let lo=0n,hi=cap;check(hi**p*D>N,"cap");while(hi-lo>1n){let m=(lo+hi)/2n;if(m**p*D<=N)lo=m;else hi=m}check(lo**p*D<=N&&(lo+1n)**p*D>N,"floor");floors++;return lo;}
B[2]=floorpow(8n*S**4n,1n,4n,3n*S);
B[3]=floorpow(2n*3n**12n*S**12n,1n,12n,4n*S);
for(let j=4;j<=37;j++){
 const [di,ei,pi,qi]=BP[j],d=BigInt(di),e=BigInt(ei),p=4n*BigInt(pi),q=4n*BigInt(qi),r=(M-p-q)/2n;
 check(di+ei===j&&di>=2&&ei>=2&&(2n*r)%4n===0n,"product split");
 const D=max(hd([p+r,q+r]),hd([p,2n*r,q]));
 const N=M**M*B[di]**p*B[ei]**q*(d*e)**(3n*(2n*r)/4n)*S**(M-p-q);
 B[j]=floorpow(N,D,M,S*BigInt(j)**3n+1n);
}
U[2]=S;U[3]=3n*S;
for(let j=4;j<=45;j++){
 const [type,di,ei,ai,bi]=OP[j],d=BigInt(di),e=BigInt(ei),a=4n*BigInt(ai),b=4n*BigInt(bi);let N,D;
 check(di+ei===j&&di>=2&&ei>=di,"outer split");
 if(type==="zero"){
   const z=M-a-b,u=(a+b)/2n;
   D=max(hd([u,u,z]),hd([a/2n,b/2n,M-u]));
   N=M**M*B[di]**a*B[ei]**b*e**(3n*a/4n)*d**(3n*b/4n)*(e*e*d)**(3n*z/4n)*S**z;
 }else{
   const p=a-b/2n,z=M-p-b;
   check(p>=0n&&z>=0n&&b%4n===0n&&z%4n===0n,"same-side weights");
   D=max(hd([b/2n,b/2n,M-b]),hd([a,M-a]));
   N=M**M*U[ei]**p*B[ei]**b*d**(3n*b/4n)*(e*e*d)**(3n*z/4n)*S**z;
 }
 U[j]=floorpow(N,D,M,S*BigInt(j)**3n+1n);
}
for(let j=35;j<=45;j++)check(U[j]>BigInt(j*j)*S,"threshold");
check(U[35]>1230n*S,"strict a35");
// Liminf B_j^2/j^3 >= 2^(-625/483) > .4078 (old exact bound).
check(4078n**483n*2n**625n<10000n**483n,"inner asymptotic");
const H=4000n,eh=xs=>{check(xs.reduce((a,b)=>a+b,0n)===H,"liminf counts");return xs.reduce((a,x)=>a*x**x,1n)};
const den=max(eh([406n,406n,3188n]),eh([2614n,1386n]));
check(H**H*4078n**406n*56n**1344n*319n**7656n*10000n**1792n >
 den*10000n**406n*375n**9000n*4147n**1792n,"liminf >.4147");
// Direct signed contraction replay of the four retained grade blocks.
// Compute all actual tr(AST) monomials and separately construct the roles.
let coefficients=0,cases=0;
for(let d=1;d<=7;d++)for(let e=2;e<=9;e++)for(let eps of [1,-1]){
 const a=d+e,p=i=>+(i>=d),canon=(i,j)=>i===j&&eps<0?null:[Math.min(i,j),Math.max(i,j),i<=j?1:eps];
 const blocks={},expect={};const add=(m,k,v)=>m[k]=(m[k]??0n)+BigInt(v);
 for(let i=0;i<a;i++)for(let j=0;j<a;j++)for(let k=0;k<a;k++){
  let s=canon(i,j),t=canon(j,k);if(!s||!t||p(i)+p(j)===0||p(j)+p(k)===0)continue;
  let g=[p(k)-p(i),p(i)+p(j),p(j)+p(k)].join(),key=[k,i,s[0],s[1],t[0],t[1]].join();
  blocks[g]??={};add(blocks[g],key,s[2]*t[2]);
 }
 function term(i,j,k){let s=canon(i,j),t=canon(j,k);if(!s||!t)return;let g=[p(k)-p(i),p(i)+p(j),p(j)+p(k)].join(),key=[k,i,s[0],s[1],t[0],t[1]].join();expect[g]??={};add(expect[g],key,s[2]*t[2]);}
 for(let i=d;i<a;i++)for(let j=d;j<a;j++)for(let k=d;k<a;k++)term(i,j,k);
 for(let i=0;i<d;i++)for(let j=d;j<a;j++)for(let k=d;k<a;k++){term(i,j,k);term(k,j,i)}
 for(let i=d;i<a;i++)for(let j=0;j<d;j++)for(let k=d;k<a;k++)term(i,j,k);
 for(let i=0;i<d;i++)for(let j=d;j<a;j++)for(let k=0;k<d;k++)term(i,j,k);
 check(Object.keys(blocks).length===4&&Object.keys(expect).length===4,"support");
 for(let g of Object.keys(expect)){check(Object.keys(expect[g]).length===Object.keys(blocks[g]).length,"coordinate count");for(let [k,v] of Object.entries(expect[g])){check(blocks[g][k]===v,"coefficient");coefficients++}}
 cases++;
}
check(cases===112&&coefficients===82236,"replay counts");
return {floors,cases,coefficients,at35:U[35].toString(),grid:S.toString(),thresholds:Object.fromEntries(Object.entries(U).filter(([k])=>+k>=35).map(([k,v])=>[k,v.toString()])),liminf:">0.4147"};
}
const result=verify();
if(typeof console!=="undefined")console.log(JSON.stringify(result,null,2));
