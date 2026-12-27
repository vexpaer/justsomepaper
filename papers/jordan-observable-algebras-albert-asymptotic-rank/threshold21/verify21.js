// Standalone Node.js exact rational-power verifier. No external dependencies.
// All candidate numerators are hard-coded integers; no float estimates.
const M=240,N=17280,S=1000000;
const BP=[[4,2,2,27,28],[5,2,3,10,51],[6,3,3,27,28],[7,3,4,14,44],[8,4,4,27,28],[9,4,5,16,41],[10,5,5,27,28],[11,5,6,18,38],[12,6,6,27,28],[13,6,7,18,38],[14,7,7,27,28],[15,7,8,22,33],[16,8,8,27,28],[17,8,9,22,33],[18,9,9,27,28],[19,9,10,22,33],[20,10,10,27,28],[21,10,11,22,33]];
const MP=[[4,1,3,92,55],[5,1,4,83,54],[6,1,5,103,54],[7,1,6,112,53],[8,1,7,127,50],[9,1,8,145,45],[10,1,9,151,43],[11,1,10,159,40],[12,1,11,169,36],[13,1,12,174,34],[14,2,12,118,52],[15,2,13,123,51],[16,2,14,135,48],[17,2,15,135,48],[18,2,16,145,45],[19,2,17,148,44],[20,2,18,151,43],[21,2,19,159,40]];
const B={"2":1887746,"3":3097829,"4":4445006,"5":5823445,"6":7295753,"7":8813943,"8":10392390,"9":11990105,"10":13642697,"11":15332753,"12":17058169,"13":18811559,"14":20597741,"15":22414160,"16":24257794,"17":26123701,"18":28007645,"19":29928808,"20":31859366,"21":33826511};
const U={"2":1000000,"3":7494146,"4":12241234,"5":19722567,"6":29537169,"7":41528902,"8":55584213,"9":71751294,"10":90002158,"11":110378617,"12":132903717,"13":157650438,"14":184875405,"15":214431187,"16":246314002,"17":280611923,"18":317212848,"19":356202588,"20":397425939,"21":441128206};
const assert=(x,m)=>{if(!x)throw new Error(m)};
const pow=(a,k)=>{assert(Number.isInteger(k)&&k>=0,"integer exponent");return BigInt(a)**BigInt(k)};
assert(2*33+11>=72,"perimeter"); // x=33/36, y=11/36
assert(25+11===36,"PSD"); // (2x-1)^2=25/36=1-y
assert(pow(B[2],12)<=pow(S,12)*pow(2,11),"b2");
assert(pow(B[3],108)<=pow(3*S,108)*pow(2,5),"b3");
assert(U[2]===S&&pow(U[3],6)<=pow(S,6)*pow(3,11),"m bases");
let tested=3;
function hden(counts){
 assert(counts.every(k=>Number.isInteger(k)&&k>=0),"counts");
 assert(counts.reduce((s,t)=>s+t,0)===N,"total");
 return counts.reduce((a,n)=>n?a*pow(n,n):a,1n)
}
function check(v,terms,margs){
 const d0=margs.map(hden).reduce((a,b)=>a>b?a:b);
 let den=d0,num=pow(N,N)*pow(S,N);
 for(let [b,k,s] of terms){num*=pow(b,k);den*=pow(s,k)}
 assert(pow(v,N)*den<=num,"power failure");tested++;
}
for(let [j,d,e,i,k] of BP){
 assert(d+e===j&&d>=2&&e>=2&&i+k<=M,"B split");
 let a=72*i,b=72*k,c=36*(M-i-k);
 check(B[j],[[B[d],a,S],[B[e],b,S],[d*e,c*11/9,1]],[[a+c,b+c],[a,2*c,b]]);
}
for(let [j,d,e,i,h] of MP){
 assert(d+e===j&&d>=1&&e>=3&&i+h<=M,"M split");
 let a=72*i,b=72*h,c=N-a-b;
 check(U[j],[[U[e],a,S],[B[e],b,S],[d,b*11/12,1],[e,c*11/6,1],[d,c*11/36,1]],[[b/2,b/2,N-b],[a+b/2,N-a-b/2]]);
}
assert(U[21]===441128206 && U[21]>441*S,"threshold");
console.log("PASS:",tested,"integer-power comparisons; m21 >= "+U[21]/S);
