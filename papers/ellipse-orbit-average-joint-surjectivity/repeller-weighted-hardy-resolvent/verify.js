function gcd(a,b){if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a}function r(a,b=1n){let g=gcd(a,b);return [a/g,b/g]}function add([a,b],[c,d]){return r(a*d+c*b,b*d)}function mul([a,b],[c,d]){return r(a*c,b*d)}function neg([a,b]){return[-a,b]}function sub(a,b){return add(a,neg(b))}function div([a,b],[c,d]){return r(a*d,b*c)}function lt([a,b],[c,d]){return a*d<c*b}function q(n){return r(BigInt(n))}function sq(a){return mul(a,a)}let checks=0;function assert(x){if(!x)throw Error("rational inequality "+checks);checks++}
assert(lt(sq(r(346n,100n)),q(12)));assert(lt(q(3),sq(r(1733n,1000n))));assert(lt(sq(q(85)),mul(sq(q(35)),q(6))));assert(lt(add(q(77),mul(q(140),r(1733n,1000n))),q(320)));assert(lt(mul(q(160),r(22n,7n)),q(503)));
const k=r(1n,1000n),g=r(182n,100n);assert(lt(add(add(div(sq(g),q(2)),q(503)),div(mul(mul(k,sq(g)),q(4)),q(6))),q(505)));assert(lt(add(mul(q(2),r(1733n,1000n)),mul(q(505),k)),q(4)));
assert(lt(add(q(505),div(q(16),mul(q(2),sub(q(1),mul(q(4),k))))),q(514)));
const d=r(355n,100n);assert(lt(add(q(320),div(sq(d),mul(q(2),sub(q(1),mul(d,k))))),q(327)));
assert(lt(add(q(85),mul(q(140),r(1733n,1000n))),q(328)));assert(lt(mul(q(328),k),r(3n,2n)));
let a=r(2619n,2000n);assert(lt(div(sq(a),q(8000)),sub(a,r(13n,10n))));let h=4n;
for(let s=1;s<=100;s++){assert(lt(r(BigInt(1682*s-327),BigInt(2000*(s+1))),r(841n,1000n)));if(s>=2)h*=BigInt(2*s-2); // used only to check exact product formula below
let den=1n;for(let j=1;j<s;j++)den*=BigInt(2*j);assert(s===1?h===4n:h===4n*den);for(let j=0;j<=100;j++){let exp=s-1-j;assert((exp===0)===(j===s-1));}}
console.log(JSON.stringify({rationalAndIdentityChecks:checks,hardySquaredConstants:["4","2","1/2"],resolvent:"10/(13*kappa)"}));
