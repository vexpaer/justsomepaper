// Independent direct BGG recurrence and two formal FPS reconstructions.
const pow=(b,k)=>BigInt(b)**BigInt(k);
function exact(a,b){if(a%b)throw Error("nonintegral "+a+"/"+b);return a/b}
function choose(n,k){if(k<0||k>n)return 0n;let z=1n;for(let i=1;i<=k;i++)z=exact(z*BigInt(n-k+i),BigInt(i));return z}
function H(b,k){let z=1n;for(let i=0;i<k;i++)z=exact(z*BigInt(2*(2*b-1+2*i)),BigInt(i+1));return z}
function N(j,l){return l<0?0n:j===0?(l===0?1n:0n):choose(j+l-1,l)}
function M(j,l){return j===0?(l===0?1n:l===1?-1n:0n):N(j-1,l)}
const sum=a=>a.reduce((s,x)=>s+x,0n),seq=(n,f)=>Array.from({length:n},(_,i)=>f(i));
function scaledAlpha(j,m){const p2=pow(2,m),p3=pow(3,m);let c=[-1n+3n*pow(2,m-1)-2n*p3,7n-17n*p2+17n*p3,-13n+38n*p2-33n*p3,6n*(1n-4n*p2+3n*p3)];
return sum(c.map((v,a)=>v*pow(2,6*m-2*(m-1+a))*H(j+1,m-1+a)))}
function make(K){let r=[1n],q=[1n],s=[1n];
for(let k=1;k<=K;k++){r.push(exact(sum(seq(k,j=>r[j]*scaledAlpha(j,k-j))),BigInt(8*k)));
const a=sum(seq(k,j=>r[j]*pow(64,k-j)*(2n*N(j,k-j)-N(j,k-j-1)))),b=sum(seq(k,j=>q[j]*(pow(16,k-j)*H(0,k-j)+pow(64,k-j)*M(j,k-j))));
q.push(r[k]+exact(a-b,2n));}
const sqrD=seq(K+1,k=>sum(seq(k+1,j=>r[j]*pow(16,k-j)*H(0,k-j)))),td=seq(K+1,k=>sum(seq(k+1,j=>r[j]*pow(64,k-j)*N(j,k-j))));
for(let k=1;k<=K;k++){let rhs=sum(seq(k+1,j=>sqrD[j]*td[k-j]))+(k===1?64n:0n);s.push(exact(rhs-sum(seq(k-1,j=>s[j+1]*s[k-j-1])),2n));if(s[k]!==q[k])throw Error('FPS disagreement '+k);if(r[k]%2n||q[k]%2n||(k===1?q[k]-r[k]!==16n:(q[k]-r[k])%32n!==0n))throw Error('congruence '+k)}
return {r,q}}
let {r,q}=make(80);let rr=[1n,-14n,86n,-3660n,-1042202n,-247948260n,-108448540420n,-67825082899288n,-56771982322924154n,-61577812542004343156n],qq=[1n,2n,-74n,-14188n,-1600602n,-373926532n,-154121217988n,-91057413097112n,-73318499037496570n,-77214164175064851220n];if(rr.some((x,i)=>x!==r[i])||qq.some((x,i)=>x!==q[i]))throw Error("known initial values");
if(typeof process!=='undefined' && process.argv.includes('--data')) console.log(q.map((v,i)=>i+' '+v).join('\n')); else console.log(JSON.stringify({terms:q.length,first:q.slice(0,12).map(String),lastDigits:String(q.at(-1)).length-1}));
