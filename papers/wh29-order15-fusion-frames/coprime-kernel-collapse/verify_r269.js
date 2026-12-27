function version(){
const gcd=(a,b)=>b?gcd(b,a%b):a;
function factor(n){let fs=[];for(let p=3;p*p<=n;p+=2){if(n%p===0){let P=1;while(n%p===0){P*=p;n/=p}fs.push([p,P])}}if(n>1)fs.push([n,n]);return fs}
let dims=0,pairs=0,nonprimeE=0,nonSquarefreeD=0,threePrimeDominant=0,multifactorDominant=0,exception=0,scopeNew=0,casePure=0,caseMixed=0,caseInactive=0,caseInvol=0,caseOrd4=0,conv=0,scalarFailures=0
for(let d=21;d<=20000;d+=2){let f=factor(d);if(f.length<2)continue;let used=false;for(let s=1;s<(1<<f.length)-1;s++){let D=1, fd=[],fe=[];for(let i=0;i<f.length;i++){if(s>>i&1){D*=f[i][1];fd.push(f[i])}else fe.push(f[i])}let E=d/D;if(D>=E)continue;
used=true;pairs++;if(fe.length!==1||fe[0][0]!==E)nonprimeE++;if(fd.some(([p,P])=>p!==P))nonSquarefreeD++;if(fd.length===2 && fe.length===1 && fe[0][0]===E && fd.every(([p,P])=>p===P))threePrimeDominant++;if(fd.length>=3 && fe.length===1 && fe[0][0]===E)multifactorDominant++;if(E===D+2)exception++;if(fd.length>=2)scopeNew++;
for(let [p,P] of f){if(fd.some(x=>x[0]===p)){let mnum=P===p?2*p:2*P;
if(P===p){if(!(2*(P+d/P)<d+1))throw Error("pure e1")}else if(p===3){if(!(2*(d+9)<3*(d+1))||!(2*(P/3+1)<P))throw Error("pure 3-power twirl")}else {if(!(2*P*(P+d/P)<p*(d+1)))throw Error("pure higher")};casePure++}
for(let u=1;u<1<<fd.length;u++){let A=1,B=1,activeP=false,valid=true;for(let i=0;i<fd.length;i++)if(u>>i&1){let [r,R]=fd[i];A*=R;if(r===p){activeP=true}else {B*=R;if((r*r-1)%p!==0)valid=false}}if(!valid||activeP&&B===1)continue;if(activeP){if(!(2*(A+(p-1)*P)<p*A))throw Error("mixed");caseMixed++}else{if(!(2*(A+p-1)<p*A))throw Error("inactive");caseInactive++}}
}
for(let u=1;u<1<<fd.length;u++){let A=1;for(let i=0;i<fd.length;i++)if(u>>i&1)A*=fd[i][1];if(A<D||E!==D+2){if(!(A+2<d/A))throw Error("involution");caseInvol++}else{if(!((A+3)*(D+E)<4*(d+1)))throw Error("order4");caseOrd4++}}
}if(used)dims++}
let primes=[];for(let p=3;p<=251;p+=2)if(factor(p)[0][0]===p)primes.push(p)
for(let p of primes)for(let q of primes)if(q>p&&(q*q-1)%p===0){let rem=q%p,b=Array(p).fill(Math.floor(q/p));for(let i=0;i<rem;i++)b[i]++;
if(p*b[0]>q+1)scalarFailures++;
let spectra=[[...Array(p)].map(()=>1)];for(let c=1;c<p;c++)for(let t=0;t<p;t++){let a=Array(p).fill(0);for(let x=0;x<p;x++)a[(c*x*x+t*x)%p]++;spectra.push(a)}
for(let a of spectra){for(let j=0;j<p;j++){let w=a.reduce((s,x,i)=>s+x*b[(j-i+p)%p],0);if(w>q+1)throw Error("conv");conv++}}
}
return {dims,pairs,nonprimeE,nonSquarefreeD,threePrimeDominant,multifactorDominant,exception,scopeNew,casePure,caseMixed,caseInactive,caseInvol,caseOrd4,conv,scalarFailures}}
console.log(JSON.stringify(version()));
