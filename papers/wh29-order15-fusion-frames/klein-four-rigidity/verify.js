// Exact independent arithmetic audit of the mod-4 and order-4 claims.
const check=(x,m)=>{if(!x)throw Error(m)},mod=(a,n)=>((a%n)+n)%n;
let signs=0,balanced=0,matrices=0,cutoffs=0;
for(let m=4;m<=2000;m+=2){for(let z of [-1,1]){check(mod((m-2)*(m+z),4)==(m%4?0:2),"A signs");signs++}
 if(m%4==2){let B=m+1;check(mod(B*B-1+B-1,4)==2&&mod(B*B-1-B-1,4)==0,"B signs");signs++}
 check(4*(m-1)<5*m,"A purity");if(m>=6)check(4*(m+1)<5*m,"B purity");cutoffs++}
for(let q=3;q<=999;q+=2){let a=Math.floor(q/4),ms=q%4==1?[a+1,a,a,a]:[a+1,a+1,a+1,a];check(ms.reduce((x,y)=>x+y,0)==q&&4*ms.reduce((x,y)=>x+y*y,0)==q*q+3,"Parseval");check(5*Math.max(...ms)<=2*q,"2/5");balanced++}
for(let q of [3,5,7,9,11,13,17,19,23,25,27,29,31])for(let a=0;a<q;a++)for(let b=0;b<q;b++)for(let c=0;c<q;c++){let d=mod(-a,q);if(mod(a*d-b*c,q)!=1)continue;check(mod(a*a+b*c,q)==q-1&&mod(b*(a+d),q)==0&&mod(c*(a+d),q)==0&&mod(d*d+b*c,q)==q-1,"square -I");check(mod((a-1)*(d-1)-b*c,q)==2%q,"det g-I");check(mod((-a-1)*(-d-1)-b*c,q)==2%q,"det g^3-I");check(mod(4,q)!=0,"det g²-I");matrices++}
for(let q=3;q<=39;q+=2){let good=new Set;for(let a=0;a<=q;a++)for(let b=0;b<=q-a;b++)for(let c=0;c<=q-a-b;c++){let d=q-a-b-c;if(4*(a*a+b*b+c*c+d*d)==q*q+3)good.add([a,b,c,d].sort((a,b)=>a-b).join(","))}check(good.size==1,"unique balanced multiset")}
console.log({signs,balanced,matrices,cutoffs,enumeratedBalancedSizes:19});

