
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
function F(a,b=1){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]}
const A=(x,y)=>F(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),M=(x,y)=>F(x[0]*y[0],x[1]*y[1]),N=x=>[-x[0],x[1]],z=F(0),o=F(1);
let cases=0,words=0,checks=0;function ck(x,msg){checks++;if(!x)throw Error(msg)}
for(let n=6;n<=10;n++)for(let sample=0;sample<5;sample++){
 let v=[];if(n%2)v.push([o,z,z],[F(-1,2),F(1,2),z],[F(-1,2),F(-1,2),z]);
 for(let j=0;v.length<n;j++){let a=BigInt(1+sample+j),d=1n+a*a,u=[F(2n*a,d),z,F(1n-a*a,d)];v.push(u,u.map(N))}
 let dot=(u,v)=>A(A(M(u[0],v[0]),M(F(3),M(u[1],v[1]))),M(u[2],v[2]));
 let B=v.map(u=>v.map(w=>M(F(1,2),A(o,dot(u,w))))),D=B.flat().reduce((a,b)=>a*b[1]/gcd(a,b[1]),1n),C=B.map((r,i)=>r.map((x,j)=>i===j?0n:x[0]*(D/x[1]))),L=D*BigInt(n-2)/2n;
 for(let r of C)ck(r.reduce((a,b)=>a+b,0n)===L,"tight row");
 let S=Array(7).fill(0n),ret=Array(7).fill(0n),tri=Array(7).fill(0n),Z=Array(7).fill(0n),q=C.flat().reduce((a,b)=>a+b*b,0n),q3=C.flat().reduce((a,b)=>a+b*b*b,0n),q4=C.flat().reduce((a,b)=>a+b*b*b*b,0n),H=0n,other=0n;
 function rec(path,used,w){let k=path.length;words++;S[k]+=w;let a=path[k-1];if(k===3){H+=w*C[a][path[0]];other+=w*C[a][path[0]]**2n}
 if(k===2||k===3){let zz=0n;for(let j=0;j<n;j++)if(!(used>>j&1))zz+=C[a][j]**2n;Z[k+2]+=w*zz}
 if(k===4||k===5){ret[k]+=w*C[a][path[k-2]];tri[k]+=w*C[a][path[k-3]]}
 if(k===6)return;for(let j=0;j<n;j++)if(!(used>>j&1))rec(path.concat(j),used|1<<j,w*C[a][j]);
 }
 for(let i=0;i<n;i++)rec([i],1<<i,1n);
 ck(S[2]===BigInt(n)*L,"S2");ck(Z[4]===L*q-q3,"Z4");let row2=C.map(r=>r.reduce((s,x)=>s+x*x,0n)),rowsq=row2.reduce((a,b)=>a+b*b,0n);ck(Z[5]===L*L*q-rowsq-L*q3+q4-other,"Z5");
 for(let k of [4,5]){ck(ret[k]*BigInt(n-k+1)*S[k-1]>=S[k]*S[k],"backtrack");ck((tri[k]+D*Z[k])*2n*S[k-2]>=D*S[k-1]**2n,"triangle");}
 ck(other*S[3]>=H*H,"closing CS");cases++;
}
console.log({cases,words,checks});
