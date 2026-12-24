
let tests=0,mixed=0,failed=0;function run(M,N,tau){
 let m=M.length,q=tau-1;if(M.reduce((a,b)=>a+b,0)<tau||N.reduce((a,b)=>a+b,0)<tau||M.some((x,i)=>x+N[i]<tau))return;
 let i=N.indexOf(Math.max(...N)),j=M.findIndex((x,h)=>h!==i&&x>=1);if(j<0)j=i;
 let F=M.map((x,h)=>+(h===j)),B=N.map((x,h)=>+(h===i)),LF=M.map((x,h)=>h===i?Math.max(0,tau-N[i]):0),LB=N.map((x,h)=>h===j&&i!==j?Math.min(N[j],q):0),UF=M.map((x,h)=>x-F[h]),UB=N.map((x,h)=>x-B[h]),C=M.map((x,h)=>x+N[h]-1);
 if(LF.some((x,h)=>x>UF[h]||LB[h]>UB[h]||x+LB[h]>C[h]))throw Error("lower bounds");
 let f=q-LF.reduce((a,b)=>a+b,0),b=q-LB.reduce((a,b)=>a+b,0);let uf=UF.map((x,h)=>x-LF[h]),ub=UB.map((x,h)=>x-LB[h]),cap=C.map((x,h)=>x-LF[h]-LB[h]),sum=(arr)=>arr.reduce((a,b)=>a+b,0);
 if(f<0||b<0||sum(uf.map((x,h)=>Math.min(x,cap[h])))<f||sum(ub.map((x,h)=>Math.min(x,cap[h])))<b||sum(uf.map((x,h)=>Math.min(x+ub[h],cap[h])))<f+b)throw Error(JSON.stringify({M,N,tau}));
 tests++;if(i!==j)mixed++;
}
for(let tau=2;tau<=6;tau++)for(let m=1;m<=3;m++){let lim=tau+1,arr=[];for(let n=0;n<lim**m;n++){let a=[],k=n;for(let i=0;i<m;i++){a.push(k%lim);k=Math.floor(k/lim)}arr.push(a)}for(let M of arr)for(let N of arr)run(M,N,tau)}
console.log({tests,mixed});
