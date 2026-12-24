
let seed=20261224;function rnd(n){seed=(1664525*seed+1013904223)>>>0;return seed%n}
function alloc(M,N,tau){let m=M.length,q=tau-1,i=N.indexOf(Math.max(...N)),j=M.findIndex((x,h)=>h!==i&&x>0);if(j<0)j=i;let p=M.map((_,h)=>+(h===j)),b=N.map((_,h)=>+(h===i)),f=Array(m),g=Array(m);function rec(h,F,G){if(h===m)return !F&&!G;for(let x=h===i?Math.max(0,tau-N[i]):0;x<=Math.min(F,M[h]-p[h]);x++)for(let y=h===j&&j!==i?Math.min(N[j],q):0;y<=Math.min(G,N[h]-b[h],M[h]+N[h]-1-x);y++){f[h]=x;g[h]=y;if(rec(h+1,F-x,G-y))return true}return false}if(!rec(0,q,q))throw Error('budget');return {i,j,p,b,f,g}}
function graphDist(layers,term,tau,p,b,f,g){let r=layers.length,q=tau-1,W=layers.map(v=>v.reduce((a,[x,y])=>a+x,0)).concat(term.reduce((a,b)=>a+b,0)),V=layers.map(v=>v.reduce((a,[x,y])=>a+y,0)),size=2*r+2,dist=Array.from({length:size},(_,i)=>Array.from({length:size},(_,j)=>i===j?0:1e8)),x=c=>1+c,y=d=>r+1+d,arc=(u,v,w)=>dist[u][v]=Math.min(dist[u][v],w);
 for(let d=1;d<=r;d++){let v=layers[d-1],n=v.length,lf=0,uf=0,lb=0,ub=0;for(let [a,b] of v){lf+=Math.max(0,1-b);uf+=Math.min(a,a+b-q);lb+=Math.max(0,1-a);ub+=Math.min(b,a+b-q)}arc(0,x(d-1),uf);arc(x(d-1),0,-lf);arc(0,y(d),-lb);arc(y(d),0,ub);arc(x(d-1),y(d),-n);arc(y(d),x(d-1),W[d-1]+V[d-1]-n*q)}
 arc(0,x(r),W[r]);arc(x(r),0,0);for(let c=0;c<=r;c++)for(let d=1;d<=r;d++){arc(x(c),y(d),-1);arc(y(d),x(c),W[c]+V[d-1]-q)}
 for(let c=0;c<=r;c++){arc(0,x(c),W[c]-f);arc(x(c),0,-p)}for(let d=1;d<=r;d++){arc(0,y(d),-b);arc(y(d),0,V[d-1]-g)}
 for(let k=0;k<size;k++)for(let i=0;i<size;i++)for(let j=0;j<size;j++)dist[i][j]=Math.min(dist[i][j],dist[i][k]+dist[k][j]);if(dist.some((v,i)=>v[i]<0))throw Error('negative cycle');
 let alpha=-dist[x(0)][0],beta=dist[0][x(0)],gamma=-dist[x(r)][0],delta=dist[0][x(r)],lam=-dist[x(r)][x(0)],rho=dist[x(0)][x(r)],wr=W[r];
 if(delta<Math.max(wr-q,Math.min(wr-f,1))||gamma>1||(p===0&&gamma>0&&wr-gamma<q-g))throw Error(JSON.stringify({layers,term,tau,p,b,f,g,delta,gamma}));
 return {alpha,beta,gamma,delta,lam,rho,w0:W[0],wr};
}
let cases=0,br=0,cuts=0;for(let run=0;run<20000;run++){let m=1+rnd(4),k=1+rnd(4),L=[],T=[],M=[],N=[],s0=0,sinks=[];for(let i=0;i<m;i++){let ll=[],tt=Array.from({length:k},()=>rnd(6));let rr=1+rnd(4);for(let d=0;d<rr;d++){let layer=Array.from({length:1+rnd(3)},()=>[rnd(6),rnd(6)]);ll.push(layer);sinks.push(...layer.map(([a,b])=>a+b))}L.push(ll);T.push(tt);let W=ll.map(v=>v.reduce((s,[a,b])=>s+a,0));s0+=W[0];W.push(tt.reduce((a,b)=>a+b,0));M.push(Math.min(...W));N.push(Math.min(...ll.map(v=>v.reduce((s,[a,b])=>s+b,0))))}
 let sinkT=Array.from({length:k},(_,j)=>T.reduce((s,v)=>s+v[j],0)),sum=a=>a.reduce((x,y)=>x+y,0),tau=Math.min(s0,...sinks,...sinkT,...M.map((x,i)=>x+N[i]),sum(M),sum(N));if(tau<2)continue;let q=tau-1,A=alloc(M,N,tau),P=L.map((v,i)=>graphDist(v,T[i],tau,A.p[i],A.b[i],A.f[i],A.g[i]));br+=m;
 let edges=[[0,1,1,s0-q]],size=2+2*m+k;for(let i=0;i<m;i++){let d=P[i],z=2+2*i,h=z+1;edges.push([1,z,d.alpha,d.beta],[0,z,d.lam,d.rho],[z,h,d.gamma,d.delta]);for(let j=0;j<k;j++)edges.push([h,2+2*m+j,0,T[i][j]])}for(let j=0;j<k;j++)edges.push([2+2*m+j,0,1,sinkT[j]-q]);
 for(let mask=0;mask<1<<size;mask++){let w=0;for(let [u,v,l,h] of edges){let a=mask>>u&1,b=mask>>v&1;if(a!==b)w+=a?-l:h}if(w<0)throw Error(JSON.stringify({L,T,tau,mask,w,A,P}));cuts++}
 cases++;if(cases>=1200)break;
}
console.log({cases,branches:br,cuts});
