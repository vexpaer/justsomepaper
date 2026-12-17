// Independent regression over good characteristics; not a transcendence proof.
let checks=0;
for(const p of [101,103,107,109,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199]){
 const z=x=>((x%p)+p)%p,inv=a=>{a=z(a);if(!a)throw 0;let n=p-2,u=1;while(n){if(n&1)u=z(u*a);a=z(a*a);n>>=1}return u},div=(a,b)=>z(a*inv(b));
 const pts=[];for(let x=0;x<p;x++)for(let y=0;y<p;y++)if(z(y*y-4*x*x*x+4*x+1)===0)pts.push([x,y]);
 const sl=(P,Q)=>P[0]===Q[0]?div(12*P[0]*P[0]-4,2*P[1]):div(Q[1]-P[1],Q[0]-P[0]);
 const add=(P,Q)=>{if(!P)return Q;if(!Q)return P;if(P[0]===Q[0]&&z(P[1]+Q[1])===0)return null;const s=sl(P,Q),x=z(div(s*s,4)-P[0]-Q[0]);return[x,z(-P[1]-s*(x-P[0]))];};
 const mill=(U,V,P)=>{const W=add(U,V);if(!W)return z(P[0]-U[0]);const t=sl(U,V);return div(-(P[1]-U[1]-t*(P[0]-U[0])),2*(P[0]-W[0]));};
 for(const Q of pts.slice(0,10)){
 const a={1:Q},l={1:0};let ok=true;
 for(let k=2;k<=7;k++){a[k]=add(a[k-1],Q);if(!a[k]){ok=false;break;}l[k]=z(l[k-1]+div(sl(a[k-1],Q),2));}
 if(!ok)continue;
 for(let k=1;k<=7;k++){a[-k]=[a[k][0],z(-a[k][1])];l[-k]=z(-l[k]);}
 for(const P of pts.slice(-30)){
 try{
 const g={1:1};for(let k=2;k<=7;k++)g[k]=div(g[k-1],mill(a[k-1],Q,P));
 for(let k=1;k<=7;k++)g[-k]=div(P[0]-a[k][0],g[k]);
 for(let k=-7;k<=7;k++)for(let j=-7;j<=7;j++)if(k&&j&&Math.abs(k+j)<=7){
 try{if(k+j){let mm=mill(a[k],a[j],P);if(!mm)continue;if(z(g[k+j]*mm-g[k]*g[j]))throw Error("Miller");if(z(l[k+j]-l[k]-l[j]-div(sl(a[k],a[j]),2)))throw Error("zeta");}else if(z(g[k]*g[j]-(P[0]-a[k][0])))throw Error("vertical");checks++;}catch(e){if(e!==0)throw e;}
 }
 }catch(e){if(e!==0)throw e;}
 }
}
}
if(checks!==729960)throw Error("Unexpected replay count: "+checks);
console.log(checks+" exact cocycle, shift, or opposite-parameter checks passed.");
