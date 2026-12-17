// Exact integer quadratic-order parity replay; not a transcendence proof.
let cases=0,additions=0;
const p=x=>((x%2)+2)%2;
const E=(a,b)=>a[0]*b[1]-a[1]*b[0];
const Q=a=>p(a[0]+a[1]+a[0]*a[1]);
for(let D=-400;D<0;D++)if(p(D)===1?((D%4)+4)%4===1:D%4===0){
 const r=p(D),c=(r-D)/4;
 const mul=([a,b],[u,v])=>[a*u-c*b*v,a*v+b*u+r*b*v];
 const conj=([a,b])=>[a+r*b,-b];
 for(let n=-6;n<=6;n++){
  const z=r?[-n,2*n]:[0,n];let all=true;
  for(let u=-2;u<=2;u++)for(let v=-2;v<=2;v++){
   let w=[u,v];if(p(E(w,mul(z,w))))all=false;
   for(let a=-3;a<=3;a++)for(let b=-3;b<=3;b++){
    const t=[a,b],h=mul(t,w),V=[v,1-u];
    if(E(V,h)!==E(mul(conj(t),V),w))throw Error("adjoint");
    const g=mul([-conj(t)[0],-conj(t)[1]],V);
    if(p(E(V,h)+E(w,g)))throw Error("skew pairing");
    if(p(Q(V)+Q(h)+Q([V[0]+h[0],V[1]+h[1]]))!==p(E(V,h)))throw Error("polarization");
    additions++;
   }
   cases++;
  }
  if(all!==(r===1||p(n)===0))throw Error("obstruction");
 }
}
if(cases!==65000||additions!==3185000)throw Error("replay count");
console.log({cases,additions});
