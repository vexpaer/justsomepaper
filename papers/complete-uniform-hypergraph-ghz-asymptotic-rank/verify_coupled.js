function verify(){
  const B=BigInt;
  function upper(q, ex, terms, a,b){
    let den=1n,num=1n;
    for(const [n,d] of terms){ num=num*d+n*den;den*=d;}
    if(!(q**B(ex*a)*num**B(b)<2n**B(b)*den**B(b)))throw Error("power certificate");
  }
  for(const [f,q,e,d] of [[529n,6n,7n,2n],[279n,5n,7n,2n],[134n,2048n,9n,14n],[141n,32n,10n,7n]])if(f**d>q**e)throw Error("floor bound");
  upper(6n,1,[[16n,529n],[168n,7776n]],5,14);
  upper(5n,1,[[16n,279n],[168n,3125n]],4,11);
  upper(2048n,1,[[20n,134n],[330n,2048n**8n],[420n,2048n**6n]],1,14);
  upper(32n,5,[[18n,141n],[240n,32n**10n],[252n,32n**5n]],1,31);
  let pairs=0;
  for(let r=6n;r<=260n;r++){
    if(r*(r+1n)<3n||7n*(r+2n)*(r+1n)<30n*r||7n*(r+3n)*(r+2n)*(r+1n)<300n*r||7n*(r+1n)*(r+2n)<100n)throw Error("base layer");
    for(let t=2n;t<=r-4n;t++){
      if(4n*5n**(t-1n)<2n*t*(t+3n)||9n*5n**(t-1n)<20n*t)throw Error("layer");
      pairs++;
    }
  }
  return {powerCertificates:4,layerChecks:pairs};
}
console.log(verify());
