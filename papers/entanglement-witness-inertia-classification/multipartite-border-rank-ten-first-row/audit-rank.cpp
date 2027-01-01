#define main census_main
#include "link-rank3.cpp"
#undef main
#include <random>
int direct(const vector<int>& fs){
 int M[128][24],r=0;
 for(int i=0;i<(int)fs.size();i++)for(int j=0;j<C;j++)M[i][j]=rr[fs[i]][j];
 for(int j=0;j<C&&r<(int)fs.size();j++){int i=r;while(i<(int)fs.size()&&!M[i][j])i++;if(i==(int)fs.size())continue;
  for(int l=j;l<C;l++)swap(M[i][l],M[r][l]);int k=powmod(M[r][j],P-2);for(int l=j;l<C;l++)M[r][l]=int(int64_t(M[r][l])*k%P);
  for(i=r+1;i<(int)fs.size();i++)if(M[i][j]){int u=M[i][j];for(int l=j;l<C;l++){M[i][l]=int((M[i][l]-int64_t(u)*M[r][l])%P);if(M[i][l]<0)M[i][l]+=P;}}r++;
 }return r;
}
int main(){
 mt19937_64 gen(13117);int checks=0;
 for(n=6;n<=7;n++){C=3*(n+1);uint64_t seed=SEED;
  // independently generate the same points, compute row monomials and Euler derivatives
  for(int k=0;k<3;k++){int v[7];for(int j=0;j<n;j++){seed=seed*6364136223846793005ULL+1;v[j]=1+(seed>>32)%(P-1);}
   for(int f=0;f<(1<<n);f++){int w=1;for(int j=0;j<n;j++)if(f>>j&1)w=int(int64_t(w)*v[j]%P);rr[f][k*(n+1)]=w;for(int j=0;j<n;j++)rr[f][k*(n+1)+1+j]=(f>>j&1)?w:0;}}
  for(int rep=0;rep<800;rep++){vector<int> fs;for(int i=0;i<(1<<n);i++)fs.push_back(i);shuffle(fs.begin(),fs.end(),gen);fs.resize(1+gen()%48);
    fill(used,used+C,false);ranknow=0;vector<int> piv,cur;
    for(int f:fs){piv.push_back(add(f));cur.push_back(f);if(ranknow!=direct(cur)){cerr<<"ADD MISMATCH\n";return 1;}checks++;}
    while(!cur.empty()){rem(piv.back());piv.pop_back();cur.pop_back();if(ranknow!=direct(cur)){cerr<<"POP MISMATCH\n";return 1;}checks++;}
  }
 }
 cout<<"prime "<<P<<" direct incremental/add/rollback comparisons "<<checks<<" PASS\n";
}
