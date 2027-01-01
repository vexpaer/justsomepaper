#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
#include <unordered_set>
using U=uint64_t;
#ifndef PRIME
#define PRIME 1000003
#endif
#ifndef SEED
#define SEED 20270101
#endif
constexpr int P=PRIME,K=7,n=7,C=56;
uint32_t req[32],vmask[5];int row[128][C];
std::vector<int> order;std::vector<std::array<int,32>> perms;
std::unordered_set<uint32_t> covered;
std::vector<std::pair<uint32_t,int>> reps;
uint64_t nodes=0,leaves=0,core=0,pass=0,fail=0;uint64_t counts[71]={};
int powmod(int a,int b){int64_t v=1;for(;b;b>>=1,a=int(int64_t(a)*a%P))if(b&1)v=v*a%P;return int(v);}
int rank(uint32_t base,uint32_t b,uint32_t c,int m){
 int a[70][C],t=0;
 for(int i=0;i<32;i++)for(int j=0;j<3;j++)if(((j==0?base:j==1?b:c)>>i)&1){
  int f=i+(j==1?32:j==2?64:0);
  for(int l=0;l<C;l++)a[t][l]=row[f][l];t++;
 }
 if(t!=m)abort();
 int r=0;for(int j=0;j<C&&r<t&&r<m-14;j++){
  int i=r;while(i<t&&!a[i][j])i++;if(i==t)continue;
  for(int l=j;l<C;l++)std::swap(a[r][l],a[i][l]);
  int inv=powmod(a[r][j],P-2);
  for(int l=j;l<C;l++)a[r][l]=int(int64_t(a[r][l])*inv%P);
  for(i=r+1;i<t;i++)if(a[i][j]){
   int f=a[i][j];for(int l=j;l<C;l++){a[i][l]=int((a[i][l]-int64_t(f)*a[r][l])%P);if(a[i][l]<0)a[i][l]+=P;}
  }r++;
 }return r;
}
uint32_t permute(uint32_t x,const std::array<int,32>& p){uint32_t y=0;while(x){int i=std::countr_zero(x);x&=x-1;y|=uint32_t(1)<<p[i];}return y;}
void ideals(int pos,uint32_t a,int count){
 if(count>=22){
  bool ok=true;for(int i=0;i<5;i++)if(!(a&vmask[i]))ok=false;
  if(ok&&!covered.count(a)){reps.emplace_back(a,count);for(auto &p:perms)covered.insert(permute(a,p));}
 }
 if(count==26)return;
 for(int i=pos;i<(int)order.size();i++){int f=order[i];if((a&req[f])==req[f])ideals(i+1,a|(uint32_t(1)<<f),count+1);}
}
bool down(uint32_t a){for(int f=1;f<32;f++)if((a>>f&1)&&(a&req[f])!=req[f])return false;return true;}
void sub(uint32_t a,int pos,int k,std::unordered_set<uint32_t>& seen){
 if(!seen.insert(a).second)return;
 if(k==22)return;
 for(int i=1;i<32;i++)if((a>>i&1)&&down(a^(uint32_t(1)<<i)))sub(a^(uint32_t(1)<<i),0,k-1,seen);
}
int main(){
 for(int q=2;int64_t(q)*q<=P;q++)if(P%q==0)abort();
 uint64_t seed=SEED;
 for(int j=0;j<K;j++){int x[n];for(int i=0;i<n;i++){seed=seed*6364136223846793005ULL+1;x[i]=1+(seed>>32)%(P-1);}
 for(int f=0;f<128;f++){int w=1;for(int i=0;i<n;i++)if(f>>i&1)w=int(int64_t(w)*x[i]%P);row[f][j*8]=w;for(int i=0;i<n;i++)row[f][j*8+1+i]=(f>>i&1)?w:0;}}
 for(int f=1;f<32;f++)for(int i=0;i<5;i++)if(f>>i&1){req[f]|=uint32_t(1)<<(f^(1<<i));vmask[i]|=uint32_t(1)<<f;}
 for(int f=1;f<32;f++)order.push_back(f);
 std::sort(order.begin(),order.end(),[](int a,int b){return std::popcount((unsigned)a)<std::popcount((unsigned)b)||(std::popcount((unsigned)a)==std::popcount((unsigned)b)&&a<b);});
 std::array<int,5> p={0,1,2,3,4};do{std::array<int,32> m{};for(int f=0;f<32;f++)for(int i=0;i<5;i++)if(f>>i&1)m[f]|=1<<p[i];perms.push_back(m);}while(std::next_permutation(p.begin(),p.end()));
 ideals(0,1,1);std::cout<<"base orbits "<<reps.size()<<" from "<<covered.size()<<std::endl;
 for(auto [a,sz]:reps){
  std::unordered_set<uint32_t> subs;sub(a,0,sz,subs);
  std::vector<std::array<int,32>*> stab;for(auto &p:perms)if(permute(a,p)==a)stab.push_back(&p);
  for(auto b:subs)for(auto c:subs)if(b<=c){
    int m=sz+std::popcount(b)+std::popcount(c);if(m<66||m>70)continue;nodes++;
    bool ok=true;for(int j=0;j<5;j++)if(std::popcount(a&vmask[j])+std::popcount(b&vmask[j])+std::popcount(c&vmask[j])<22)ok=false;if(!ok)continue;
    leaves++;
    for(auto pp:stab){uint32_t u=permute(b,*pp),v=permute(c,*pp);if(u>v)std::swap(u,v);if(std::pair{u,v}<std::pair{b,c}){ok=false;break;}}
    if(!ok)continue;core++;counts[m]++;int r=rank(a,b,c,m);if(r>=m-14)pass++;else {fail++;std::cout<<"FAIL "<<a<<" "<<b<<" "<<c<<" "<<m<<" rank="<<r<<std::endl;}
  }
 }
 for(int m=66;m<=70;m++)std::cout<<"size="<<m<<" cores="<<counts[m]<<std::endl;
 std::cout<<"nodes="<<nodes<<" leaves="<<leaves<<" canonical_core="<<core<<" rank_ge_target="<<pass<<" fail="<<fail<<std::endl;return fail!=0;
}
