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
#ifndef TYPE
#define TYPE 0
#endif
#ifndef SIZE
#define SIZE 64
#endif

constexpr int n=7,K=6,R=SIZE,P=PRIME,TMIN=24,TMAX=25;
U req[64],vmask[6];int row[128][48];
std::vector<int> order;std::vector<std::array<int,64>> perms;
std::unordered_set<U> covered;
std::vector<std::pair<U,int>> reps;
uint64_t nodes=0,leaves=0,core=0,pass=0,fail=0;
int powmod(int a,int b){int64_t v=1;for(;b;b>>=1,a=int(int64_t(a)*a%P))if(b&1)v=v*a%P;return int(v);}
// Returns exact modular Jacobian rank.
int rank(U base,U link){
 int a[R][48],t=0;
 for(int i=0;i<64;i++) for(int j=0;j<=1;j++)if(((j?link:base)>>i)&1){
  for(int l=0;l<48;l++)a[t][l]=row[i+64*j][l];
  t++;
 }
 if(t!=R)abort();
 int r=0;
 for(int j=0;j<48&&r<t;j++){
  int i=r;while(i<t&&!a[i][j])i++;if(i==t)continue;
  for(int l=j;l<48;l++)std::swap(a[r][l],a[i][l]);
  int inv=powmod(a[r][j],P-2);
  for(int l=j;l<48;l++)a[r][l]=int(int64_t(a[r][l])*inv%P);
  for(i=r+1;i<t;i++)if(a[i][j]){
   int f=a[i][j];for(int l=j;l<48;l++){a[i][l]=int((a[i][l]-int64_t(f)*a[r][l])%P);if(a[i][l]<0)a[i][l]+=P;}
  }
  r++;
 }
 return r;
}
U permute(U x,const std::array<int,64>& pp){
 U y=0;while(x){int j=std::countr_zero(x);x&=x-1;y|=U(1)<<pp[j];}return y;
}
void addrep(U mask,int t){
 if(covered.count(mask))return;
 reps.emplace_back(mask,t);for(auto& p:perms)covered.insert(permute(mask,p));
}
void links(int pos,U mask,int count){
 if(count>=TMIN)addrep(mask,count);
 if(count==TMAX||pos==(int)order.size())return;
 for(int i=pos;i<(int)order.size();i++){
  int f=order[i];if((mask&req[f])==req[f])links(i+1,mask|(U(1)<<f),count+1);
 }
}
bool down(U a){
  for(int f=1;f<64;f++)if((a>>f&1) && (a&req[f])!=req[f])return false;
  return true;
}
void test(U a,U b,std::vector<std::array<int,64>*>& stab){
  for(auto pp:stab)if(permute(b,*pp)<b)return;
  core++;int r=rank(a,b);if(r>=44)pass++;else {fail++;std::cout<<"FAIL "<<a<<" "<<b<<" rank="<<r<<std::endl;}
}
int main(){
 for(int q=2;int64_t(q)*q<=P;q++)if(P%q==0)abort();
 uint64_t seed=SEED;
 for(int j=0;j<K;j++){
  int x[n];for(int i=0;i<n;i++){seed=seed*6364136223846793005ULL+1;x[i]=1+(seed>>32)%(P-1);}
  for(int f=0;f<128;f++){
   int w=1;for(int i=0;i<n;i++)if((f>>i)&1)w=int(int64_t(w)*x[i]%P);
   row[f][j*(n+1)]=w;for(int i=0;i<n;i++)row[f][j*(n+1)+1+i]=((f>>i)&1)?w:0;
  }
 }
 for(int f=1;f<64;f++)for(int i=0;i<6;i++)if((f>>i)&1){req[f]|=U(1)<<(f^(1<<i));vmask[i]|=U(1)<<f;}
 U full=0; for(int f=0;f<64;f++){bool bad=TYPE==0?((f&3)==3||(f&12)==12):std::popcount((unsigned)(f&7))>1;if(!bad){full|=U(1)<<f;if(f)order.push_back(f);}}
 std::sort(order.begin(),order.end(),[](int a,int b){return std::popcount((unsigned)a)<std::popcount((unsigned)b)||(std::popcount((unsigned)a)==std::popcount((unsigned)b)&&a<b);});
 std::array<int,6> p={0,1,2,3,4,5};do{
  std::array<int,64> m{};for(int f=0;f<64;f++)for(int i=0;i<6;i++)if((f>>i)&1)m[f]|=1<<p[i];
  if(permute(full,m)==full)perms.push_back(m);
 }while(std::next_permutation(p.begin(),p.end()));
 links(0,1,1);std::cout<<"link orbits "<<reps.size()<<" from "<<covered.size()<<" labeled links"<<std::endl;
 for(auto [a,t]:reps){
   bool ok=true;for(int i=0;i<6;i++)if(!(a&vmask[i]))ok=false;if(!ok)continue;
   std::vector<std::array<int,64>*> stab;for(auto &pp:perms)if(permute(a,pp)==a)stab.push_back(&pp);
   int target=R-t;
   std::unordered_set<U> seen;
   auto rec=[&](auto&& self,U b,int k)->void {
     if(!seen.insert(b).second)return;nodes++;
     if(k==target){leaves++;test(a,b,stab);return;}
     for(int i=1;i<64;i++)if((b>>i&1)&&down(b^(U(1)<<i)))self(self,b^(U(1)<<i),k-1);
   };rec(rec,a,t);
 }
 std::cout<<"nodes="<<nodes<<" leaves="<<leaves<<" canonical_core="<<core<<" rank_ge_44="<<pass<<" fail="<<fail<<std::endl;
 return fail!=0;
}

