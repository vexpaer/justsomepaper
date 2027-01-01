#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using U=uint64_t;
#ifndef PRIME
#define PRIME 1000003
#endif
#ifndef SEED
#define SEED 20270101
#endif
constexpr int n=6,K=6,R=42,P=PRIME;
U req[64];
int row[64][42];
uint64_t nodes=0,leaves=0,core=0,pass=0,fail=0;
int powmod(int a,int b){int64_t v=1;for(;b;b>>=1,a=int(int64_t(a)*a%P))if(b&1)v=v*a%P;return int(v);}
int rank(U m){
 int a[42][42],t=0;
 for(int i=0;i<64;i++)if((m>>i)&1){
  for(int j=0;j<42;j++)a[t][j]=row[i][j];
  t++;
 }
 int r=0;
 for(int j=0;j<42&&r<t;j++){
  int i=r;while(i<t&&!a[i][j])i++;if(i==t)continue;
  for(int l=j;l<42;l++)std::swap(a[r][l],a[i][l]);
  int inv=powmod(a[r][j],P-2);
  for(int l=j;l<42;l++)a[r][l]=int(int64_t(a[r][l])*inv%P);
  for(i=r+1;i<t;i++)if(a[i][j]){
   int f=a[i][j];
   for(int l=j;l<42;l++){a[i][l]=int((a[i][l]-int64_t(f)*a[r][l])%P);if(a[i][l]<0)a[i][l]+=P;}
  }
  r++;
 }
 return r;
}
std::vector<int> order,invorder;
void dfs(int pos,U mask,int count){
 nodes++;
 if(count==R){
  leaves++;
  // no need to skip low-incidence: checking ALL 42-face downsets
  int s=rank(mask);
  if(s==R)pass++;
  else {fail++;std::cout<<"DEFICIENT AT CHOSEN POINT "<<mask<<" rank="<<s<<"\n";}
  return;
 }
 if(pos==(int)order.size()||count+(int)order.size()-pos<R)return;
 int f=order[pos];
 if((mask&req[f])==req[f])dfs(pos+1,mask|(U(1)<<f),count+1);
 dfs(pos+1,mask,count);
}
int main(){
 for(int q=2;int64_t(q)*q<=P;q++)if(P%q==0)abort();
 // deterministic nonzero evaluation points; incidence columns = w derivative plus log vars
 uint64_t seed=SEED;
 for(int j=0;j<K;j++){
  int x[n];for(int i=0;i<n;i++){seed=seed*6364136223846793005ULL+1;x[i]=1+(seed>>32)%(P-1);}
  for(int f=0;f<64;f++){
   int w=1;for(int i=0;i<n;i++)if((f>>i)&1)w=int(int64_t(w)*x[i]%P);
   row[f][j*(n+1)]=w;
   for(int i=0;i<n;i++)row[f][j*(n+1)+1+i]=((f>>i)&1)?w:0;
  }
 }
 for(int f=1;f<64;f++)req[f]=0; // immediate subsets suffice because earlier family downward closed
 for(int f=1;f<64;f++)for(int i=0;i<n;i++)if((f>>i)&1)req[f]|=U(1)<<(f^(1<<i));
 for(int f=1;f<64;f++)order.push_back(f);
 std::sort(order.begin(),order.end(),[](int a,int b){return std::popcount((unsigned)a)<std::popcount((unsigned)b)||(std::popcount((unsigned)a)==std::popcount((unsigned)b)&&a<b);});
 dfs(0,1,1);
 std::cout<<"nodes="<<nodes<<" leaves="<<leaves<<" full="<<pass<<" rank_at_point_below42="<<fail<<"\n";
}
