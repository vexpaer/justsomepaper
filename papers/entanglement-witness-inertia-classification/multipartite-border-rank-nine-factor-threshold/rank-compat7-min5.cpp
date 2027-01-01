#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
using U=__uint128_t;using U64=uint64_t;
#ifndef PRIME
#define PRIME 1000003
#endif
#ifndef SEED
#define SEED 20270101
#endif
#ifndef KVAL
#define KVAL 7
#endif
#ifndef SIZE
#define SIZE 56
#endif
#ifndef GOALVAL
#define GOALVAL 54
#endif
constexpr int P=PRIME,K=KVAL,V=7,C=K*8,R=SIZE,GOAL=GOALVAL;
struct Hash {size_t operator()(U x)const{return std::hash<U64>{}((U64)x)^std::rotl(std::hash<U64>{}((U64)(x>>64)),1);}};
int row[128][C];U up[128],req[128];std::unordered_set<U,Hash> seen;std::vector<int> order;
uint64_t nodes=0,cert=0,fail=0;
int powmod(int a,int k){int64_t r=1;for(;k;k>>=1,a=int(int64_t(a)*a%P))if(k&1)r=r*a%P;return r;}
int pc(U x){return std::popcount((U64)x)+std::popcount((U64)(x>>64));}
int rank(U m){int A[128][C],n=0;for(int f=0;f<128;f++)if(m>>f&1){for(int j=0;j<C;j++)A[n][j]=row[f][j];n++;}int r=0;
for(int j=0;j<C&&r<n&&r<GOAL;j++){int i=r;while(i<n&&!A[i][j])i++;if(i==n)continue;for(int l=j;l<C;l++)std::swap(A[i][l],A[r][l]);int v=powmod(A[r][j],P-2);for(int l=j;l<C;l++)A[r][l]=int(int64_t(A[r][l])*v%P);for(i=r+1;i<n;i++)if(A[i][j]){int w=A[i][j];for(int l=j;l<C;l++){A[i][l]=int((A[i][l]-int64_t(w)*A[r][l])%P);if(A[i][l]<0)A[i][l]+=P;}}r++;}return r;}
std::vector<std::array<int,128>> perms;
U trans(U m,const std::array<int,128>&p){U r=0;for(int f=0;f<128;f++)if(m>>f&1)r|=U(1)<<p[f];return r;}
void rec(U m,int n){for(int i=0;i<V;i++){int d=0;for(int f=0;f<128;f++)if((m>>f&1)&&(f>>i&1))d++;if(d<5)return;}if(seen.contains(m))return;for(auto&p:perms)seen.insert(trans(m,p));nodes++;
if(n==R){int d=rank(m);if(d<GOAL){fail++;std::cout<<"FAIL "<<(U64)(m>>64)<<" "<<(U64)m<<" rank "<<d<<std::endl;}else cert++;return;}
for(int f=1;f<128;f++)if((m>>f&1)&&!(m&up[f]))rec(m^(U(1)<<f),n-1);}
int main(){for(int q=2;int64_t(q)*q<=P;q++)if(P%q==0)return 2;U64 seed=SEED;
for(int j=0;j<K;j++){int x[V];for(int i=0;i<V;i++){seed=seed*6364136223846793005ULL+1;x[i]=1+(seed>>32)%(P-1);}for(int f=0;f<128;f++){int w=1;for(int i=0;i<V;i++)if(f>>i&1)w=int(int64_t(w)*x[i]%P);row[f][j*(V+1)]=w;for(int i=0;i<V;i++)row[f][j*(V+1)+1+i]=(f>>i&1)?w:0;}}
for(int f=0;f<128;f++)for(int g=0;g<128;g++)if(g!=f&&(g&f)==f)up[f]|=U(1)<<g;
for(int type=0;type<2;type++){U full=0;for(int f=0;f<128;f++){bool bad=type==0?((f&3)==3||(f&12)==12):std::popcount((unsigned)(f&7))>1;if(!bad)full|=U(1)<<f;}perms.clear();seen.clear();std::array<int,V> p={0,1,2,3,4,5,6};do{std::array<int,128> q;for(int f=0;f<128;f++){int g=0;for(int i=0;i<V;i++)if(f>>i&1)g|=1<<p[i];q[f]=g;}if(trans(full,q)==full)perms.push_back(q);}while(std::next_permutation(p.begin(),p.end()));
nodes=cert=fail=0;rec(full,pc(full));std::cout<<"type="<<type<<" domain="<<pc(full)<<" group="<<perms.size()<<" nodes="<<nodes<<" labeled="<<seen.size()<<" rankpass="<<cert<<" fail="<<fail<<std::endl;if(fail)return 1;}}
