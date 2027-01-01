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
#ifndef SIZE
#define SIZE 64
#endif
static_assert(SIZE>=64 && SIZE<=73);
constexpr int n=7,K=7,R=SIZE,P=PRIME,TMIN=23,TMAX=(R==64?27:R==65?27:R==66?28:R==67?29:R==68?29:R==69?30:R==70?30:R==71?31:R==72?31:32);
U req[64],vmask[6];int row[128][56];
std::vector<int> order;std::vector<std::array<int,64>> perms;
std::unordered_set<U> covered;
std::vector<std::pair<U,int>> reps;
uint64_t nodes=0,leaves=0,core=0,pass=0,fail=0;
int powmod(int a,int b){int64_t v=1;for(;b;b>>=1,a=int(int64_t(a)*a%P))if(b&1)v=v*a%P;return int(v);}
// Returns exact modular Jacobian rank.
int proj[64][56],cc,lr;U up[64];
void prepare(U link){
 int a[64][56],t=0;for(int f=0;f<64;f++)if(link>>f&1){for(int j=0;j<56;j++)a[t][j]=row[f+64][j];t++;}
 int pivot[56],r=0;bool used[56]={};
 for(int j=0;j<56&&r<t;j++){int i=r;while(i<t&&!a[i][j])i++;if(i==t)continue;
 for(int l=j;l<56;l++)std::swap(a[r][l],a[i][l]);
 int inv=powmod(a[r][j],P-2);for(int l=j;l<56;l++)a[r][l]=int(int64_t(a[r][l])*inv%P);
 for(i=r+1;i<t;i++)if(a[i][j]){int f=a[i][j];for(int l=j;l<56;l++){a[i][l]=int((a[i][l]-int64_t(f)*a[r][l])%P);if(a[i][l]<0)a[i][l]+=P;}}
 pivot[r++]=j;used[j]=true;}
 lr=r;cc=56-r;
 for(int f=0;f<64;f++){int v[56];for(int j=0;j<56;j++)v[j]=row[f][j];
  for(int i=0;i<r;i++){int j=pivot[i],u=v[j];if(u)for(int l=j;l<56;l++){v[l]=int((v[l]-int64_t(u)*a[i][l])%P);if(v[l]<0)v[l]+=P;}}
  int t=0;for(int j=0;j<56;j++)if(!used[j])proj[f][t++]=v[j];
 }
}
int rank(U base,U link){
 int a[64][56],t=0;for(int f=0;f<64;f++)if(base>>f&1){for(int j=0;j<cc;j++)a[t][j]=proj[f][j];t++;}
 int r=0;
 for(int j=0;j<cc&&r<t&&r+lr<R-15;j++){int i=r;while(i<t&&!a[i][j])i++;if(i==t)continue;
 for(int l=j;l<cc;l++)std::swap(a[r][l],a[i][l]);
 int inv=powmod(a[r][j],P-2);for(int l=j;l<cc;l++)a[r][l]=int(int64_t(a[r][l])*inv%P);
 for(i=r+1;i<t;i++)if(a[i][j]){int f=a[i][j];for(int l=j;l<cc;l++){a[i][l]=int((a[i][l]-int64_t(f)*a[r][l])%P);if(a[i][l]<0)a[i][l]+=P;}}
 r++;}return lr+r;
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
std::vector<std::array<int,64>*> stab;
int basis[56][56];bool active[56];int br=0;uint64_t certified=0,rankcalls=0;
int push(int f){
 rankcalls++;
 int v[56];for(int j=0;j<cc;j++)v[j]=proj[f][j];
 for(int j=0;j<cc;j++)if(v[j]){
  if(active[j]){int u=v[j];for(int l=j;l<cc;l++){v[l]=int((v[l]-int64_t(u)*basis[j][l])%P);if(v[l]<0)v[l]+=P;}}
  else {int inv=powmod(v[j],P-2);for(int l=j;l<cc;l++)basis[j][l]=int(int64_t(v[l])*inv%P);
   active[j]=true;br++;return j;}
 }
 return -1;
}
void pop(int p){if(p>=0){active[p]=false;br--;}}
void bases(U avail,U mask,int count,U link,int t){
 nodes++;int want=R-t-count;
 if(std::popcount(avail)<want)return;
 for(int i=0;i<6;i++)if(std::popcount(mask&vmask[i])+std::popcount(link&vmask[i])+std::min(want,(int)std::popcount(avail&vmask[i]))<t)return;
 // All possible descendant base families contain the present independent rows.
 if(br+lr>=R-15){certified++;return;}
 if(want==0){
  leaves++;
  for(auto pp:stab)if(permute(mask,*pp)<mask)return;
  fail++;std::cout<<"FAIL "<<mask<<" "<<link<<" rank="<<lr+br<<std::endl;return;
 }
 int f=std::countr_zero(avail);
#ifdef DEGREE_ORDER
 for(U a=avail;a;a&=a-1){int j=std::countr_zero(a);if(std::popcount((unsigned)j)<std::popcount((unsigned)f))f=j;}
#endif
 U bit=U(1)<<f;
 if((mask&req[f])!=req[f])abort();
 int p=push(f);bases(avail^bit,mask|bit,count+1,link,t);pop(p);
 bases(avail&~up[f],mask,count,link,t);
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
 for(int f=1;f<64;f++)order.push_back(f);
 std::sort(order.begin(),order.end(),[](int a,int b){return std::popcount((unsigned)a)<std::popcount((unsigned)b)||(std::popcount((unsigned)a)==std::popcount((unsigned)b)&&a<b);});
 std::array<int,6> p={0,1,2,3,4,5};do{
  std::array<int,64> m{};for(int f=0;f<64;f++)for(int i=0;i<6;i++)if((f>>i)&1)m[f]|=1<<p[i];
  perms.push_back(m);
 }while(std::next_permutation(p.begin(),p.end()));
 links(0,1,1);std::cout<<"link orbits "<<reps.size()<<" from "<<covered.size()<<" labeled links"<<std::endl;
 for(int f=0;f<64;f++)for(int g=0;g<64;g++)if((g&f)==f)up[f]|=U(1)<<g;
 int ix=0;for(auto [l,t]:reps){
  stab.clear();for(auto &q:perms)if(permute(l,q)==l)stab.push_back(&q);
  prepare(l);br=0;for(int j=0;j<56;j++)active[j]=false;for(int f=0;f<64;f++)if(l>>f&1)push(f);
  bases(~l,l,t,l,t);
  if(++ix%100==0)std::cout<<"done "<<ix<<" nodes "<<nodes<<" leaves "<<leaves<<" certified "<<certified<<" rankcalls "<<rankcalls<<" fail "<<fail<<std::endl;
 }
 std::cout<<"nodes="<<nodes<<" leaves="<<leaves<<" certified_branches="<<certified<<" rankcalls="<<rankcalls<<" fail="<<fail<<std::endl;
 return fail!=0;
}
