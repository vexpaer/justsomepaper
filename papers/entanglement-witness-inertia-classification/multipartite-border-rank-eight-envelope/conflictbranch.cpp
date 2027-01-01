#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
#include <unordered_set>
using U=uint32_t;
#ifndef PRIME
#define PRIME 1000003
#endif
#ifndef SEED
#define SEED 20270101
#endif
constexpr int n=7,K=8,P=PRIME,C=64,R=71,TMIN=16;
U req[32],up[32],vmask[5];int row[128][C],basis[C][C];bool active[C];int br=0;
std::vector<std::array<int,32>> perms;std::vector<int> order;
std::unordered_set<U> covered;std::vector<U> reps;
uint64_t nodes=0,rankcalls=0,certified=0,fail=0,bcount=0,bskip=0;
int powmod(int a,int b){int64_t v=1;for(;b;b>>=1,a=int(int64_t(a)*a%P))if(b&1)v=v*a%P;return int(v);}
int push(int f){rankcalls++;int v[C];for(int j=0;j<C;j++)v[j]=row[f][j];for(int j=0;j<C;j++)if(v[j]){if(active[j]){int u=v[j];for(int l=j;l<C;l++){v[l]=int((v[l]-int64_t(u)*basis[j][l])%P);if(v[l]<0)v[l]+=P;}}else{int inv=powmod(v[j],P-2);for(int l=j;l<C;l++)basis[j][l]=int(int64_t(v[l])*inv%P);active[j]=true;br++;return j;}}return -1;}
void pop(int p){if(p>=0){active[p]=false;br--;}}
U permute(U x,const std::array<int,32>& pp){U y=0;while(x){int j=std::countr_zero(x);x&=x-1;y|=U(1)<<pp[j];}return y;}
void ideals(int pos,U mask,int count){if(count>=24&&!covered.count(mask)){reps.push_back(mask);for(auto&p:perms)covered.insert(permute(mask,p));}if(count==32)return;for(int i=pos;i<(int)order.size();i++){int f=order[i];if((mask&req[f])==req[f])ideals(i+1,mask|(U(1)<<f),count+1);}}
void cbranch(U base,U b,U avail,U c,int tc,int target){
 nodes++;int want=target-tc;if(want<0||std::popcount(avail)<want)return;
 for(int j=0;j<5;j++)if(std::popcount(base&vmask[j])+std::popcount(b&vmask[j])+std::popcount(c&vmask[j])+std::min(want,(int)std::popcount(avail&vmask[j]))<TMIN)return;
 if(br==64){certified++;return;}
 if(!want){fail++;std::cout<<"FAIL "<<base<<" "<<b<<" "<<c<<" "<<br<<std::endl;return;}
 int f=std::countr_zero(avail);
#ifdef DEGREE_ORDER
 for(U a=avail;a;a&=a-1){int j=std::countr_zero(a);if(std::popcount((unsigned)j)<std::popcount((unsigned)f))f=j;}
#endif
 U bit=U(1)<<f;if((c&req[f])!=req[f])abort();
 int p=push(f+64);cbranch(base,b,avail^bit,c|bit,tc+1,target);pop(p);
 cbranch(base,b,avail&~up[f],c,tc,target);
}
std::vector<std::array<int,32>*> stab;
void bbranch(U base,U avail,U b,int tb,int sz){
 int target=R-sz-tb;
 if(target<TMIN||tb>target)return;
 if(tb>=TMIN&&target<=sz){bool ok=true;for(auto p:stab)if(permute(b,*p)<b){ok=false;break;}
 if(ok){bcount++;int p=push(64);cbranch(base,b,base&~U(1),1,1,target);pop(p);}else bskip++;}
 if(tb==target)return;
 while(avail){int f=std::countr_zero(avail);U bit=U(1)<<f;avail^=bit;if((b&req[f])==req[f]){int p=push(f+32);bbranch(base,avail,b|bit,tb+1,sz);pop(p);}}
}
int main(){
 for(int q=2;int64_t(q)*q<=P;q++)if(P%q==0)abort();
 uint64_t seed=SEED;for(int j=0;j<K;j++){int x[n];for(int i=0;i<n;i++){seed=seed*6364136223846793005ULL+1;x[i]=1+(seed>>32)%(P-1);}for(int f=0;f<128;f++){int w=1;for(int i=0;i<n;i++)if(f>>i&1)w=int(int64_t(w)*x[i]%P);row[f][j*8]=w;for(int i=0;i<n;i++)row[f][j*8+1+i]=((f>>i)&1)?w:0;}}
 for(int f=1;f<32;f++)for(int i=0;i<5;i++)if(f>>i&1){req[f]|=U(1)<<(f^(1<<i));vmask[i]|=U(1)<<f;}
 for(int f=0;f<32;f++)for(int g=0;g<32;g++)if((g&f)==f)up[f]|=U(1)<<g;
 for(int f=1;f<32;f++)order.push_back(f);std::sort(order.begin(),order.end(),[](int a,int b){return std::popcount((unsigned)a)<std::popcount((unsigned)b)||(std::popcount((unsigned)a)==std::popcount((unsigned)b)&&a<b);});
 std::array<int,5> p={0,1,2,3,4};do{std::array<int,32> map{};for(int f=0;f<32;f++)for(int i=0;i<5;i++)if(f>>i&1)map[f]|=1<<p[i];perms.push_back(map);}while(std::next_permutation(p.begin(),p.end()));
 ideals(0,1,1);std::cout<<"base orbits "<<reps.size()<<" from "<<covered.size()<<std::endl;
 int ix=0;for(U a:reps){stab.clear();for(auto &p:perms)if(permute(a,p)==a)stab.push_back(&p);for(int j=0;j<C;j++)active[j]=false;br=0;for(int f=0;f<32;f++)if(a>>f&1)push(f);push(32);bbranch(a,a&~U(1),1,1,std::popcount(a));std::cout<<"base "<<++ix<<" B "<<bcount<<" skips "<<bskip<<" nodes "<<nodes<<" certified "<<certified<<" fail "<<fail<<std::endl;}
 std::cout<<"nodes="<<nodes<<" B="<<bcount<<" rankcalls="<<rankcalls<<" certified="<<certified<<" fail="<<fail<<std::endl;return fail!=0;
}
