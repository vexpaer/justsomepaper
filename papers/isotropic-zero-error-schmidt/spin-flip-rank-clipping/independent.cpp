#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using I=long long;using W=__int128_t;
constexpr I D=32768,D2=D*D,N=434515,M=388476,HN=3672157,HM=648000;
struct Box {std::array<I,4> l,h;};
I sq(I x){return x*x;}
int main(){
 std::vector<Box> S{{{0,0,0,0},{5*D,5*D,5*D,5*D}}};
 I nodes=0,empty=0,odd=0,rank=0,base=0;
 while(!S.empty()){
  Box B=S.back();S.pop_back();++nodes;
  // Independent propagation: use original box lower bounds, monotonicity, prefix sum.
  for(int j=3;j>0;--j) B.l[j-1]=std::max(B.l[j-1],B.l[j]);
  for(int j=1;j<4;++j) B.h[j]=std::min(B.h[j],B.h[j-1]);
  I sum=0;bool feasible=true;
  const I cap[]={5,8,9,12};
  for(int j=0;j<4;++j){sum+=B.l[j];if(sum>cap[j]*D){feasible=false;break;}for(int i=0;i<=j;++i)B.h[i]=std::min(B.h[i],cap[j]*D-sum+B.l[i]);}
  I lo=0,hi=0;
  for(int i=0;i<4;++i){if(B.l[i]>B.h[i])feasible=false;lo+=sq(B.l[i]);hi+=sq(B.h[i]);}
  hi=std::min(hi,36*D2);
  if(!feasible||lo>hi){++empty;continue;}
  I a=0,b=2*D;
  while(a<b){I m=(a+b+1)/2;if(856*D2+32*D*m+18*sq(m)<=25*lo)a=m;else b=m-1;}
  a=std::max(a,B.l[0]+B.l[1]+B.l[2]+B.l[3]-9*D); I p4=sq(a);
  if(W(100)*(W(HM)*hi-W(HN)*p4)<=W(3308)*HM*D2){++base;continue;}
  if(W(100)*(W(HM)*(W(N)*34*D2-W(N-M)*lo)-W(M)*HN*p4)<=W(3308)*M*HM*D2){++odd;continue;}
  std::array<I,8> e{};
  for(int v=0;v<8;++v){I x=B.l[0],y=B.h[0];for(int j=1;j<4;++j)if((v>>(j-1))&1){x-=B.h[j];y-=B.l[j];}else{x+=B.l[j];y+=B.h[j];}e[v]=std::max({I(0),x,-y});}
  std::sort(e.begin(),e.end());I G=0;
  for(int j=0;j<8;++j)G+=sq(j<3?e[j]:std::max(I(0),e[j]-8*D));
  // Separate direct interval upper, no tangent certificates.
  if(W(100)*(W(HM)*(W(8)*M*hi-W(N)*G)-W(8)*M*HN*p4)<=W(3308)*8*M*HM*D2){++rank;continue;}
  int i=3;for(int j=2;j>=0;--j)if(B.h[j]-B.l[j]>B.h[i]-B.l[i])i=j;
  I mid=(B.l[i]+B.h[i])/2;
  if(mid==B.l[i]){std::cerr<<"UNRESOLVED\n";return 1;}
  Box C=B;C.h[i]=mid;B.l[i]=mid;S.push_back(B);S.push_back(C);
 }
 std::cout<<"Independent direct dyadic proof PASS "<<nodes<<" nodes; "<<base<<" A1, "<<odd<<" odd, "<<rank<<" rank, "<<empty<<" empty\n";
 assert(nodes==2*(base+odd+rank+empty)-1); assert(nodes==3801087 && base==927 && odd==414 && rank==1899201 && empty==2);
}
