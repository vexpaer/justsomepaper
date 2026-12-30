#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using I=long long;using W=__int128_t;
constexpr I D=1048576,D2=D*D,N=434515,M=388476,HN=3672157,HM=648000;
struct Box {std::array<I,4> l,h;};
I sq(I x){return x*x;}
I rootdn(I x){assert(x>=0);I l=0,h=1;while(W(h)*h<=x)h*=2;while(h-l>1){I m=(l+h)/2;if(W(m)*m<=x)l=m;else h=m;}return l;}
I rootup(I x){I l=rootdn(x);return l+(sq(l)<x);}
I ceildiv(W a,W b){assert(a>=0&&b>0);return I((a+b-1)/b);}

int main(int argc,char**argv){
 const I target=argc>1?std::stoll(argv[1]):2890;
 std::vector<Box> S{{{0,0,0,0},{5*D,5*D,5*D,5*D}}};
 I nodes=0,empty=0,odd=0,rank=0,base=0,projector=0;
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
  // Independent interval uses endpoint maxima (no triangular vertex optimization) for residual.
  I gap=std::max(I(0),8*D-B.l[0]-B.l[1]);
  I imbalance=std::max(I(0),B.l[0]-B.h[1]-2*D), ge=std::max(I(0),sq(gap)-sq(imbalance));
  I E=4*rootup(gap*D), E4=E, EO=E;
  I zb=std::max(I(0),2*B.l[0]+B.l[1]-12*D), db=0;
  if(gap<=2*D && B.l[1]>=3*D){ I dhi=std::max(I(0),B.h[0]-B.l[1]); I l0=(sq(2*D-gap)-sq(dhi))/2, lh=2*(D2-sq(4*D-B.l[1])); if(l0>=0&&lh>=0){ I dr=std::max(I(0),std::min(rootdn(l0),rootdn(lh)-rootup(2*sq(gap)))); db=dr; } }

  if(gap<=D/2){ I dlo=std::max(I(0),B.l[0]-B.h[1]); I b0=D2-2*gap*D+(3*sq(gap)+sq(dlo))/2-sq(B.h[2])-sq(B.h[3]); I bh=D2+sq(std::max(I(0),dlo-gap))/2-sq(B.h[2]+gap)-sq(B.h[3]+gap); zb=std::max(zb,rootdn(std::max(I(0),std::min(b0,bh)))-rootup(3*sq(gap))); }
  a=std::max(a,rootdn(sq(zb)+sq(db)));p4=sq(a);
  a=std::max(a,D-rootup(2*sq(gap)));p4=sq(a);
  if(gap<=2*D){ I low=rootdn(std::max(I(0),D2-ceildiv(sq(gap),16)))-ceildiv(5*gap,4); a=std::max(a,std::min(D-gap,low));p4=sq(a); }

  if(gap==0){a=std::max(a,D);p4=sq(a);}else if(gap<D){ I L=0,H=D-gap-1; while(L<H){ I mid=(L+H+1)/2; I km=std::max(imbalance,B.l[0]-B.h[1]-2*mid-2*gap), gm=std::max(I(0),sq(gap)-sq(km)); if((16*W(sq(mid+gap))+10*W(gm))*(mid+2*gap)+9*W(gm)*mid<16*W(D2)*(mid+2*gap))L=mid;else H=mid-1; } a=std::max(a,L);p4=sq(a); }

  if(gap>0&&gap<D){ I L=0,H=D-gap-1; while(L<H){I mid=(L+H+1)/2; I km=std::max(imbalance,B.l[0]-B.h[1]-2*mid-2*gap), gm=std::max(I(0),sq(gap)-sq(km));const W n=2,d=1; if((n*(W(sq(mid+gap))-D2)+d*gm)*((2*n-d)*mid+2*n*gap)+d*d*gm*mid<0)L=mid;else H=mid-1;}a=std::max(a,L);p4=sq(a);}
  if(gap>0&&gap<D){ I L=0,H=D-gap-1; while(L<H){I mid=(L+H+1)/2; I K=std::max(I(0),B.l[0]-B.h[1]-2*mid-2*gap), G=std::max(I(0),sq(gap)-sq(K)); if((2*(W(sq(mid+gap))-D2)+G)*(3*mid+4*gap+4*K)+W(G)*mid<0)L=mid;else H=mid-1;}a=std::max(a,L);p4=sq(a);}
  if(gap<=D/2){ E4=std::min(E,2*rootup(gap*(2*D-gap))+2*rootup(2*sq(gap))); EO=std::min(E,rootup(gap*(8*D-3*gap))+2*gap); }
  I cross=ceildiv(W(11)*gap*rootup(2*gap*D),2);
  E4=std::min(E4,rootup(8*gap*D+4*sq(gap)+cross));
  EO=std::min(EO,rootup(8*gap*D+sq(gap)+cross));
  I diff=std::max(I(0),B.h[0]-B.l[1]);
  I R1new=std::min(4*D2,std::max((sq(diff)+1)/2+2*gap*D+sq(B.h[2])+sq(B.h[3]),2*sq(4*D-B.l[1])+sq(B.h[2]+gap)+sq(B.h[3]+gap)));
  I dis=std::max(sq(B.l[0]-4*D),sq(B.h[0]-4*D))+std::max(sq(B.l[1]-4*D),sq(B.h[1]-4*D))+sq(B.h[2])+sq(B.h[3]);
  // On a hypothetical violation, A3*D^2 is bounded above by the outward rounded rational.
  for(int j=0;j<4;j++){
    W top=W(100)*HM*hi-W(target)*HM*D2-W(100)*HN*p4;
    if(top<=0)break;
    I a3=ceildiv(top*M,W(100)*HM*N);
    I OR=std::min(8*D2,sq(rootup(dis+a3)+EO));
    I A1R=std::min({R1new,OR,sq(rootup(dis)+E)});
    I a4=std::max(D2,9*D2-A1R-(OR+1)/2);
    a=std::max(a,rootdn(a4)-E4);p4=sq(a);
  }
  I a3lo=sq(std::max(I(0),B.l[2]-gap))+sq(std::max(I(0),B.l[3]-gap));
  if(W(100)*(W(M)*(W(HM)*hi-W(HN)*p4)-W(HM)*N*a3lo)<=W(target)*M*HM*D2){++projector;continue;}

  if(W(100)*(W(HM)*hi-W(HN)*p4)<=W(target)*HM*D2){++base;continue;}
  if(W(100)*(W(HM)*(W(N)*34*D2-W(N-M)*lo)-W(M)*HN*p4)<=W(target)*M*HM*D2){++odd;continue;}
  // Fixed y=(t/20)*(low+high)/2, with denom 40D.
  std::array<I,4> u{};for(int i=0;i<4;i++)u[i]=B.l[i]+B.h[i];
  std::array<I,8> e{};
  for(int v=0;v<8;++v){I x=u[0];for(int j=1;j<4;++j)x+=((v>>(j-1))&1)?-u[j]:u[j];e[v]=std::abs(x);}
  std::sort(e.begin(),e.end());bool closed=false;
  for(I t: {20,21,22,23,24,25,26,28,30,32,35,40,50,60,80}){
    W G=0;for(int j=0;j<8;++j){I v=j<3?t*e[j]:std::max(I(0),t*e[j]-320*D);G+=W(v)*v;}
    W cub=0,ysq=0;
    auto val=[&](int i,I m){return W(M+N)*1600*sq(m)-W(80)*N*m*t*u[i];};
    W pair=-(W(1)<<110);
    auto take=[&](I x,I y){if(x>=B.l[0]&&x<=B.h[0]&&y>=B.l[1]&&y<=B.h[1]&&x+y<=8*D)pair=std::max(pair,val(0,x)+val(1,y));};
    for(I x:{B.l[0],B.h[0]}){for(I y:{B.l[1],B.h[1]})take(x,y);take(x,8*D-x);}
    for(I y:{B.l[1],B.h[1]})take(8*D-y,y);
    assert(pair>-(W(1)<<110));cub=pair;
    for(int i=0;i<4;i++){I y=t*u[i];ysq+=W(y)*y;if(i>=2)cub+=std::max(val(i,B.l[i]),val(i,B.h[i]));}
    // denominator 12800 M HM D² for full profile bound
    if(W(100)*(W(HM)*(8*cub+8*W(N)*ysq-W(N)*G)-W(12800)*M*HN*p4)<=W(target)*12800*M*HM*D2){closed=true;break;}
  }
  if(closed){++rank;continue;}
  int i=3;for(int j=2;j>=0;--j)if(B.h[j]-B.l[j]>B.h[i]-B.l[i])i=j;
  I mid=(B.l[i]+B.h[i])/2;
  if(mid==B.l[i]){std::cerr<<"UNRESOLVED\n";return 1;}
  Box C=B;C.h[i]=mid;B.l[i]=mid;S.push_back(B);S.push_back(C);
 }
 std::cout<<"Independent direct dyadic proof PASS "<<nodes<<" nodes; "<<base<<" A1, "<<odd<<" odd, "<<rank<<" rank, "<<projector<<" projector, "<<empty<<" empty\n";
 assert(nodes==2*(base+odd+rank+empty+projector)-1); 
}

