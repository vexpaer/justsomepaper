// Exact outward dyadic interval replay for the refined two-collision bound.
// g++ -O3 -std=c++17 refine.cpp -o refine && ./refine
#include <array>
#include <vector>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <tuple>
#include <cstdint>
#include <fstream>
using Z=__int128_t;
constexpr Z S=Z(1)<<36;
Z fl(Z a,Z b){assert(b>0); Z q=a/b,r=a%b;return q-(r<0);}
Z ce(Z a,Z b){return -fl(-a,b);}
Z isqrt(Z a){assert(a>=0);if(!a)return 0;Z x=1;while(x*x<a)x*=2;for(;;){Z y=(x+a/x)/2;if(y>=x)return x;x=y;}}
struct I{
 Z lo,hi; I(long long a=0):lo(Z(a)*S),hi(Z(a)*S){} I(Z a,Z b):lo(a),hi(b){assert(a<=b);}
};
I frac(Z a,Z b){return I(fl(a*S,b),ce(a*S,b));}
I operator+(I a,I b){return I(a.lo+b.lo,a.hi+b.hi);}
I operator-(I a){return I(-a.hi,-a.lo);}
I operator-(I a,I b){return a+(-b);}
I operator*(I a,I b){Z x[4]={a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi};return I(fl(*std::min_element(x,x+4),S),ce(*std::max_element(x,x+4),S));}
I operator/(I a,I b){assert(b.lo>0); Z low[4]={fl(a.lo*S,b.lo),fl(a.lo*S,b.hi),fl(a.hi*S,b.lo),fl(a.hi*S,b.hi)}, high[4]={ce(a.lo*S,b.lo),ce(a.lo*S,b.hi),ce(a.hi*S,b.lo),ce(a.hi*S,b.hi)};return I(*std::min_element(low,low+4),*std::max_element(high,high+4));}
I sq(I a){Z l=a.lo<=0&&a.hi>=0?0:std::min(a.lo*a.lo,a.hi*a.hi),h=std::max(a.lo*a.lo,a.hi*a.hi);return I(fl(l,S),ce(h,S));}
I powi(I a,int n){if(!n)return I(1);if(n==1)return a;if(n%2==0)return sq(powi(a,n/2));return a*powi(a,n-1);}
I mx(I a,I b){return I(std::max(a.lo,b.lo),std::max(a.hi,b.hi));}
I mn(I a,I b){return I(std::min(a.lo,b.lo),std::min(a.hi,b.hi));}
I root(I a){Z l=std::max(Z(0),a.lo)*S,h=std::max(Z(0),a.hi)*S,b=isqrt(h);return I(isqrt(l),b+(b*b<h));}
I hs(int l,I z){I h=0;for(int j=0;j<l;j++)h=h+powi(z-2,l-1-j)*powi(I(-2),j);return h;}
long long falling(int n,int m){long long r=1;for(int i=0;i<m;i++)r*=n-i;return r;}
long long ipow(int n,int m){long long r=1;for(int i=0;i<m;i++)r*=n;return r;}

int scale, nr, np, nt;
std::vector<std::array<int,4>> ptypes;
std::vector<std::array<int,5>> ttypes;
std::vector<std::vector<int>> coeffs;
bool check(int n,I u,I v){
 I ls[3]={frac(n,3)*(1-u)+frac(n,2)*u*(1+v),frac(n,3)*(1-u)+frac(n,2)*u*(1-v),frac(n,3)*(1-u)};
 for(I &a:ls)a=I(std::max(Z(0),a.lo),std::min(Z(n)*S,a.hi));
 I x=ls[0],z=ls[2],q=frac(2,n-2),qq=(n+x-4)/I((n-2)*(n-2)),off=(n-4+mx(x-4,4-z))/I((n-2)*(n-2)),rs[3]={(ls[0]-2)/(n-2),(ls[1]-2)/(n-2),(ls[2]-2)/(n-2)},rho=mx(q,rs[0]);
 I FF=sq(ls[0])+sq(ls[1])+sq(ls[2]);FF=I(std::max(Z(n*n)*S/3,FF.lo),std::min(Z(n*n)*S,FF.hi));I M3=mx(0,FF-sq(FF)/(n*n));
 I cu=((n*n+3*FF+M3)/8-n)/frac(n*ipow(n-2,3),8);
 I mu[8],di[6][3],h[6][3],ds[6];
 for(int l=2;l<=7;l++){mu[l]=(1+powi(rs[0],l)+powi(rs[1],l)+powi(rs[2],l)+(n-4)*powi(-q,l))/n;}
 for(int l=2;l<=5;l++){ds[l]=0;for(int j=0;j<3;j++){h[l][j]=hs(l,ls[j]);di[l][j]=frac(1,n)+frac(n-1,n)*powi(-q,l)+h[l][j]/ipow(n-2,l);ds[l]=ds[l]+ls[j]*sq(di[l][j])/n;}}
 auto cap=[&](int g,bool o){if(g==1)return q;if(g==2)return o?off:qq;return frac(1,n)+powi(rho,g-2)*(qq-frac(1,n));};
 auto diag_bound=[&](int l,int g,int s){
   I A=mx(0,ds[l]-sq(mu[l])),B=mx(0,ds[g]-sq(mu[g])),cov=mu[l]*mu[g]+powi(rho,s)*root(A*B);
   I bound=mn(mn(mu[l]*cap(g,0),mu[g]*cap(l,0)),cov);
   bool co=s==0;for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)if(((di[l][i]-di[l][j])*(di[g][i]-di[g][j])).lo<0)co=false;
   if(co){I x=0;for(int j=0;j<3;j++)x=x+ls[j]*di[l][j]*di[g][j]/n;bound=mn(bound,x);}return bound;
 };
 auto two_one=[&](int g){I A=0,B=0,H=0;for(int j=0;j<3;j++){A=A+sq(ls[j])*h[g][j];B=B+ls[j]*h[g][j];H=mx(H,h[g][j]);}
 return (((1-powi(-q,g))/n)*(n*n+FF-4*n)/ipow(n-2,2)+(2*A+H*M3-4*B)/ipow(n-2,g+2))/n;};
 auto one_ab=[&](int a,int b){
   I A=(1-powi(-q,a))*ipow(n-2,a)/n,B=(1-powi(-q,b))*ipow(n-2,b)/n;
   I ma=0,mb=0,va=0,vb=0,sa=0,sb=0,sc=0,H=0;
   for(int j=0;j<3;j++){
     ma=ma+ls[j]*h[a][j]/n;mb=mb+ls[j]*h[b][j]/n;
     va=va+ls[j]*sq(h[a][j])/n;vb=vb+ls[j]*sq(h[b][j])/n;
     sa=sa+sq(ls[j])*h[a][j];sb=sb+sq(ls[j])*h[b][j];sc=sc+sq(ls[j])*h[a][j]*h[b][j];
     for(int k=0;k<3;k++)H=mx(H,h[a][j]*h[b][k]);
   }
   va=mx(0,va-sq(ma));vb=mx(0,vb-sq(mb));
   I lower=(a==b)?sq(A+ma):(A+ma)*(B+mb)-root(va*vb);
   return (A*B*n*n+A*sb+B*sa+sc+H*M3-2*n*lower)/(n*ipow(n-2,1+a+b));
 };

 auto cross=[&](int a,int b,int c){
   if(c==1)return cu;
   int tot=a+b+c;
   I v=mu[tot-a]*cap(a,a==1);
   for(int j:{b,c})v=mn(v,mu[tot-j]*cap(j,a==1));
   if(a==1&&b==1)v=mn(v,two_one(c));
   else if(a==1)v=mn(v,one_ab(b,c));
   return v;
 };
 std::vector<I> U,T;
 for(auto t:ptypes)U.push_back(t[0]?cross(t[1],t[2],t[3]):diag_bound(t[1],t[2],t[3]));
 for(auto t:ttypes){
  int kind=t[0],leaf=t[1],l=t[2],m=t[3],d=t[4];
  I fac=I(1)/ipow(n-1,leaf);
  if(kind==0)T.push_back(fac);
  else if(kind==1)T.push_back(fac*powi(mx(0,mu[l]),m)/ipow(n-1,(l-1)*(m-1))/powi(q,d));
  else if(kind==2)T.push_back(fac*sq(mx(0,mu[3]))/(n-1));
  else if(kind==3)T.push_back(fac*powi(mx(0,mu[3]),3));
  else if(kind==4)T.push_back(fac*sq(mx(0,mu[3])));
  else if(kind==5)T.push_back(fac/ipow(n,3));
  else if(kind==6||kind==7){I rm=mx(0,(n-4-mx(x-4,4-z))/ipow(n-2,2));T.push_back(kind==6?fac*sq(rm)*mx(0,mu[4]):fac*rm*sq(mx(0,mu[4])));}
  else assert(false);
 }
 for(auto &a:coeffs){
  I score=0;
  int k=0;
  for(int l=2;l<=7;l++)score=score+a[k++]*mu[l];
  for(auto b:U)score=score-a[k++]*b;
  for(auto b:T)score=score+a[k++]*b;
  assert(k==int(a.size()));
  score=score/scale;
  I gap=frac(falling(n,8),ipow(n,8))-powi(frac(n-2,n),7)*(1-score);
  if(gap.lo>=0)return true;
 }
 return false;
}
int main(){
 struct Box{Z a,b,c,d;int depth;};
 std::ifstream in("bounds8.txt"); int nn; in>>scale>>nn>>np>>nt; assert(scale>0 && nn>0 && np>0 && nt>0);
 for(int i=0;i<np;i++){std::array<int,4> t;for(int &v:t)in>>v;ptypes.push_back(t);}
 for(int i=0;i<nt;i++){std::array<int,5> t;for(int &v:t)in>>v;ttypes.push_back(t);}
 for(int k=0;k<nn;k++){
  int n;in>>n>>nr;assert(n>=18 && n<=30 && nr>0);coeffs.clear();
  for(int i=0;i<nr;i++){std::vector<int> a(6+np+nt);for(int &v:a){in>>v;assert(v>=0);}coeffs.push_back(a);}
  assert(in);
  std::vector<Box> todo={{0,S,0,S,0}};long long done=0;int deep=0;
  while(!todo.empty()){
   auto [a,b,c,d,depth]=todo.back();todo.pop_back();
   if(check(n,I(a,b),I(c,d))){done++;deep=std::max(deep,depth);continue;}
   assert(depth<32);
   if(b-a>=d-c){Z e=(a+b)/2;todo.push_back({a,e,c,d,depth+1});todo.push_back({e,b,c,d,depth+1});}
   else{Z e=(c+d)/2;todo.push_back({a,b,c,e,depth+1});todo.push_back({a,b,e,d,depth+1});}
  }
  std::cout<<"n="<<n<<" boxes="<<done<<" depth="<<deep<<std::endl;
 }
}

