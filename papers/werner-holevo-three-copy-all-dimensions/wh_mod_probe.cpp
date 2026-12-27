#include <cstdint>
#include <string>
#include <algorithm>
#include <array>
#include <functional>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
#include <tuple>
#include <vector>
#include <unordered_map>
static uint32_t prime=1000003;
struct Z{
 uint32_t v;
 Z(long long x=0){ x%=prime;v=uint32_t(x<0?x+prime:x); }
 Z&operator+=(const Z&b){v+=b.v;if(v>=prime)v-=prime;return *this;}
 Z&operator-=(const Z&b){v=(v>=b.v?v-b.v:v+prime-b.v);return *this;}
 Z&operator*=(const Z&b){v=uint32_t((uint64_t(v)*b.v)%prime);return *this;}
 Z operator-()const{return Z(v?-static_cast<long long>(v):0);}
 friend Z operator+(Z a,const Z&b){return a+=b;}
 friend Z operator-(Z a,const Z&b){return a-=b;}
 friend Z operator*(Z a,const Z&b){return a*=b;}
 friend bool operator==(const Z&a,const Z&b){return a.v==b.v;}
 friend bool operator!=(const Z&a,const Z&b){return !(a==b);}
 friend std::istream& operator>>(std::istream&in,Z&z){std::string s;in>>s;uint64_t w=0;for(char c:s)if(c>='0'&&c<='9')w=(w*10+c-'0')%prime;z=Z(!s.empty()&&s[0]=='-'?-static_cast<long long>(w):static_cast<long long>(w));return in;}
 friend std::ostream& operator<<(std::ostream&o,const Z&a){return o<<a.v;}
}; using V=std::vector<Z>; using D=std::unordered_map<int,Z>;
using DD=std::vector<std::vector<D>>;
using Perm=std::array<int,3>;
const std::vector<Perm> P={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
int cyc(const Perm&p){if(p==P[0])return 3;return p[p[0]]==0&&p[p[1]]==1?2:1;}
Perm mul(const Perm&p,const Perm&q){return {p[q[0]],p[q[1]],p[q[2]]};}
void prune(D& d){for(auto it=d.begin();it!=d.end();){if(it->second==0)it=d.erase(it);else ++it;}}
void add(D& a,const D& b,const Z& s){if(s!=0)for(auto&[i,j]:b)a[i]+=j*s;}
D concat(const D& a,const D& b){
 D out;if(a.empty()||b.empty())return out;
 if(a.size()<=10000 && b.size()<=10000)out.reserve(std::min((size_t)25000,a.size()*b.size()));
 for(const auto& [i,j]:a)for(const auto& [k,l]:b)out[i+k]+=j*l;
 prune(out);return out;
}
Z pow(Z x,unsigned e){Z t=1;for(;e;e>>=1,x*=x)if(e&1)t*=x;return t;}
template<class T> T read(){T x;if(!(std::cin>>x))throw std::runtime_error("failed input");return x;}
int main(){
 if(auto p=std::getenv("WH_MOD_PRIME"))prime=std::atoi(p);
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 int n=read<int>(),nt=read<int>(),nr=read<int>(),ns=read<int>(),ng=read<int>();
 Z numerator=read<Z>(), denominator=read<Z>();
 if(static_cast<uint32_t>(n)>=prime)throw std::runtime_error("need characteristic larger than n");
 int keys[6]={1,0,0,0,0,0};for(int i=1;i<6;i++)keys[i]=keys[i-1]*(n+1);
 std::unordered_map<int,int> runs;
 for(int i=0;i<ns;i++){int a=read<int>(),b=read<int>();runs.emplace(a,b);}
 Z g=numerator*denominator, y0=numerator-denominator, y=y0*denominator, gy=numerator*y0;
 Z t[3][3][6][2][2];
 const int E[3][2]={{2,0},{-1,1},{-1,-1}};
 const int A0[6]={1,1,0,0,0,0}, A1[6]={1,-1,0,0,0,0};
 const int a[2]={1,1},b[2]={1,-1};
 for(int z=0;z<6;z++){
  t[0][0][z][0][0]=g;t[0][1][z][0][0]=cyc(P[z])==2?-g:g;
  t[1][0][z][0][0]=g*A0[z];t[1][1][z][0][0]=g*A1[z];
  for(int i=0;i<2;i++)for(int j=0;j<2;j++){
   int v=0;for(int k=0;k<3;k++)v+=E[P[z][k]][i]*E[k][j];
   t[0][2][z][i][j]=v*g;
   if(z<2){if(i==j)t[1][2][z][i][j]=(i==0?y:z==0?gy:-gy);}
   else t[1][2][z][i][j]=g*((z>=4?b:a)[i]*(z%2==1?b:a)[j]);
  }
 }
 for(int z=0;z<6;z++){
  Perm q=mul(P[2],mul(P[z],P[2]));
  int w=std::find(P.begin(),P.end(),q)-P.begin();
  for(int c=0;c<3;c++)for(int i=0;i<2;i++)for(int j=0;j<2;j++)t[2][c][z][i][j]=t[1][c][w][i][j];
 }
 auto pol=[&](int l,int a,int i,int j){D g;for(int z=0;z<6;z++)if(t[l][a][z][i][j]!=0)g[keys[z]]=t[l][a][z][i][j];return g;};
 std::map<std::tuple<int,int,int>,D> scalar;
 std::map<std::tuple<int,int,int>,DD> cache;
 std::vector<Z> factorial(n+1,1);for(int e=1;e<=n;e++)factorial[e]=factorial[e-1]*e;
 std::vector<V> output(nr,V(nt));
 int off=0; int lim=std::getenv("WHFAST_CACHE_LIMIT")?std::max(1,std::atoi(std::getenv("WHFAST_CACHE_LIMIT"))):1000;
 for(int qq=0;qq<ng;qq++){
  int l=read<int>(),c0=read<int>(),c1=read<int>(),k=read<int>(),r=read<int>(),nb=read<int>();
  int m=k-2*r, Dm=m+1; if(c0+c1+k!=n||m<0)throw std::runtime_error("groups");
  std::vector<std::vector<std::pair<int,Z>>> basis(nb);
  for(int a=0;a<nb;a++)for(int b=0;b<Dm;b++){Z x=read<Z>();if(x!=0)basis[a].push_back({b,x});}
  auto is=std::make_tuple(l,c0,c1);
  if(!scalar.count(is)){
   D acc{{0,1}};for(int i=0;i<c0;i++)acc=concat(acc,pol(l,0,0,0));for(int i=0;i<c1;i++)acc=concat(acc,pol(l,1,0,0));
   scalar.emplace(is,std::move(acc));
  }
  auto ic=std::make_tuple(l,k,r);
  if(!cache.count(ic)){
   if((int)cache.size()>=lim)cache.clear();
   if(std::getenv("WHFAST_PROGRESS"))std::cerr<<qq<<"/"<<ng<<" class "<<l<<" standard "<<k<<" r "<<r<<std::endl;
   D q[4]={pol(l,2,0,0),pol(l,2,0,1),pol(l,2,1,0),pol(l,2,1,1)};
   D H=concat(q[0],q[3]);add(H,concat(q[1],q[2]),-1);prune(H);for(auto& [j,z]:H)z*=2;
   D det{{0,1}};for(int j=0;j<r;j++)det=concat(det,H);
   std::array<std::vector<D>,4> pw;for(int j=0;j<4;j++){pw[j].push_back(D{{0,1}});for(int v=1;v<=m;v++)pw[j].push_back(concat(pw[j].back(),q[j]));}
   DD R(Dm,std::vector<D>(Dm));
   for(int i=0;i<Dm;i++)for(int j=0;j<Dm;j++){
    D acc;
    for(int a=std::max(0,i+j-m);a<=std::min(i,j);a++){
     const int exps[4]={m-i-j+a,j-a,i-a,a};
     Z d=1;D u{{0,1}};
     for(int b=0;b<4;b++){d*=factorial[exps[b]];if(exps[b])u=concat(u,pw[b][exps[b]]);}
     if(d==0)throw std::runtime_error("noninvertible multinomial denominator");
     add(acc,u,factorial[m]*pow(d,prime-2));
    }
    prune(acc);R[i][j]=concat(det,acc);
   }
   cache.emplace(ic,std::move(R));
  }
  const D& sc=scalar.at(is);const DD& comp=cache.at(ic);
  std::vector<std::vector<V>> C(Dm,std::vector<V>(Dm,V(nr)));
  for(int i=0;i<Dm;i++)for(int j=0;j<Dm;j++){
   for(auto &[z,f]:concat(sc,comp[i][j]))C[i][j][runs.at(z)]+=f;
  }
  for(int a=0;a<nb;a++)for(int b=a;b<nb;b++){
   for(const auto&[i,x]:basis[a])for(const auto&[j,y]:basis[b]){
    Z xy=(a==b?1:2)*x*y;
    for(int rr=0;rr<nr;rr++)if(C[i][j][rr]!=0)output[rr][off]+=C[i][j][rr]*xy;
   }
   off++;
  }
 }
 if(off!=nt)throw std::runtime_error("wrong size");
 for(auto& row:output){char first=1;for(auto& z:row){if(!first)std::cout<<' ';first=0;std::cout<<z;}std::cout<<'\n';}
}
