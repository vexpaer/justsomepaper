#include <gmpxx.h>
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
using Z=mpz_class; using V=std::vector<Z>; using D=std::unordered_map<int,Z>;
using DD=std::vector<std::vector<D>>;
using Perm=std::array<int,3>;
const std::vector<Perm> P={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
int cyc(const Perm&p){if(p==P[0])return 3;return p[p[0]]==0&&p[p[1]]==1?2:1;}
Perm mul(const Perm&p,const Perm&q){return {p[q[0]],p[q[1]],p[q[2]]};}
void prune(D& d){for(auto it=d.begin();it!=d.end();){if(it->second==0)it=d.erase(it);else ++it;}}
void add(D& a,const D& b,const Z& s){if(s!=0)for(auto&[i,j]:b)mpz_addmul(a[i].get_mpz_t(),j.get_mpz_t(),s.get_mpz_t());}
D concat(const D& a,const D& b){
 D out;if(a.empty()||b.empty())return out;
 if(a.size()<=10000 && b.size()<=10000)out.reserve(std::min((size_t)25000,a.size()*b.size()));
 for(const auto& [i,j]:a)for(const auto& [k,l]:b)mpz_addmul(out[i+k].get_mpz_t(),j.get_mpz_t(),l.get_mpz_t());
 prune(out);return out;
}
Z pow(const Z&x, unsigned e){Z t;mpz_pow_ui(t.get_mpz_t(),x.get_mpz_t(),e);return t;}
template<class T> T read(){T x;if(!(std::cin>>x))throw std::runtime_error("failed input");return x;}
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 int n=read<int>(),nt=read<int>(),nr=read<int>(),ns=read<int>(),ng=read<int>();
 Z numerator=read<Z>(), denominator=read<Z>();
 int keys[6]={1,0,0,0,0,0};for(int i=1;i<6;i++)keys[i]=keys[i-1]*(n+1);
 std::unordered_map<int,int> runs;
 for(int i=0;i<ns;i++){int a=read<int>(),b=read<int>();runs.emplace(a,b);}
 std::map<int,std::vector<std::pair<int,int>>> lift;
 if(std::getenv("WH_LIFT"))for(int i=0;i<ns;i++){int key=read<int>(),k=read<int>();for(int j=0;j<k;j++){int a=read<int>(),b=read<int>();lift[key].push_back({a,b});}}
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

 int off=0; int lim=std::getenv("WHFAST_CACHE_LIMIT")?std::max(1,std::atoi(std::getenv("WHFAST_CACHE_LIMIT"))):1000;
 for(int qq=0;qq<ng;qq++){
  int l=read<int>(),c0=read<int>(),c1=read<int>(),k=read<int>(),r=read<int>(),nb=read<int>();
  bool lifted=l==3;if(lifted)l=1;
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
     Z w;mpz_divexact(w.get_mpz_t(),factorial[m].get_mpz_t(),d.get_mpz_t());add(acc,u,w);
    }
    prune(acc);R[i][j]=concat(det,acc);
   }
   cache.emplace(ic,std::move(R));
  }
  const D& sc=scalar.at(is);const DD& comp=cache.at(ic);
  std::vector<std::vector<V>> C(Dm,std::vector<V>(Dm,V(nr)));
  for(int i=0;i<Dm;i++)for(int j=0;j<Dm;j++){
   for(auto &[z,f]:concat(sc,comp[i][j])){
     if(!lifted)C[i][j][runs.at(z)]+=f;
     else for(auto &[row,weight]:lift.at(z))C[i][j][row]+=weight*f;
   }
  }
  int goff=0, gnt=nb*(nb+1)/2; std::vector<V> output(nr,V(gnt));
  for(int a=0;a<nb;a++)for(int b=a;b<nb;b++){
   for(const auto&[i,x]:basis[a])for(const auto&[j,y]:basis[b]){
    Z xy=(a==b?1:2)*x*y;
    for(int rr=0;rr<nr;rr++)if(C[i][j][rr]!=0)mpz_addmul(output[rr][goff].get_mpz_t(),C[i][j][rr].get_mpz_t(),xy.get_mpz_t());
   }
   off++; goff++;
  }
  std::cout<<qq<<' '<<nr<<' '<<gnt<<'\n';
  for(auto& row:output){char first=1;for(auto& z:row){if(!first)std::cout<<' ';first=0;std::cout<<z;}std::cout<<'\n';}
  std::cout.flush();
 }
 if(off!=nt)throw std::runtime_error("wrong size");
}
