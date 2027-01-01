#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=__uint128_t;
#ifndef PRIME
#define PRIME 1000003
#endif
#ifndef SEED
#define SEED 20270101
#endif
#ifndef KJET
#define KJET 4
#endif
constexpr int P=PRIME,K=KJET;
int n,m,target,md,C;
vector<pair<int,int>> edges;int ei[7][7];U req[128],up[128],vmask[7];
int rr[128][64],basis[64][64];bool used[64];int ranknow=0;
uint64_t graphs=0,feasgraphs=0,nodes=0,cert=0,leaves=0,fails=0,rankops=0;
int pop(U u){return popcount((uint64_t)u)+popcount((uint64_t)(u>>64));}
int ctz(U u){return (uint64_t)u?countr_zero((uint64_t)u):64+countr_zero((uint64_t)(u>>64));}
int powmod(int a,int b){int64_t v=1;for(;b;b>>=1,a=int(int64_t(a)*a%P))if(b&1)v=v*a%P;return int(v);}
int add(int f){rankops++;int v[64];for(int j=0;j<C;j++)v[j]=rr[f][j];
 for(int j=0;j<C;j++)if(v[j]){
  if(used[j]){int x=v[j];for(int l=j;l<C;l++){v[l]=int((v[l]-int64_t(x)*basis[j][l])%P);if(v[l]<0)v[l]+=P;}}
  else{int inv=powmod(v[j],P-2);for(int l=j;l<C;l++)basis[j][l]=int(int64_t(v[l])*inv%P);used[j]=true;ranknow++;return j;}
 }return -1;}
void rem(int j){if(j>=0){used[j]=false;ranknow--;}}
uint64_t direct_checks=0;
int direct_rank(U have){
 vector<vector<int>> M;
 for(int f=(1<<n)-1; f>=0; --f) if((have>>f)&1){vector<int> row(C);for(int j=0;j<C;j++)row[j]=rr[f][j];M.push_back(row);}
 int r=0;
 for(int j=C-1;j>=0 && r<(int)M.size();--j){
  int k=r;while(k<(int)M.size()&&!M[k][j])++k;if(k==(int)M.size())continue;
  swap(M[r],M[k]);int inv=powmod(M[r][j],P-2);
  for(int l=0;l<=j;++l)M[r][l]=int(int64_t(M[r][l])*inv%P);
  for(k=r+1;k<(int)M.size();++k)if(M[k][j]){int q=M[k][j];for(int l=0;l<=j;++l){M[k][l]=int((M[k][l]-int64_t(q)*M[r][l])%P);if(M[k][l]<0)M[k][l]+=P;}}
  ++r;
 }
 return r;
}
void dfs(U have,U avail,int count){
 nodes++;int want=m-count;if(want<0||pop(avail)<want)return;
 for(int j=0;j<n;j++)if(pop(have&vmask[j])+min(want,pop(avail&vmask[j]))<md)return;
 if(ranknow>=target){cert++;if(cert%4093==1){++direct_checks;if(direct_rank(have)!=ranknow){cerr<<"DIRECT RANK MISMATCH"<<endl;abort();}}return;}
 if(want==0){leaves++;fails++;cout<<"FAIL "<<(uint64_t)have<<" "<<(uint64_t)(have>>64)<<" rank="<<ranknow<<endl;return;}
 // all avail faces topologically sorted numeric supports
 int f=ctz(avail);U bit=U(1)<<f;
 if((have&req[f])==req[f]){int p=add(f);dfs(have|bit,avail&~bit,count+1);rem(p);}
 dfs(have,avail&~up[f],count);
}
int main(int argc,char**argv){
 n=atoi(argv[1]);m=atoi(argv[2]);target=atoi(argv[3]);md=atoi(argv[4]);C=K*(n+1);if(n<1||n>7||C>64||target>C)return 2;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ei[i][j]=ei[j][i]=edges.size();edges.push_back({i,j});}
 vector<vector<int>> pm;vector<int> p(n);for(int i=0;i<n;i++)p[i]=i;do{vector<int> e;for(auto [i,j]:edges)e.push_back(ei[p[i]][p[j]]);pm.push_back(e);}while(next_permutation(p.begin(),p.end()));
 int NE=edges.size();vector<bool> covered(1<<NE);
 for(int f=0;f<(1<<n);f++){
  req[f]=0;for(int j=0;j<n;j++)if(f>>j&1){req[f]|=U(1)<<(f^(1<<j));vmask[j]|=U(1)<<f;}
  for(int g=0;g<(1<<n);g++)if((f&g)==f)up[f]|=U(1)<<g;
 }
 uint64_t seed=SEED;
 for(int k=0;k<K;k++){int x[7];for(int j=0;j<n;j++){seed=seed*6364136223846793005ULL+1;x[j]=1+(seed>>32)%(P-1);}for(int f=0;f<(1<<n);f++){int w=1;for(int j=0;j<n;j++)if(f>>j&1)w=int(int64_t(w)*x[j]%P);rr[f][k*(n+1)]=w;for(int j=0;j<n;j++)rr[f][k*(n+1)+1+j]=(f>>j&1)?w:0;}}
 for(int g=0;g<(1<<NE);g++)if(!covered[g]){
  graphs++;
  for(auto &pe:pm){int a=g,h=0;while(a){int e=countr_zero((unsigned)a);a&=a-1;h|=1<<pe[e];}covered[h]=true;}
  int count=1+n+popcount((unsigned)g);if(count>m)continue;
  U have=1,avail=0;for(int j=0;j<n;j++)have|=U(1)<<(1<<j);
  for(int e=0;e<NE;e++)if(g>>e&1){auto [i,j]=edges[e];have|=U(1)<<((1<<i)|(1<<j));}
  for(int f=0;f<(1<<n);f++)if(popcount((unsigned)f)>=3){
   bool ok=true;for(int e=0;e<NE;e++)if(!(g>>e&1)){auto [i,j]=edges[e];if((f>>i&1)&&(f>>j&1)){ok=false;break;}}
   if(ok)avail|=U(1)<<f;
  }
  if(count+pop(avail)<m)continue;
  bool ok=true;for(int j=0;j<n;j++)if(pop((have|avail)&vmask[j])<md)ok=false;if(!ok)continue;
  feasgraphs++;fill(used,used+C,false);ranknow=0;U h=have;while(h){int f=ctz(h);h&=h-1;add(f);}dfs(have,avail,count);
 }
 cout<<"n="<<n<<" m="<<m<<" target="<<target<<" md="<<md<<" prime="<<P<<" graphs="<<graphs<<" feasible="<<feasgraphs<<" nodes="<<nodes<<" cert="<<cert<<" leaves="<<leaves<<" fails="<<fails<<" rankops="<<rankops<<" direct_checks="<<direct_checks<<endl;
}

