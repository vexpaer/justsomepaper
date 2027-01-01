#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;using U=__uint128_t;
#ifndef PRIME
#define PRIME 1000003
#endif
constexpr int P=PRIME;
int b,h,C,m,n,target;int rrow[128][48],basis[48][48];bool used[48];int ranknow;U req[128],up[128],vmask[7];vector<pair<int,int>> edges;int ei[7][7];
uint64_t nodes=0,graphs=0,cert=0,fails=0,rankops=0,direct_checks=0;
int pop(U x){return popcount((uint64_t)x)+popcount((uint64_t)(x>>64));}
int ctz(U x){return (uint64_t)x?countr_zero((uint64_t)x):64+countr_zero((uint64_t)(x>>64));}
int pw(int a,int e){int64_t v=1;for(;e;e>>=1,a=int(int64_t(a)*a%P))if(e&1)v=v*a%P;return int(v);}
int sub(int a,int b,int c){int x=int((a-int64_t(b)*c)%P);return x<0?x+P:x;}
int add(int f){rankops++;int v[48];copy(rrow[f],rrow[f]+target,v);for(int j=0;j<target;j++)if(v[j]){if(used[j]){int x=v[j];for(int l=j;l<target;l++)v[l]=sub(v[l],x,basis[j][l]);}else{int inv=pw(v[j],P-2);for(int l=j;l<target;l++)basis[j][l]=int(int64_t(v[l])*inv%P);used[j]=true;ranknow++;return j;}}return -1;}
void rem(int j){if(j>=0){used[j]=false;ranknow--;}}
int direct_rank(U have){
 vector<vector<int>> M;
 for(int f=(1<<n)-1;f>=0;--f)if((have>>f)&1)M.emplace_back(rrow[f],rrow[f]+target);
 int r=0;
 for(int j=target-1;j>=0&&r<(int)M.size();--j){
  int k=r;while(k<(int)M.size()&&!M[k][j])++k;if(k==(int)M.size())continue;
  swap(M[r],M[k]);int inv=pw(M[r][j],P-2);
  for(int l=0;l<=j;l++)M[r][l]=int(int64_t(M[r][l])*inv%P);
  for(k=r+1;k<(int)M.size();k++)if(M[k][j]){int q=M[k][j];for(int l=0;l<=j;l++)M[k][l]=sub(M[k][l],q,M[r][l]);}
  ++r;
 }
 return r;
}
void dfs(U have,U avail,int count){++nodes;int want=m-count;if(want<0||pop(avail)<want)return;if(ranknow>=target){++cert;if(cert%4093==1){++direct_checks;if(direct_rank(have)!=ranknow){cerr<<"DIRECT CHECK FAILED"<<endl;abort();}}return;}if(count==m){if(ranknow==target)++cert;else{++fails;if(fails<=5)cout<<"FAIL "<<(uint64_t)have<<" "<<(uint64_t)(have>>64)<<" rank="<<ranknow<<endl;}return;}int f=ctz(avail);U bit=U(1)<<f;if((have&req[f])==req[f]){int p=add(f);dfs(have|bit,avail&~bit,count+1);rem(p);}dfs(have,avail&~up[f],count);}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 b=atoi(argv[1]);h=atoi(argv[2]);C=12*8+4+4;target=128-C;m=128-h;if(b<1||b>7||h<1||h>C||target>48)return 2;
 // full 128 rows, fifteen samples; omit base derivatives at h prescribed points
 vector<vector<int>> Mt(C,vector<int>(128));uint64_t seed=20270101;int col=0;
 for(int k=0;k<16;k++){int x[7];for(int j=0;j<7;j++){seed=seed*6364136223846793005ULL+1;x[j]=1+(seed>>32)%(P-1);}for(int f=0;f<128;f++){int w=1;for(int j=0;j<7;j++)if(f>>j&1)w=int(int64_t(w)*x[j]%P);int c=col;Mt[c++][f]=w;for(int j=0;j<7;j++)if(k<12||(k<14&&j>=b)) Mt[c++][f]=(f>>j&1)?w:0;}col+=1+(k<12?7:(k<14?7-b:0));}
 if(col!=C)return 3;
 auto original=Mt;vector<int> piv,free;int r=0;
 for(int j=0;j<128;j++){int k=r;while(k<C&&!Mt[k][j])++k;if(k==C){free.push_back(j);continue;}swap(Mt[r],Mt[k]);int iv=pw(Mt[r][j],P-2);for(int l=j;l<128;l++)Mt[r][l]=int(int64_t(Mt[r][l])*iv%P);for(k=0;k<C;k++)if(k!=r&&Mt[k][j]){int z=Mt[k][j];for(int l=j;l<128;l++)Mt[k][l]=sub(Mt[k][l],z,Mt[r][l]);}piv.push_back(j);++r;}
 if(r!=C||int(free.size())!=target){cerr<<"FULL CHART RANK "<<r<<" != "<<C<<endl;return 4;}
 int left[128][48]={};for(int j=0;j<target;j++){left[free[j]][j]=1;for(int i=0;i<C;i++)left[piv[i]][j]=Mt[i][free[j]]?P-Mt[i][free[j]]:0;}
 for(int c=0;c<C;c++)for(int z=0;z<target;z++){int64_t sum=0;for(int f=0;f<128;f++)sum=(sum+int64_t(original[c][f])*left[f][z])%P;if(sum){cerr<<"NULLSPACE ERROR"<<endl;return 5;}}
 // every dual missing downset of size target, group preserving base/extra colors
 for(int bb=0;bb<=b;bb++)for(int ee=0;ee<=7-b;ee++){n=bb+ee;if(n==0||m>1<<n||m<n+1)continue;
 vector<int> active;for(int j=0;j<bb;j++)active.push_back(j);for(int j=0;j<ee;j++)active.push_back(b+j);
 edges.clear();std::fill(req,req+128,U(0));std::fill(up,up+128,U(0));
 for(int f=0;f<(1<<n);f++){int ff=0;for(int j=0;j<n;j++)if(f>>j&1){ff|=1<<active[j];req[f]|=U(1)<<(f^(1<<j));}copy(left[127^ff],left[127^ff]+target,rrow[f]);for(int g=0;g<(1<<n);g++)if((f&g)==f)up[f]|=U(1)<<g;}
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ei[i][j]=ei[j][i]=edges.size();edges.push_back({i,j});}
 vector<vector<int>> pm;vector<int> p(n);iota(p.begin(),p.end(),0);do{do{vector<int> es;for(auto [i,j]:edges)es.push_back(ei[p[i]][p[j]]);pm.push_back(es);}while(next_permutation(p.begin()+bb,p.end()));}while(next_permutation(p.begin(),p.begin()+bb));
 int NE=edges.size();vector<bool> covered(1<<NE);
 for(int g=0;g<(1<<NE);g++)if(!covered[g]){for(auto&pe:pm){int a=g,hg=0;while(a){int e=countr_zero((unsigned)a);a&=a-1;hg|=1<<pe[e];}covered[hg]=true;}int count=1+n+popcount((unsigned)g);if(count>m)continue;
 U have=1,avail=0;for(int j=0;j<n;j++)have|=U(1)<<(1<<j);for(int e=0;e<NE;e++)if(g>>e&1){auto [i,j]=edges[e];have|=U(1)<<((1<<i)|(1<<j));}for(int f=0;f<(1<<n);f++)if(popcount((unsigned)f)>=3){bool ok=true;for(int e=0;e<NE;e++)if(!(g>>e&1)){auto [i,j]=edges[e];if((f>>i&1)&&(f>>j&1)){ok=false;break;}}if(ok)avail|=U(1)<<f;}
 if(count+pop(avail)<m)continue;
 ++graphs;fill(used,used+target,false);ranknow=0;U x=have;while(x){int f=ctz(x);x&=x-1;add(f);}dfs(have,avail,count);
 }
 }
 cout<<"b="<<b<<" h="<<h<<" C="<<C<<" deletion="<<m<<" prime="<<P<<" graphs="<<graphs<<" nodes="<<nodes<<" cert="<<cert<<" fails="<<fails<<" rankops="<<rankops<<" direct_checks="<<direct_checks<<endl;return fails?1:0;
}

