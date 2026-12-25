#include <array>
#include <algorithm>
#include <iostream>
#include <vector>
#include <cstdint>
#include <atomic>
#include <omp.h>
using namespace std;
constexpr int N=8, ALL=255, ALPHA=24, BETA=2, GAMMA=2;
struct Worker{
 int a[8]={},degree[8],coeff[9][9],best=-1000000,bestR=0,bestT=0,bestS=0,bestA[8];
 uint64_t leaves=0,paths=0,rows=0;
 vector<int> opts[8];
 Worker(const array<int,8>& ds){copy(ds.begin(),ds.end(),degree);for(int i=0;i<8;i++)for(int m=0;m<256;m++)if(!(m>>i&1)&&__builtin_popcount((unsigned)m)==degree[i])opts[i].push_back(m);}
 bool canonical(int i,int m){
  bool miss[1024]={};
  for(int j=i+1;j<8;j++){
   int sig=degree[j]*128;for(int k=0;k<i;k++)if(a[k]>>j&1)sig|=1<<k;
   if(m>>j&1){if(miss[sig])return false;}else miss[sig]=true;
  }
  return true;
 }
 void dfs(int visited,int i,int j6=8,int j7=8){
  if(visited==ALL){coeff[j6][j7]++;paths++;return;}
  int z=(i<6?a[i]:ALL)&~visited;
  while(z){int j=__builtin_ctz((unsigned)z);z&=z-1;
   dfs(visited|(1<<j),j,i==6?j:j6,i==7?j:j7);
  }
 }
 int recip(int a6,int a7){
  a[6]=a6;a[7]=a7;int r=0;
  for(int i=0;i<8;i++)for(int j=0;j<i;j++)r+=((a[i]>>j)&1)*((a[j]>>i)&1);
  return r;
 }
 int triangles(){int T=0;for(int i=0;i<8;i++)for(int j=0;j<8;j++)if(a[i]>>j&1){int z=a[j];while(z){int k=__builtin_ctz((unsigned)z);z&=z-1;T+=(a[k]>>i)&1;}}return T;}
 void last2(){
  leaves++;
  for(auto &row:coeff)for(int &v:row)v=0;
  for(int i=0;i<8;i++)dfs(1<<i,i);
  int fixed=0, to6=0,to7=0;
  for(int i=0;i<6;i++){
   for(int j=0;j<i;j++)fixed+=((a[i]>>j)&1)*((a[j]>>i)&1);
   to6|=((a[i]>>6)&1)<<i;to7|=((a[i]>>7)&1)<<i;
  }
  int fixedT=0;for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(a[i]>>j&1)for(int k=0;k<6;k++)fixedT+=((a[j]>>k)&1)*((a[k]>>i)&1);
  int t6[6]={};for(int j=0;j<6;j++)for(int k=0;k<6;k++)t6[j]+=((a[j]>>k)&1)*((a[k]>>6)&1);
  int cnt[8]={};int cross=0;
 for(int i=0;i<6;i++)for(int j=0;j<8;j++)if(a[i]>>j&1){cnt[j]++;cross+=degree[j];}
 int ip=0;for(int j=0;j<8;j++)ip+=cnt[j]*(cnt[j]-1);
 int constant=ALPHA*fixed+BETA*fixedT+GAMMA*(ip-2*cross);
  for(int m6:opts[6]){
   int co[9];for(int j=0;j<9;j++)co[j]=coeff[8][j];
   for(int m=m6;m;m&=m-1){int x=__builtin_ctz((unsigned)m);for(int j=0;j<9;j++)co[j]+=coeff[x][j];}
   int c=constant+ALPHA*__builtin_popcount((unsigned)(m6&to6))+co[8];
   for(int j=0;j<6;j++)if(m6>>j&1)c+=3*BETA*t6[j];
   for(int j=0;j<8;j++)if(m6>>j&1)c+=2*GAMMA*(cnt[j]-degree[j]);
   a[6]=m6;
   int top[7],ix[7]; fill(top,top+7,-1000000);fill(ix,ix+7,-1);
   for(int j=0;j<7;j++){
    int r=((to7>>j)&1)+(j==6&&((m6>>7)&1));
    int tr=0;for(int k=0;k<7;k++)tr+=((a[j]>>k)&1)*((a[k]>>7)&1);int v=co[j]+ALPHA*r+3*BETA*tr+2*GAMMA*(cnt[j]+((m6>>j)&1)-degree[j]);
    for(int k=0;k<degree[7];k++)if(v>top[k]){for(int l=degree[7]-1;l>k;l--){top[l]=top[l-1];ix[l]=ix[l-1];}top[k]=v;ix[k]=j;break;}
   }
   int ans=c;for(int k=0;k<degree[7];k++)ans+=top[k];
   if(ans>best){int m7=0;for(int k=0;k<degree[7];k++)m7|=1<<ix[k];best=ans;bestR=recip(m6,m7);bestT=triangles();int cross2=0,ip2=0;for(int j=0;j<8;j++){int in=0;for(int i=0;i<8;i++)in+=(a[i]>>j)&1;cross2+=in*degree[j];ip2+=in*(in-1);}bestS=ans-ALPHA*bestR-BETA*bestT-GAMMA*(ip2-2*cross2);copy(a,a+8,bestA);}
  }
 }
 bool prefix_min(int i){
 if(i<4)return true;
 for(int u=0;u<i;u++)for(int v=u+1;v<i;v++)if(degree[u]==degree[v]){
  int perm[8]={0,1,2,3,4,5,6,7};swap(perm[u],perm[v]);
  // perm[new_label] = old_label; normalize remaining labels by incoming signature descending inside degree class
  int sig[8]={};
  for(int j=i;j<8;j++)for(int k=0;k<i;k++)sig[j]=(sig[j]<<1)|((a[perm[k]]>>j)&1);
  for(int j=i;j<8;j++)for(int k=j+1;k<8;k++)if(degree[j]==degree[k]&&sig[perm[j]]<sig[perm[k]])swap(perm[j],perm[k]);
  for(int k=0;k<i;k++){
   int old=0,nw=0;for(int j=0;j<8;j++){old=(old<<1)|((a[k]>>j)&1);nw=(nw<<1)|((a[perm[k]]>>perm[j])&1);}
   if(nw>old)return false;if(nw<old)break;
  }
 }
 return true;
 }
 void walk(int i){rows++;if(!prefix_min(i))return;if(i==6){last2();return;}for(int m:opts[i])if(canonical(i,m)){a[i]=m;walk(i+1);}}
};
int main(int argc,char**argv){
 int cc[6]={};array<int,8> ds; int pos=0; for(int d=1;d<=5;d++) cc[d]=atoi(argv[d]); for(int d: {1,2,5,3,4})for(int j=0;j<cc[d];j++)ds[pos++]=d; if(pos!=8)return 2; Worker head(ds);vector<array<int,3>> seeds;
 for(int m:head.opts[0])if(head.canonical(0,m)){head.a[0]=m;for(int n:head.opts[1])if(head.canonical(1,n)){head.a[1]=n;for(int p:head.opts[2])if(head.canonical(2,p))seeds.push_back({m,n,p});}}
 cout<<"DEGREES "<<cc[1]<<" "<<cc[2]<<" "<<cc[3]<<" "<<cc[4]<<" "<<cc[5]<<" Seeds "<<seeds.size()<<endl;
 int global=-1000000,globalS=0,globalR=0,globalT=0;uint64_t total=0,paths=0,rows=0;int best[8]={};
 #pragma omp parallel for schedule(dynamic)
 for(int k=0;k<(int)seeds.size();k++){
  Worker w(ds);for(int i=0;i<3;i++)w.a[i]=seeds[k][i];w.walk(3);
  #pragma omp critical
  {total+=w.leaves;paths+=w.paths;rows+=w.rows;if(w.best>global){global=w.best;globalS=w.bestS;globalR=w.bestR;globalT=w.bestT;copy(w.bestA,w.bestA+8,best);cout<<"Current "<<global<<" S="<<globalS<<" R="<<globalR<<" seed "<<k<<" total prefix "<<total<<endl;}}
 }
 cout<<"MAX "<<cc[1]<<" "<<cc[2]<<" "<<cc[3]<<" "<<cc[4]<<" "<<cc[5]<<" "<<global<<" S "<<globalS<<" R "<<globalR<<" T "<<globalT<<" prefix "<<total<<" reached leaves "<<paths<<" recursive rows "<<rows<<" masks";for(int b:best)cout<<" "<<b;cout<<endl;
 return 0;
}

