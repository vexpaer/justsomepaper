#include <array>
#include <algorithm>
#include <iostream>
#include <vector>
#include <cstdint>
#include <atomic>
#include <omp.h>
using namespace std;
constexpr int N=8, ALL=255, ALPHA=12;
struct Worker{
 int a[8]={},coeff[9][9],best=0,bestR=0,bestS=0,bestA[8];
 uint64_t leaves=0,paths=0,rows=0;
 vector<int> opts[8];
 Worker(){for(int i=0;i<8;i++)for(int m=0;m<256;m++)if(!(m>>i&1)&&__builtin_popcount((unsigned)m)==3)opts[i].push_back(m);}
 bool canonical(int i,int m){
  bool miss[256]={};
  for(int j=i+1;j<8;j++){
   int sig=0;for(int k=0;k<i;k++)if(a[k]>>j&1)sig|=1<<k;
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
 void last2(){
  leaves++;
  for(auto &row:coeff)for(int &v:row)v=0;
  for(int i=0;i<8;i++)dfs(1<<i,i);
  int fixed=0, to6=0,to7=0;
  for(int i=0;i<6;i++){
   for(int j=0;j<i;j++)fixed+=((a[i]>>j)&1)*((a[j]>>i)&1);
   to6|=((a[i]>>6)&1)<<i;to7|=((a[i]>>7)&1)<<i;
  }
  int constant=ALPHA*fixed;
  for(int m6:opts[6]){
   int x=__builtin_ctz((unsigned)m6),m=m6&(m6-1),y=__builtin_ctz((unsigned)m),z=__builtin_ctz((unsigned)(m&(m-1)));
   int c=constant+ALPHA*__builtin_popcount((unsigned)(m6&to6))+coeff[8][8]+coeff[x][8]+coeff[y][8]+coeff[z][8];
   int top[3]={-1,-1,-1},ix[3]={-1,-1,-1};
   for(int j=0;j<7;j++){
    int r=((to7>>j)&1)+(j==6&&((m6>>7)&1));
    int v=coeff[8][j]+coeff[x][j]+coeff[y][j]+coeff[z][j]+ALPHA*r;
    for(int k=0;k<3;k++)if(v>top[k]){for(int l=2;l>k;l--){top[l]=top[l-1];ix[l]=ix[l-1];}top[k]=v;ix[k]=j;break;}
   }
   int ans=c+top[0]+top[1]+top[2];
   if(ans>best){int m7=(1<<ix[0])|(1<<ix[1])|(1<<ix[2]);best=ans;bestR=recip(m6,m7);bestS=ans-ALPHA*bestR;copy(a,a+8,bestA);}
  }
 }
 void walk(int i){rows++;if(i==6){last2();return;}for(int m:opts[i])if(canonical(i,m)){a[i]=m;walk(i+1);}}
};
int main(){
 Worker head;vector<array<int,3>> seeds;
 for(int m:head.opts[0])if(head.canonical(0,m)){head.a[0]=m;for(int n:head.opts[1])if(head.canonical(1,n)){head.a[1]=n;for(int p:head.opts[2])if(head.canonical(2,p))seeds.push_back({m,n,p});}}
 cout<<"Seeds "<<seeds.size()<<endl;
 int global=0,globalS=0,globalR=0;uint64_t total=0,paths=0,rows=0;int best[8]={};
 #pragma omp parallel for schedule(dynamic)
 for(int k=0;k<(int)seeds.size();k++){
  Worker w;for(int i=0;i<3;i++)w.a[i]=seeds[k][i];w.walk(3);
  #pragma omp critical
  {total+=w.leaves;paths+=w.paths;rows+=w.rows;if(w.best>global){global=w.best;globalS=w.bestS;globalR=w.bestR;copy(w.bestA,w.bestA+8,best);cout<<"Current "<<global<<" S="<<globalS<<" R="<<globalR<<" seed "<<k<<" total prefix "<<total<<endl;}}
 }
 cout<<"MAX "<<global<<" S "<<globalS<<" R "<<globalR<<" prefix "<<total<<" reached leaves "<<paths<<" recursive rows "<<rows<<" masks";for(int b:best)cout<<" "<<b;cout<<endl;
 if(global!=368||total!=1944735||paths!=974306944){cerr<<"unexpected certificate outcome"<<endl;return 1;}return 0;
}
