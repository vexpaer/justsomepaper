// Independently check optimized two-row completion by direct subset dynamic programming.
#define main archived_main
#include "directed_bound.cpp"
#undef main
#include <random>
#include <cassert>
int dpcount(const int a[8]) {
 int dp[256][8]={};
 for(int i=0;i<8;i++)dp[1<<i][i]=1;
 for(int s=1;s<256;s++)for(int i=0;i<8;i++)if(dp[s][i]){
  int z=a[i]&~s;
  while(z){int j=__builtin_ctz((unsigned)z);z&=z-1;dp[s|1<<j][j]+=dp[s][i];}
 }
 int total=0;for(int i=0;i<8;i++)total+=dp[255][i];return total;
}
int main(){
 mt19937 rng(17808);uint64_t cnt=0;
 Worker w;
 for(int k=0;k<300;k++){
  for(int i=0;i<6;i++)w.a[i]=w.opts[i][rng()%35];
  w.best=0;w.last2();
  int best=0;
  for(int a6:w.opts[6])for(int a7:w.opts[7]){
   int R=w.recip(a6,a7),S=dpcount(w.a);best=max(best,S+ALPHA*R);
   int c=0;
   for(int j=0;j<9;j++)if(j==8||(a6>>j&1))
    for(int l=0;l<9;l++)if(l==8||(a7>>l&1))c+=w.coeff[j][l];
   assert(c==S);cnt++;
  }
  assert(w.best==best);
 }
 int a[8]={14,13,56,52,224,208,131,67};int R=0;for(int i=0;i<8;i++)for(int j=0;j<i;j++)R+=((a[i]>>j)&1)*((a[j]>>i)&1);
 assert(dpcount(a)==320&&R==4);
 cout<<"Independent direct DP checks "<<cnt<<" over 300 prefixes; extremizer S=320 R=4 PASS\n";
}
