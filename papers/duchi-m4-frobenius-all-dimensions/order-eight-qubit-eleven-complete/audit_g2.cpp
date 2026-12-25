// Independently compare last-two-row optimum with subset-DP for every completion.
#define main mixed_original_main
#include "mixed5g2.cpp"
#undef main
#include <random>
#include <cassert>
int dpcount(const int a[8]){
 int dp[256][8]={};for(int i=0;i<8;i++)dp[1<<i][i]=1;
 for(int s=1;s<256;s++)for(int i=0;i<8;i++)if(dp[s][i]){
  int z=a[i]&~s;while(z){int j=__builtin_ctz((unsigned)z);z&=z-1;dp[s|1<<j][j]+=dp[s][i];}}
 int t=0;for(int i=0;i<8;i++)t+=dp[255][i];return t;
}
int main(){
 mt19937 rng(918);long long checks=0;int cases=0;
 for(int a=0;a<=8;a++)for(int b=0;b<=8-a;b++)for(int c=0;c<=8-a-b;c++)for(int d=0;d<=8-a-b-c;d++){
  int cc[6]={0,a,b,c,d,8-a-b-c-d}; array<int,8> ds; int pos=0;for(int z:{1,2,5,3,4})for(int j=0;j<cc[z];j++)ds[pos++]=z; Worker w(ds);
  for(int run=0;run<3;run++){
   for(int i=0;i<6;i++)w.a[i]=w.opts[i][rng()%w.opts[i].size()];
   w.best=-1000000;w.last2();int best=-1000000;
   for(int a6:w.opts[6])for(int a7:w.opts[7]){
    int R=w.recip(a6,a7),S=dpcount(w.a),T=0;for(int i=0;i<8;i++)for(int j=0;j<8;j++)for(int k=0;k<8;k++)T+=((w.a[i]>>j)&1)*((w.a[j]>>k)&1)*((w.a[k]>>i)&1);int ip=0,cross=0;for(int j=0;j<8;j++){int d=0;for(int i=0;i<8;i++)d+=(w.a[i]>>j)&1;ip+=d*(d-1);cross+=d*w.degree[j];}best=max(best,S+ALPHA*R+BETA*T+GAMMA*(ip-2*cross));
    int c=0;
    for(int j=0;j<9;j++)if(j==8||(a6>>j&1))
     for(int l=0;l<9;l++)if(l==8||(a7>>l&1))c+=w.coeff[j][l];
    assert(c==S);checks++;
   }
   assert(best==w.best);cases++;
  }
 }
 cout<<cases<<" prefix cases, "<<checks<<" independent direct-DP completion checks PASS\n";
}

