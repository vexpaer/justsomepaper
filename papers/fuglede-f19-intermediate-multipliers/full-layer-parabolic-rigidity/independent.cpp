#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <iostream>
#include <vector>
using namespace std;
const int p=19;
int mod(int x){return (x%p+p)%p;}
int powm(int x,int n){int r=1;while(n){if(n&1)r=mod(r*x);x=mod(x*x);n>>=1;}return r;}
int main(){
  int checks=0, good=0, mx=0;
  vector<int> J(6);
  auto rec=[&](auto&& rec,int t,int s)->void{
    if(t<6){for(int j=s;j<=19-(6-t);j++){J[t]=j;rec(rec,t+1,j+1);}return;}
    int inv[6];
    for(int i=0;i<6;i++){int a=1;for(int j=0;j<6;j++)if(i!=j)a=mod(a*(J[i]-J[j]));inv[i]=powm(a,17);}
    int nr=0;for(int b=1;b<19;b++){int sum=0,m=0;for(int i=0;i<6;i++){int x=mod(b*inv[i]);sum+=x;m=max(m,x);}nr+=sum==19&&m<=6;}
    good+=nr>0;mx=max(mx,nr);checks++;
  };rec(rec,0,0);assert(checks==27132&&mx==1);cout<<"Subsets "<<checks<<", valid row subsets "<<good<<", max rows "<<mx<<"\n";
  for(int d=10;d<=12;d++){
    vector<int> c(d+1,-1);c[0]=c[1]=c[d-1]=0;c[d]=1;
    vector<int> unknown;for(int i=2;i<d-1;i++)if(i<14-d||i>18-d)unknown.push_back(i);
    int total=0,passed=0;
    auto solve=[&](auto&& solve,int t)->void{
      if(t<(int)unknown.size()){for(int x=0;x<19;x++){c[unknown[t]]=x;solve(solve,t+1);}return;}
      for(int e=18;e>=14;e--){int h=e-d, v=0;for(int i=0;i<=d;i++){int j=e-i;if(j<0||j>d||i==d||j==d)continue;assert(c[i]>=0&&c[j]>=0);v=mod(v+c[i]*c[j]);}c[h]=mod(-10*v);}
      total++;int vals[19];for(int y=0;y<19;y++){int v=0;for(int i=d;i>=0;i--)v=mod(v*y+c[i]);vals[y]=v;}
      for(int a=1;a<=6;a++)for(int b=0;b<=6-a;b++){int sum=0;for(int y=0;y<19;y++)sum=mod(sum+powm(vals[y],a)*powm(y,b));if(sum)return;}
      passed++;assert(d==10);for(int i=0;i<d;i++)assert(c[i]==0);
      int cap=0;for(int m=0;m<19;m++){int ct[19]={};for(int y=0;y<19;y++)cap=max(cap,++ct[mod(vals[y]-m*y)]);}assert(cap==10);
    };solve(solve,0);cout<<"Degree "<<d<<", normal forms "<<total<<", passed "<<passed<<"\n";assert(total==pow(19,d-8));
  }
}
