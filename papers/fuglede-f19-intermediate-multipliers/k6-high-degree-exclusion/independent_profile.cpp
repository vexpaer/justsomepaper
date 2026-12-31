#include <bits/stdc++.h>
using namespace std;
int pw(int x,int j){int r=1;for(int i=0;i<j;i++)r=r*x%19;return r;}
int main(){
 unsigned long long n=0;
 for(int j=1;j<=6;j++){
  set<int> rep,weights;
  for(int a=1;a<19;a++){int m=19;for(int v=1;v<19;v++)m=min(m,a*pw(v,j)%19);rep.insert(m);}
  int co[7]={},pot[7][19];for(int k=0;k<=6;k++)for(int x=0;x<19;x++)pot[k][x]=pw(x,k);
  for(int a:rep){
   co[j]=a;co[j-1]=0;
   function<void(int)> dfs=[&](int k){
    if(k>=0){for(co[k]=0;co[k]<19;co[k]++)dfs(k-1);return;}
    int s=0,ss=0,z=0;
    for(int x=0;x<19;x++){
      int y=0;for(int i=0;i<=j;i++)y+=co[i]*pot[i][x];y%=19;
      s+=y;ss+=y*y;z+=y==0;
    }
    n++;int r=114-s;if(r<0||r%19||r/19>z)return;
    int e=ss+361*(r/19)-684;assert(e>=0&&e%38==0);
    weights.insert(e/38);
   };
   if(j==1){for(co[0]=0;co[0]<19;co[0]++)dfs(-1);}
   else dfs(j-2);
  }
  cout<<"grade "<<j<<":";for(int x:weights)cout<<" "<<x;cout<<"\n";
 }
 cout<<"PASS "<<n<<" centered profile choices\n";
}
