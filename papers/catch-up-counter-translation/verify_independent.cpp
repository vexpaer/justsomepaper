// Independent absolute-score, fixed-P1-payoff minimax; no deficit/slope recurrence.
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
long long count_states=0;
int play(const vector<int>& A,int d0) {
  unsigned U=(1u<<A.size())-1;
  vector<int> sums(U+1);
  vector<map<pair<int,int>,int>> memo(U+1);
  for(unsigned m=1;m<=U;m++){unsigned j=__builtin_ctz(m);sums[m]=sums[m^(1u<<j)]+A[j];}
  auto rec=[&](auto&& self,unsigned m,int p1,int turn)->int {
    int p2=d0+sums[U]-sums[m]-p1;
    if(m==0)return p1-p2;
    if(turn==0 && p1+sums[m]<p2)return p1+sums[m]-p2;
    if(turn==1 && p2+sums[m]<p1)return p1-p2-sums[m];
    auto key=make_pair(p1,turn);
    auto it=memo[m].find(key);if(it!=memo[m].end())return it->second;
    int opt=(turn==0?-1000000000:1000000000);
    for(unsigned j=0;j<A.size();j++)if((m>>j)&1u){
      int v;
      if(turn==0){v=self(self,m^(1u<<j),p1+A[j],p1+A[j]>=p2?1:0);opt=max(opt,v);}
      else {v=self(self,m^(1u<<j),p1,p2+A[j]>=p1?0:1);opt=min(opt,v);}
    }
    ++count_states;return memo[m][key]=opt;
  };
  return rec(rec,U,0,0);
}
int main(){
 int slopes[]={0,1,0,1,0,1,0,1,0,1,0,1,0};
 int intercepts[]={0,-2,1,-5,0,-6,1,-9,0,-10,1,-13,0};
 for(int n=4;n<=16;n++){
   int m=n/2, a0=m*(n%2?m:m-1);
   for(int a:{a0,a0+1}){
     vector<int>A(n);iota(A.begin(),A.end(),a);
     int v=play(A,0);assert(v==slopes[n-4]*a+intercepts[n-4]);
     cout<<n<<' '<<a<<' '<<v<<' '<<count_states<<endl;
   }
 }
 cout<<"26 full-score checks passed; "<<count_states<<" distinct states visited"<<endl;
}
