#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <random>
#include <vector>
using namespace std;
using V=pair<int,int>;
static uint64_t calls=0;
struct Game {
 vector<int> t; vector<map<int,V>> sym; vector<map<int,int>> val;
 explicit Game(vector<int> v):t(v),sym(1u<<v.size()),val(1u<<v.size()) {}
 V s(unsigned S,int q,int r){
   if(!S)return {-q,-r};
   auto &memo=sym[S]; auto z=memo.find(r); if(z!=memo.end())return z->second;
   V best={-2,0};
   for(unsigned i=0;i<t.size();i++)if(S>>i&1){
     int x=t[i]; bool flip=(q==0||x>=r);
     auto w=s(S^(1u<<i),1-q,flip?x-r:r-x);
     if(flip)w={-w.first,-w.second};
     best=max(best,w);
   }
   ++calls;return memo[r]=best;
 }
 int p(unsigned S,int d,int a){
   if(!S)return -d;
   auto &memo=val[S]; auto z=memo.find(d);if(z!=memo.end())return z->second;
   int best=-1000000000;
   for(unsigned i=0;i<t.size();i++)if(S>>i&1){
      int x=a+t[i];bool flip=x>=d;
      int w=p(S^(1u<<i),flip?x-d:d-x,a);
      best=max(best,flip?-w:w);
   }
   ++calls; return memo[d]=best;
 }
};
int main(){
 for(int n:{4,5,6,7,8,9,10,11,12,13,14,15,16}){
   vector<int> t(n);for(int i=0;i<n;i++)t[i]=i;Game g(t);
   auto x=g.s((1u<<n)-1,0,0);cout<<"L "<<n<<" slope "<<x.first<<" value "<<x.second<<" calls "<<calls<<endl;
 }
 mt19937 gen(2601225);
 for(int test=0;test<1200;test++){
   int n=1+gen()%10,d=gen()%15; vector<int> t;
   while((int)t.size()<n){int x=gen()%40;if(find(t.begin(),t.end(),x)==t.end())t.push_back(x);}
   sort(t.begin(),t.end()); int j=(n-1)/2, A=d;
   for(int i=0;i<j;i++)A+=t[n-1-i];
   for(int i=0;i<=j;i++)A-=t[i];
   A=max(A,1); Game g(t);
   V v=g.s((1u<<n)-1,0,d);
   assert(abs(v.first)==n%2);
   for(int off:{0,1,11,99}){for(auto &m:g.val)m.clear();int a=A+off;int y=g.p((1u<<n)-1,d,a);assert(y==v.first*a+v.second);}
 }
 cout<<"4800 exact comparisons passed; total recursive states "<<calls<<endl;
}
