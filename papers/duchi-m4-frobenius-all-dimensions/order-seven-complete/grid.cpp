#include <bits/stdc++.h>
using namespace std;using V=array<int,6>;using LL=long long;
int main(int argc,char**argv){
 assert(argc==2); int N=atoi(argv[1]),np,nr;cin>>np>>nr; assert(N==12 && np==3410 && nr==192);vector<V> reps(nr),pts(np);for(auto &p:reps)for(int &a:p)cin>>a;for(auto &p:pts)for(int &a:p)cin>>a;
 vector<pair<int,int>> es;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)es.emplace_back(i,j);
 vector<array<int,3>> terms;for(int i=0;i<6;i++)for(int j=0;j<6;j++)for(int k=0;k<6;k++)if(i!=j&&j!=k&&i!=k){int d[4]={};for(int z:{i,j,k}){d[es[z].first]++;d[es[z].second]++;}sort(d,d+4);if(d[0]==1&&d[1]==1&&d[2]==2&&d[3]==2)terms.push_back({i,j,k});}
 assert(terms.size()==72); vector<V> old;ifstream f("old.txt");V a;while(f>>a[0]){for(int j=1;j<6;j++)f>>a[j];old.push_back(a);}
 assert(old.size()==39); LL den=LL(2*N*N)*2*N*N*2*N*N;LL target=(den*381/10000)/2; // 0.0381
 LL maxv=0,tests=0,prune=0;int win=0;
 for(auto &u:reps){for(auto &v:pts){V c={};for(auto t:terms)c[t[2]]+=u[t[0]]*v[t[1]];
  int upper=0,s=accumulate(c.begin(),c.end(),0);for(auto &w:old)upper=max(upper,inner_product(c.begin(),c.end(),w.begin(),0));
  if(LL(N*N)*upper+6LL*s<=12LL*target){prune++;continue;}
  tests++;for(auto &w:pts){LL z=inner_product(c.begin(),c.end(),w.begin(),0LL);if(z>maxv){maxv=z;if(maxv>target){cerr<<"FAIL "<<2.*maxv/den<<" N="<<N<<" tests="<<tests<<"\n";return 1;}}}
 }win++;if(win%100==0)cerr<<"reps "<<win<<" tests "<<tests<<" max "<<2.*maxv/den<<"\n";}
 assert(prune+tests==1LL*nr*np); assert(maxv<=target); cout<<"PASS N="<<N<<" "<<nr<<" x "<<np<<" pruned "<<prune<<" tested "<<tests<<" max tested "<<maxv<<" target "<<target<<" ratio "<<2.*maxv/den<<"\n";
}
