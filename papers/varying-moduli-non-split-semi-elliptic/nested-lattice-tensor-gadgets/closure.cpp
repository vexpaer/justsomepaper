#include <iostream>
#include <vector>
#include <unordered_set>
#include <cstdint>
#include <algorithm>
using namespace std;
int main(){
 size_t n;int rows,cut;cin>>rows>>cut>>n;
 vector<uint64_t> m(n);for(auto &x:m)cin>>x;
 vector<uint64_t> U=m;sort(U.begin(),U.end());U.erase(unique(U.begin(),U.end()),U.end());
 uint64_t full=(1ULL<<rows)-1;
 unordered_set<uint64_t> seen;seen.reserve(1500000);seen.insert(full);vector<uint64_t> stack{full};
 size_t good=0;
 while(!stack.empty()){
  auto S=stack.back();stack.pop_back();int count=0;
  for(auto M:m)count+=(S&M)==S;
  if(count>=cut){cout<<S<<"\n";good++;}
  for(auto M:U){auto T=S&M;if(__builtin_popcountll(T)>=cut && seen.insert(T).second)stack.push_back(T);}
 }
 cerr<<"CLOSURES "<<seen.size()<<" candidates "<<good<<" unique masks "<<U.size()<<"\n";
}
