#include <bits/stdc++.h>
using namespace std; using U=uint64_t;
const int P=1000003; int n;
int idx[10][10];
void init(int v){n=v;int j=0;for(int a=0;a<v;a++)for(int b=a+1;b<v;b++)idx[a][b]=idx[b][a]=j++;}
int deg(U m,int i){int d=0;for(int j=0;j<n;j++)if(i!=j)d+=(m>>idx[i][j])&1;return d;}
U canon(U m){
 vector<pair<int,int>> a;for(int i=0;i<n;i++)a.push_back({deg(m,i),i});sort(a.begin(),a.end());
 U best=~0ULL;
 // enumerate permutations within equal-degree classes
 vector<vector<int>> cls;for(auto [d,i]:a){if(cls.empty()||deg(m,cls.back()[0])!=d)cls.push_back({});cls.back().push_back(i);}
 vector<int> perm;
 function<void(int)> go=[&](int k){if(k==(int)cls.size()){U x=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(m>>idx[perm[i]][perm[j]]&1)x|=1ULL<<idx[i][j];best=min(best,x);return;}
 auto &v=cls[k]; do{for(int i:v)perm.push_back(i);go(k+1);for(int i:v)perm.pop_back();}while(next_permutation(v.begin(),v.end()));};go(0);return best;
}
vector<U> unlabeled(int v,vector<U> old){
 int prev[10][10];init(v-1);memcpy(prev,idx,sizeof(idx));init(v);set<U> all;
 for(U x:old){U y=0;for(int i=0;i<v-1;i++)for(int j=i+1;j<v-1;j++)if(x>>prev[i][j]&1)y|=1ULL<<idx[i][j];for(int b=0;b<(1<<(v-1));b++){U z=y;for(int i=0;i<v-1;i++)if(b>>i&1)z|=1ULL<<idx[i][v-1];all.insert(canon(z));}}
 return vector<U>(all.begin(),all.end());
}

int main(){vector<U> a={0};for(int v=2;v<=9;v++){a=unlabeled(v,a);cerr<<"graphs "<<v<<" "<<a.size()<<endl;if(v>=6){ofstream f("graphs"+to_string(v)+".txt");for(U g:a)f<<g<<"\n";}}}
