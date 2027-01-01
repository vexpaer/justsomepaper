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
// GF(2^8) via irreducible AES polynomial: exact nonzero minors lift to Z.
unsigned char mul[256][256],invs[256];
void field(){for(int a=0;a<256;a++)for(int b=0;b<256;b++){int c=0,x=a,y=b;while(y){if(y&1)c^=x;y>>=1;x<<=1;if(x&256)x^=0x11b;}mul[a][b]=c;if(c==1)invs[a]=b;}}
unsigned char evals[3][512][50]; int lastn=-1;
void build(){if(lastn==n)return;lastn=n;int seeds[]={17897+n,43363+n,29573+n};for(int t=0;t<3;t++){mt19937 gen(seeds[t]);int vals[5][10];for(int k=0;k<5;k++)for(int j=0;j<n;j++)vals[k][j]=gen()%(255)+1;for(int m=0;m<1<<n;m++)for(int k=0;k<5;k++){int prod=1;for(int j=0;j<n;j++)if(m>>j&1)prod=mul[prod][vals[k][j]];evals[t][m][k*(n+1)]=prod;for(int j=0;j<n;j++)evals[t][m][k*(n+1)+1+j]=(m>>j&1)?mul[prod][invs[vals[k][j]]]:0;}}}
int rnk(const vector<int>&f,int seed){build();int t=seed==17897+n?0:seed==43363+n?1:2;int cols=5*(n+1),R=f.size(),r=0;unsigned char A[32][50];for(int i=0;i<R;i++)memcpy(A[i],evals[t][f[i]],cols);
for(int j=0;j<cols&&r<R;j++){int k=r;while(k<R&&!A[k][j])k++;if(k==R)continue;for(int l=j;l<cols;l++)swap(A[k][l],A[r][l]);int iv=invs[A[r][j]];for(int i=r+1;i<R;i++)if(A[i][j]){int x=mul[A[i][j]][iv];const unsigned char* m=mul[x];for(int l=j;l<cols;l++)A[i][l]^=m[A[r][l]];}r++;}return r;}
long long total[33], deficient[33];
void analyze(U g){
 int e=__builtin_popcountll(g);if(1+n+e>32 || 2*e+4*(31-n-e)<5*n)return;
 int inc[10];for(int i=0;i<n;i++){inc[i]=1+deg(g,i);if(inc[i]<4)return;}
 vector<int> f{0};for(int i=0;i<n;i++)f.push_back(1<<i);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(g>>idx[i][j]&1)f.push_back((1<<i)|(1<<j));
 vector<int> tri,tet;
 for(int m=0;m<1<<n;m++)if(__builtin_popcount(m)==3||__builtin_popcount(m)==4){bool ok=true;for(int i=0;i<n;i++)if(m>>i&1)for(int j=i+1;j<n;j++)if((m>>j&1)&&!(g>>idx[i][j]&1))ok=false;if(ok)(__builtin_popcount(m)==3?tri:tet).push_back(m);}
 U chosen=0;
 function<void(int,const vector<int>&)> taketet=[&](int j,const vector<int>&c){
 if(j==(int)c.size()){
   for(int i=0;i<n;i++)if(inc[i]<6)return;
   int R=f.size();total[R]++;int r=rnk(f,17897+n);if(r<R)r=max(r,rnk(f,43363+n));if(r<R)r=max(r,rnk(f,29573+n));if(r<R){deficient[R]++;cout<<"DEF n="<<n<<" R="<<R<<" rank="<<r<<" faces";for(int a:f)cout<<" "<<a;cout<<"\n";}return;
 }
 taketet(j+1,c);if(f.size()<32){int a=c[j];f.push_back(a);for(int i=0;i<n;i++)inc[i]+=(a>>i)&1;taketet(j+1,c);for(int i=0;i<n;i++)inc[i]-=(a>>i)&1;f.pop_back();}
 };
 function<void(int)> taketri=[&](int j){
 if(j==(int)tri.size()||f.size()==32){
  vector<int> c;for(int m:tet){bool ok=true;for(int i=0;i<(int)tri.size();i++)if((tri[i]&m)==tri[i]&&!(chosen>>i&1))ok=false;if(ok)c.push_back(m);}taketet(0,c);return;
 }
 taketri(j+1);int a=tri[j];f.push_back(a);chosen|=1ULL<<j;for(int i=0;i<n;i++)inc[i]+=(a>>i)&1;taketri(j+1);for(int i=0;i<n;i++)inc[i]-=(a>>i)&1;chosen^=1ULL<<j;f.pop_back();};
 taketri(0);
}
int main(){field();vector<U> a={0};for(int v=2;v<=9;v++){a=unlabeled(v,a);cerr<<"graphs "<<v<<" "<<a.size()<<endl;if(v>=4)for(U g:a)analyze(g);}for(int r=1;r<=32;r++)if(total[r])cerr<<"R "<<r<<" cores "<<total[r]<<" deficient "<<deficient[r]<<endl;return 0;}
