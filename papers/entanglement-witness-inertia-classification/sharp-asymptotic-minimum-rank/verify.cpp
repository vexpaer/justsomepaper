#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using ll=long long;
using V=vector<int>;
using Mat=vector<V>;
int p;
int inv(int x){ll a=x,r=1;int n=p-2;while(n){if(n&1)r=r*a%p;a=a*a%p;n>>=1;}return r;}
int pw(int x,ll n){ll a=x,r=1;while(n){if(n&1)r=r*a%p;a=a*a%p;n>>=1;}return r;}
int rankm(Mat a){if(a.empty())return 0;int m=a.size(),n=a[0].size(),r=0;for(int j=0;j<n&&r<m;j++){int i=r;while(i<m&&!a[i][j])i++;if(i==m)continue;swap(a[i],a[r]);int u=inv(a[r][j]);for(int k=j;k<n;k++)a[r][k]=(ll)a[r][k]*u%p;for(i=r+1;i<m;i++)if(a[i][j]){int t=a[i][j];for(int k=j;k<n;k++)a[i][k]=(a[i][k]-(ll)t*a[r][k]%p+p)%p;}r++;}return r;}
V row(int mask,int d){V v(d+1,1);for(int j=0;j<d;j++)v[j+1]=(mask>>j)&1;return v;}
int g(int m){int a=0;for(int n=1;n<m;n*=2)a++;return a+1;}
vector<V> peel(V S,int d){vector<V>B;while(!S.empty()){sort(S.rbegin(),S.rend());V b,rest;Mat A;for(int f:S){Mat a=A;a.push_back(row(f,d));if(rankm(a)>int(A.size())){A=move(a);b.push_back(f);}else rest.push_back(f);}assert(int(b.size())>=g(S.size()));B.push_back(b);S=move(rest);}return B;}
V cols(const V& b,int d){Mat A;V c;for(int j=0;j<=d;j++){Mat next=A;V a;for(int f:b)a.push_back(row(f,d)[j]);next.push_back(a);if(rankm(next)>int(A.size())){A=move(next);c.push_back(j);}}assert(c.size()==b.size());return c;}
bool full(V S,int d,const vector<V>& B,int t){
 int N=S.size(),s=B.size(); ll base=(ll)N*((1<<d)-1)+1;
 // reduce digit weights modulo p-1, maintaining exact power exponents modulo p-1
 vector<ll> M(s,1);for(int j=s-2;j>=0;j--)M[j]=M[j+1]*base%(p-1);
 Mat A(N,V(N));int j0=0;for(int j=0;j<s;j++){V c=cols(B[j],d);for(int i=0;i<N;i++){int f=S[i];int v=pw(t,M[j]*f%(p-1));V a=row(f,d);for(int h=0;h<(int)c.size();h++)A[i][j0+h]=a[c[h]]?v:0;}j0+=c.size();}
 return rankm(A)==N;
}
void test(V S,int d,long long& subsets,long long& blocks,long long& retry){
 auto B=peel(S,d);blocks+=B.size();bool ok=false;for(int t:{2,3,5,7,11,13,17,19,23,29,31,37}){if(full(S,d,B,t)){ok=true;break;}retry++;}assert(ok);subsets++;
}
int main(){
 for(int prime:{1000003,1000033}){p=prime;long long sets=0,blocks=0,retry=0;for(int b=1;b<(1<<16);b++){V S;for(int i=0;i<16;i++)if((b>>i)&1)S.push_back(i);test(S,4,sets,blocks,retry);} // category grid {0,1,2}^2 x{0,1}
 V G;for(int a:{0,1,2})for(int b:{0,4,8})for(int c:{0,16})G.push_back(a|b|c);mt19937 rng(720260);
 for(int k=0;k<2000;k++){V S;for(int f:G)if(rng()%2)S.push_back(f);if(!S.empty())test(S,5,sets,blocks,retry);}
 cout<<"prime "<<p<<" subsets "<<sets<<" blocks "<<blocks<<" retries "<<retry<<" PASS\n";
 }
}
