#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <vector>
#include <omp.h>
using namespace std;
using I=__int128_t;
constexpr int Q=8192;
constexpr int K=9;
int U[9][9][9][9]={};
I pw(I x,int e){I z=1;while(e--)z*=x;return z;}
int C[9][9];int deg[K]={1,2,3,4,4,1,2,3,4}; // endpoints then intervals
int fixedCount=0;
struct Box{int l[5],h[5];}; // s, p for intervals L,N,P,H
int ceildiv(long long a,int d){return a>=0?(a+d-1)/d:a/d;}
int floordiv(long long a,int d){return a>=0?a/d:-((-a+d-1)/d);}
struct Work {
 int n[K],base=0,counts[6]={};
 I weights[K][9];
 uint64_t pass=0,prune=0,boxes=0,failed=0;int maxdep=0;
 Work(array<int,K> a){copy(a.begin(),a.end(),n);for(int i=0;i<K;i++)base+=(deg[i]-3)*n[i];}
 I rec(int j,I w){
  if(j==K)return w*U[counts[1]][counts[2]][counts[3]][counts[4]];
  if(!n[j])return rec(j+1,w);
  I s=0;int d=deg[j];
  for(int k=0;k<=n[j];k++)if(weights[j][k]){
   counts[d]+=n[j]-k;counts[d+1]+=k;
   s+=rec(j+1,w*weights[j][k]);
   counts[d]-=n[j]-k;counts[d+1]-=k;
  }
  return s;
 }
 bool cert(Box b,int dep=0){
  boxes++;maxdep=max(maxdep,dep);
  int l[K]={2*Q-ceildiv(b.h[0],2),0,0,0,floordiv(b.l[0],2)-Q,
            b.l[1],b.l[2],b.l[3],b.l[4]};
  int h[K]={2*Q-floordiv(b.l[0],2),0,0,0,ceildiv(b.h[0],2)-Q,
            b.h[1],b.h[2],b.h[3],b.h[4]};
  l[5]=max(l[5],l[0]);h[8]=min(h[8],h[4]);
  int blo=floordiv(1LL*b.l[0]*b.l[0],2*Q)-base*Q;
  int bhi=ceildiv(1LL*b.h[0]*b.h[0],2*Q)-base*Q;
  for(int repeat=0;repeat<2;repeat++){
   int sl=0,sh=0;for(int i=0;i<K;i++){if(n[i]&&l[i]>h[i]){prune++;return true;}sl+=n[i]*l[i];sh+=n[i]*h[i];}
   if(sl>bhi||sh<blo){prune++;return true;}
   for(int i=0;i<K;i++)if(n[i]){
    int hi=min(h[i],ceildiv(bhi-sl+n[i]*l[i],n[i]));
    int lo=max(l[i],floordiv(blo-sh+n[i]*h[i],n[i]));
    l[i]=lo;h[i]=hi;
   }
  }
  for(int i=0;i<K;i++)if(n[i]){if(l[i]>h[i]){prune++;return true;}int p=h[i];assert(0<=p&&p<=Q);for(int k=0;k<=n[i];k++)weights[i][k]=C[n[i]][k]*pw(p,k)*pw(Q-p,n[i]-k);}
  I s=b.l[0],q=Q;
  I rhs=(3234*pw(q,4)+96*s*s*q*q+10*pw(s,4))*pw(q,4); // shifted envelope=1627+38 s²+6.5 s⁴, times 2 Q^8
  I val=rec(0,1);
  if(2*val<=rhs){pass++;return true;}
  for(int i=1;i<5;i++)if(n[i+4]){b.l[i]=max(b.l[i],l[i+4]);b.h[i]=min(b.h[i],h[i+4]);}
  int axis=0;int best=(b.h[0]-b.l[0])*2; // s affects RHS and budgets
  for(int i=1;i<5;i++)if(n[i+4]&&(b.h[i]-b.l[i])*n[i+4]>best){axis=i;best=(b.h[i]-b.l[i])*n[i+4];}
  if(dep>=70||best<=2||b.h[axis]-b.l[axis]<=1){failed++;if(failed<=1){
    #pragma omp critical
    {cerr<<"FAIL ";for(int i:n)cerr<<i<<",";cerr<<" box ";for(int i=0;i<5;i++)cerr<<(double)b.l[i]/Q<<":"<<(double)b.h[i]/Q<<" ";cerr<<" diff "<<(double)(2*val-rhs)/(2*(double)pw(Q,8))<<endl;}
   }return false;}
  int mid=(b.l[axis]+b.h[axis])/2;Box c=b;c.l[axis]=mid;b.h[axis]=mid;
  bool ok=cert(b,dep+1);if(!ok)return false;return cert(c,dep+1);
 }
};
void comps(vector<array<int,K>>& z,array<int,K> a,int i,int left){if(i==K-1){a[i]=left;z.push_back(a);return;}for(int j=0;j<=left;j++){a[i]=j;comps(z,a,i+1,left-j);}}
int main(){
 for(int n=0;n<9;n++){C[n][0]=C[n][n]=1;for(int j=1;j<n;j++)C[n][j]=C[n-1][j-1]+C[n-1][j];}
 ifstream in("g2upper.txt");assert(in);int a,b,c,d,e,v,num=0;while(in>>a>>b>>c>>d>>e>>v){assert(a>=0&&b>=0&&c>=0&&d>=0&&e>=0&&a+b+c+d+e==8&&v>0&&v<(1<<21));assert(!U[a][b][c][d]);U[a][b][c][d]=v;num++;}assert(num==495);
 vector<array<int,K>> z;comps(z,{},0,8);uint64_t pass=0,prune=0,boxes=0,failed=0;int maxdep=0;
 #pragma omp parallel for schedule(dynamic) reduction(+:pass,prune,boxes,failed) reduction(max:maxdep)
 for(int i=0;i<(int)z.size();i++){Work w(z[i]);Box b={{2*Q,0,0,0,0},{ceildiv(7*Q,3),Q,Q,Q,Q}};w.cert(b);pass+=w.pass;prune+=w.prune;boxes+=w.boxes;failed+=w.failed;maxdep=max(maxdep,w.maxdep);}
 cout<<"cases "<<z.size()<<" certified "<<pass<<" infeasible "<<prune<<" boxes "<<boxes<<" failed "<<failed<<" maxdepth "<<maxdep<<endl;return failed?1:0;
}

