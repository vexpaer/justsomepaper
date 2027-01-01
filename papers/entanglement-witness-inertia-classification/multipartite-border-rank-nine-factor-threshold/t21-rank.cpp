#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#ifndef PRIME
#define PRIME 1000003
#endif
constexpr int P=PRIME,K=9,V=8,C=81;
int row[256][C];
int powmod(int a,int k){int64_t z=1;for(;k;k>>=1,a=int(int64_t(a)*a%P))if(k&1)z=z*a%P;return int(z);}
int rank(std::vector<int> fs){int A[72][C],n=fs.size();for(int i=0;i<n;i++)for(int j=0;j<C;j++)A[i][j]=row[fs[i]][j];int r=0;for(int j=0;j<C&&r<n;j++){int i=r;while(i<n&&!A[i][j])i++;if(i==n)continue;for(int l=j;l<C;l++)std::swap(A[i][l],A[r][l]);int inv=powmod(A[r][j],P-2);for(int l=j;l<C;l++)A[r][l]=int(int64_t(A[r][l])*inv%P);for(i=r+1;i<n;i++)if(A[i][j]){int f=A[i][j];for(int l=j;l<C;l++){A[i][l]=int((A[i][l]-int64_t(f)*A[r][l])%P);if(A[i][l]<0)A[i][l]+=P;}}r++;}return r;}
int main(){for(int p=2;int64_t(p)*p<=P;p++)if(P%p==0)return 2;uint64_t seed=20270101;for(int k=0;k<K;k++){int x[V];for(int i=0;i<V;i++){seed=seed*6364136223846793005ULL+1;x[i]=1+(seed>>32)%(P-1);}for(int f=0;f<256;f++){int w=1;for(int i=0;i<V;i++)if(f>>i&1)w=int(int64_t(w)*x[i]%P);row[f][k*9]=w;for(int i=0;i<V;i++)row[f][k*9+i+1]=(f>>i&1)?w:0;}}
 for(int m:{72}){std::ifstream in("t21-"+std::to_string(m)+".txt");uint64_t a[6],count=0,failed=0;int layer[]={0,32,64,96,128,160};while(in>>a[0]>>a[1]>>a[2]>>a[3]>>a[4]>>a[5]){std::vector<int> fs;for(int i=0;i<6;i++)for(int f=0;f<32;f++)if(a[i]>>f&1)fs.push_back(f+layer[i]);if(fs.size()!=m)return 3;int r=rank(fs);count++;if(r<m){failed++;std::cout<<"FAIL "<<m<<" "<<count<<" rank="<<r<<"\n";}}std::cout<<"prime "<<P<<" size "<<m<<" checked "<<count<<" failed "<<failed<<"\n";if(failed)return 1;}
}
