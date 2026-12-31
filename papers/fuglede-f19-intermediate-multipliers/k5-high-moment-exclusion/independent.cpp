#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
const int p=19,k=5;
int powm(int a,int n){int x=1;for(int i=0;i<n;i++) x=x*a%p;return x;}
int mod(int a){return (a%p+p)%p;}
long long checked=0;
set<int> E[6];
array<int,6> c{};
long long ct=0,c4=0;
void rec(int j,int q){
 if(q==j-1 && j>1) {c[q]=0;rec(j,q-1);return;}
 if(q>=0){for(int b=0;b<p;b++){c[q]=b;rec(j,q-1);}return;}
 int sum=0,sq=0,Z=0;
 for(int t=0;t<p;t++){int v=0;for(int i=j;i>=0;i--) v=(v*t+c[i])%p; sum+=v;sq+=v*v;Z+=v==0;}
 assert(sum%p==0);checked++;
 int L=k-sum/p;if(L<0||L>Z)return;
 int num=sq-p*k*k+p*p*L;assert(num%38==0);checked++;
 int z=num/38;E[j].insert(z);
 if(j==4 && z==5){assert(c[1]==0&&c[0]==11&&L==0&&powm(c[4],9)==18);c4++;}
 ct++;
}
int parts(int n,int count,int m){if(!count)return n==0;int total=0;for(int a=m;a*count<=n;a++)total+=parts(n-a,count-1,a);return total;}
int main(){for(int j=1;j<=5;j++){for(int a=1;a<p;a++){c[j]=a;rec(j,j-1);}cout<<"j="<<j<<":";for(int e:E[j])cout<<" "<<e;cout<<"\n";}
 assert(E[1].empty()&&E[2].empty()&&E[3]==set<int>{6});checked+=3;
 assert(E[4]==set<int>({5,6,7,8,9,10,11,12,13,15,16}));
 assert(E[5]==set<int>({4,5,6,7,8,9,10,11,12,13,14,15,16,17,20}));checked+=2;
 assert(c4==9&&parts(35,6,5)==7&&parts(35,7,5)==1&&parts(35,7,4)==15);checked+=4;
 // Verify homogeneous Vandermonde barycentric kernels directly
 for(int j:{4,5}) {
  vector<int> s(j);s[0]=1;
  auto enumerate=[&](auto&&self,int i,int lo)->void{
   if(i<j){for(int t=lo;t<p;t++){s[i]=t;self(self,i+1,t+1);}return;}
   vector<int> a(j);int X=0,Y=0;
   for(int r=0;r<j;r++){int prod=s[r];for(int t=0;t<j;t++)if(t!=r)prod=mod(prod*(s[r]-s[t]));assert(prod);a[r]=powm(prod,17);X=mod(X-a[r]);Y=mod(Y-a[r]*powm(s[r],j));}
   assert(X&&Y);checked+=2;
   for(int e=0;e<=j;e++){int sum=(e==0?X:(e==j?Y:0));for(int r=0;r<j;r++)sum=mod(sum+a[r]*powm(s[r],e));assert(!sum);checked++;}
  };enumerate(enumerate,1,2);
 }
 cout<<"checked "<<checked<<" exact assertions; feasible centered profiles "<<ct<<"; z=5 quartics "<<c4<<"\n";
}
